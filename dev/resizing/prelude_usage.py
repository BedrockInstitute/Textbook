"""Count, per Cubical/Prelude name, how many Base and non-Base modules use it.

Usage is read from the compiler's highlighted output (_build/html/<M>.md): every
identifier token links to its definition site, so overloaded names (ℕ vs Fin
zero/suc) stay apart. Tokens inside open/import statements do not count as use.

usage: prelude_usage.py <worktree>   -> prints JSON to stdout
"""
import html
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

root = Path(sys.argv[1])
modules = sorted(str(p.relative_to(root / 'src'))[:-len('.lagda.md')].replace('/', '.')
                 for p in (root / 'src').rglob('*.lagda.md'))
PRE = re.compile(r'<pre class="Agda">(.*?)</pre>', re.S)
TOK = re.compile(r'<a id="(\d+)"(?: href="([^"]*)")? class="([^"]*)">(.*?)</a>')
TAG = re.compile(r'<[^>]+>')
EXTERNAL = ('Cubical.', 'Agda.')


def statements(mod):
    """Yield (is_import_stmt, is_public, [(id, href, cls, text)]) per logical line group."""
    text = (root / '_build/html' / f'{mod}.md').read_text(encoding='utf-8')
    for block in PRE.findall(text):
        cur, cur_indent, depth, kind = None, 0, 0, None
        for line in block.split('\n'):
            plain = html.unescape(TAG.sub('', line))
            if not plain.strip():
                continue
            indent = len(plain) - len(plain.lstrip(' '))
            body = plain.strip()
            toks = TOK.findall(line)
            cont = cur is not None and kind == 'open' and indent > cur_indent and (
                depth > 0 or re.match(r'(using|renaming|hiding|public)\b|[();]', body))
            if cont:
                cur.extend(toks)
            else:
                if cur is not None:
                    yield kind == 'open', public, cur
                kind = 'open' if re.match(r'(open\s|import\s)', body) else 'code'
                public, cur, cur_indent, depth = False, list(toks), indent, 0
            depth += body.count('(') - body.count(')')
            if kind == 'open' and re.search(r'\bpublic\b', body):
                public = True
        if cur is not None:
            yield kind == 'open', public, cur


def key(href):
    return href if '#' in href else None


names = {}           # target -> display name
prelude = set()      # targets exported by Prelude
local = defaultdict(set)  # target -> modules importing it locally
users = defaultdict(set)  # target -> modules using it outside imports
alias = {}           # renaming-site key -> original key

for mod in modules:
    for is_open, public, toks in statements(mod):
        src_mod = next((h for _, h, c, _ in toks if c == 'Module' and h), '')
        if is_open:  # record `X to [infix N] Y` pairs
            for i, (tid, href, cls, txt) in enumerate(toks):
                if cls in ('Keyword', 'Symbol') and txt == 'to' and i > 0:
                    j = i + 1
                    while toks[j][2] in ('Keyword', 'Number'):
                        j += 1
                    orig, new = toks[i - 1], toks[j]
                    if orig[1] and '#' in orig[1]:
                        alias[f'{mod}.html#{new[0]}'] = orig[1]
        for tid, href, cls, txt in toks:
            if is_open and not href and cls not in ('Keyword', 'Symbol', 'Module', 'Bound'):
                href = f'{mod}.html#{tid}'  # a renaming introduces a new name here
            k = key(href)
            if not k or cls in ('Bound', 'Module', 'Number'):
                continue
            target_mod = k.split('.html#')[0]
            if target_mod == mod and is_open:
                target_mod = src_mod  # renamed external name
            names.setdefault(k, html.unescape(txt))
            if is_open:
                if mod == 'Base.Prelude' and public:
                    prelude.add(k)
                elif target_mod.startswith(EXTERNAL):
                    local[k].add(mod)
            else:
                users[k].add(mod)
                if mod == 'Base.Prelude' and target_mod == 'Base.Prelude' and k.endswith('#' + tid):
                    prelude.add(k)  # Prelude's own definition site

def canon(k):
    return alias.get(k, k)


merged_users, merged_local, merged_prelude, shown = defaultdict(set), defaultdict(set), set(), {}
for k, v in users.items():
    merged_users[canon(k)] |= v
for k, v in local.items():
    merged_local[canon(k)] |= v
for k in prelude:
    merged_prelude.add(canon(k))
for k in names:
    if k in alias:
        shown[canon(k)] = names[k]  # show the book's name, not the Cubical one
users, local, prelude = merged_users, merged_local, merged_prelude
for k, v in shown.items():
    names[k] = v

rows = []
for k in sorted(prelude | set(local)):
    u = users[k] - {'Base.Prelude'}
    base = sorted(m for m in u if m.startswith('Base.'))
    rest = sorted(m for m in u if not m.startswith('Base.'))
    rows.append({'name': names[k], 'target': k, 'in_prelude': k in prelude,
                 'local_importers': sorted(local[k]), 'base_users': base,
                 'nonbase_count': len(rest), 'nonbase_users': rest})
json.dump(rows, sys.stdout, ensure_ascii=False, indent=1)
