"""Definition-level usage across the book, from compiler highlighting.

For every definition site in a src module (a token whose href points to its own
anchor), count the modules that reference it, excluding the definition token
itself. Bound variables and modules are skipped. Output JSON rows.

usage: def_usage.py <worktree>
"""
import html
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

root = Path(sys.argv[1])
mods = sorted(str(p.relative_to(root / 'src'))[:-len('.lagda.md')].replace('/', '.')
              for p in (root / 'src').rglob('*.lagda.md'))
TOK = re.compile(r'<a id="(\d+)"(?: href="([^"]*)")? class="([^"]*)">(.*?)</a>')
PRE = re.compile(r'<pre class="Agda">(.*?)</pre>', re.S)
SKIP = {'Bound', 'Module', 'Keyword', 'Symbol', 'Number', 'String', 'Comment', 'Pragma'}

defs = {}                 # key -> (module, name, class)
refs = defaultdict(lambda: defaultdict(int))  # key -> module -> count
for m in mods:
    text = (root / '_build/html' / f'{m}.md').read_text(encoding='utf-8')
    code = '\n'.join(PRE.findall(text))
    for line in code.split('\n'):
        toks = TOK.findall(line)
        words = [t for t in toks if t[2] not in ('Symbol',) or t[3].strip()]
        decl = bool(words) and words[0][2] == 'Keyword' and words[0][3] in (
            'infix', 'infixl', 'infixr', 'syntax')
        head = next((t for t in toks if t[2] not in ('Keyword', 'Symbol')), None)
        for i, (tid, href, cls, txt) in enumerate(toks):
            if cls in SKIP or not href or '#' not in href:
                continue
            tmod, anchor = href.split('.html#')
            key = f'{tmod}#{anchor}'
            if tmod == m and anchor == tid:
                defs[key] = (m, html.unescape(txt), cls)
            elif decl or (tmod == m and head is not None and head[0] == tid
                          and line[:line.find('<a')].strip() == ''
                          and toks[0][0] == tid
                          and any(t[3] in ('=', ':', 'with', '|') for t in toks)):
                continue  # clause head or fixity/syntax declaration
            else:
                refs[key][m] += 1

rows = []
for key, (m, name, cls) in defs.items():
    r = refs.get(key, {})
    rows.append({'module': m, 'name': name, 'class': cls,
                 'internal': r.get(m, 0),
                 'external_modules': sorted(x for x in r if x != m)})
json.dump(rows, sys.stdout, ensure_ascii=False)
