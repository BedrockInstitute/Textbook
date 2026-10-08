# Apply terminology substitutions to prose in language groups (outside code fences and inline code).
import re, glob, sys
ACTIVE = set()
ZF = {'src/FOL/ZFModel.lagda.md', 'src/L/Axioms/Basic.lagda.md'}
RULES = [  # (lang, regex, replacement, file-set or None for all)
    ('en', r'\bregularity\b', 'foundation', ZF),
    ('en', r'\bRegularity\b', 'Foundation', ZF),
    ('zh', r'正则公理', '基础公理', None),
    ('ja', r'正則性公理', '基礎の公理', None),
    ('ja', r'正則性', '基礎の公理', ZF),
    ('zh', r'单点集', '单元素集', None),
    ('ja', r'単元集合|単集合', '一元集合', None),
    ('zh', r'三歧性', '三分律', None),
    ('ja', r'三分性', '三分律', None),
    ('ja', r'先行元', '前者', None),
    ('ja', r'消去子', '除去子', None),
    ('ja', r'単値', '一価', None),
    ('ja', r'閉包性', '閉性', None),
    ('ja', r'キー(?!ワード)', '鍵', None),
    ('zh', r'单值性', '泛等性', {'src/Base/InternalClassical.lagda.md'}),
    ('zh', r'拼合', '粘合', {'src/Base/SheafAccessibility.lagda.md'}),
    ('zh', r'最早分歧点', '最早分歧', None),
    ('ja', r'最初の相違点', '最初の相違', None),
    ('ja', r'容れ物', '容器', None),
    ('ja', r'指示対象', '表示', {'src/L/Choice/NameComparisonAdequacy.lagda.md'}),
    ('ja', r'(?<!レ)コード', '符号', {'src/L/Choice/NameComparisonAdequacy.lagda.md'}),
]
def sub_outside_code(s, rx, rep):
    parts = re.split(r'(`[^`]*`)', s)
    return ''.join(p if p.startswith('`') else re.sub(rx, rep, p) for p in parts)
total = {}
for f in sorted(glob.glob('src/**/*.lagda.md', recursive=True)):
    if f in ACTIVE: continue
    lines = open(f).read().split('\n'); cur = None; fence = False; changed = False
    for i, l in enumerate(lines):
        if l.startswith('```'): fence = not fence; continue
        if fence: continue
        m = re.match(r'<!--(en|zh|ja|/)-->', l.strip())
        if m: cur = None if m.group(1) == '/' else m.group(1); continue
        for lang, rx, rep, fs in RULES:
            if lang != cur or (fs is not None and f not in fs): continue
            n = sub_outside_code(l, rx, rep)
            if n != l:
                total[(f, rx)] = total.get((f, rx), 0) + len(re.findall(rx, re.sub(r'`[^`]*`', '', l)))
                l = n; changed = True
        lines[i] = l
    if changed: open(f, 'w').write('\n'.join(lines))
for (f, rx), n in sorted(total.items()): print(n, rx, f)
