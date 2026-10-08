# Usage: langscan.py LANG PATTERN [files...]  -> print prose lines in LANG group matching regex (outside code fences and inline code)
import re, sys, glob
lang, pat = sys.argv[1], re.compile(sys.argv[2])
files = sys.argv[3:] or sorted(glob.glob('src/**/*.lagda.md', recursive=True))
for f in files:
    cur = None; fence = False
    for i, l in enumerate(open(f), 1):
        if l.startswith('```'):
            fence = not fence; continue
        if fence: continue
        m = re.match(r'<!--(en|zh|ja|/)-->', l.strip())
        if m: cur = None if m.group(1) == '/' else m.group(1); continue
        if cur != lang: continue
        s = re.sub(r'`[^`]*`', '', l)
        if pat.search(s): print(f'{f}:{i}: {l.rstrip()[:160]}')
