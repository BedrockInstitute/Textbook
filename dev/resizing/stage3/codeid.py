import re, subprocess, sys
F = re.compile(r'(?ms)^```agda\n(.*?)^```')
bad = 0
for p in sys.argv[1:]:
    old = subprocess.check_output(['git', 'show', f'HEAD:{p}']).decode()
    new = open(p).read()
    code = lambda t: [l for c in F.findall(t) for l in c.split('\n') if l.strip()]
    ok = code(old) == code(new)
    bad += not ok
    print(p, 'code identical' if ok else 'CODE CHANGED')
sys.exit(bad)
