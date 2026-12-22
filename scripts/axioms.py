#!/usr/bin/env python3
"""Print the axioms of every theorem of a module, with its real namespace.
Usage: scripts/axioms.py StrictDensity.Abstract.Amalgam ...   (only exceptions and a count are shown)"""
import re, subprocess, sys
for mod in sys.argv[1:]:
    ns, names = [], []
    for l in open(mod.replace('.', '/') + '.lean'):
        if m := re.match(r'namespace (\S+)', l): ns.append(m[1])
        elif m := re.match(r'end (\S+)', l):
            if ns and ns[-1] == m[1]: ns.pop()
        elif m := re.match(r'(?:@\[.*?\] )?(?:theorem|lemma) (\S+)', l): names.append(m[1][7:] if m[1].startswith('_root_.') else '.'.join(ns + [m[1]]))
    f = f'scratch/ax_{mod.replace(".", "_")}.lean'
    open(f, 'w').write(f'import {mod}\n' + ''.join(f'#print axioms {n}\n' for n in names))
    out = subprocess.run(['scripts/lbuild', '--file', f], capture_output=True, text=True)
    txt = re.sub(r'\s+', ' ', out.stdout + out.stderr)
    good = len(re.findall(r"depends on axioms: \[propext, Classical\.choice, Quot\.sound\]", txt))
    rest = [x for x in re.split(r"(?=')", re.sub(r"'[^']*' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]", '', txt)) if x.strip()]
    print(f'{mod}: {len(names)} theorems, {good} with exactly the three standard axioms; others: {"".join(rest) or "none"}')
