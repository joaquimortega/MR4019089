#!/usr/bin/env python3
"""Fill the list `main_results` of formalization.yaml from comparator/config.json and the sources.
Run from the repository root after scripts/make_challenge.py:  python3 scripts/make_yaml.py"""
import json, pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
names = json.loads((root / "comparator/config.json").read_text())["theorem_names"]
files = {p: p.read_text() for p in sorted((root / "StrictDensity").rglob("*.lean"))}
out = []
for full in names:
    pat = re.compile(r"^theorem " + re.escape(full.split(".")[-1]) + r"\b", re.M)
    hit, = [p for p, t in files.items() if pat.search(t)]
    out.append(f'''    - declaration: "{full}"
      file: "{hit.relative_to(root)}"
      sorry_count: 0
      axioms: ["propext", "Classical.choice", "Quot.sound"]
      comparator_config: "comparator/config.json"
      literature_dependencies: []
''')
p = root / "formalization.yaml"
s = p.read_text()
i = s.index("  main_results:\n") + len("  main_results:\n")
j = s.index("\nautomation:")
p.write_text(s[:i] + "".join(out) + s[j:])
print("main_results:", len(out))
