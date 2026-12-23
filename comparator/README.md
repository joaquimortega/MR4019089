# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in the project exactly as in `SDChallenge`, with the same definitions, that it uses no
axioms beyond `propext`, `Quot.sound` and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../SDChallenge.lean` | **The self-contained file with the main results**: it contains the definitions (copied from `FockHypersurfaces/Defs.lean` and `StrictDensity/Defs.lean`) and the 29 main statements with `sorry`. Generated. |
| `../SDSolution.lean` | Imports the project. |
| `challenge.json` | The list of the main theorems. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json   # after lake build StrictDensity
lake build SDChallenge SDSolution
scripts/run_comparator.sh     # or: lake comparator --config comparator/config.json
```

`lake comparator` needs `bubblewrap`. `scripts/run_comparator.sh` adds what our machine needs: a memory limit, locks shared with other projects, and `scripts/bwrap-pkgs`, because there `.lake/packages` is a symlink to a directory outside the project.
