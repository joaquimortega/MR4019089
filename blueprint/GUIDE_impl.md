# Guide for implementers
Replace the `sorry`s of your files by proofs, following `blueprint/M*.md`. Statements are frozen at tag `scaffold-reviewed` (before it exists: the statements of your branch point);
`python3 scripts/check_statements.py <tag> .` must report no change. You may add helper lemmas (private, or public with a docstring) and split files. If a statement is false, unprovable or has an
unused hypothesis, stop on it and report precisely; never weaken it. Nothing left as `sorry` in what you report as done; no axiom, admit, native_decide, `maxHeartbeats` above 800000, no linter
suppression (`set_option linter…`, `have _ := h`): fix the code (`omit [...] in` before a lemma is the right fix for unused section instances). Search Mathlib, `.lake/packages/TauCeti`, `.lake/packages/AnalysisToolkit/INDEX.md` first; finished sibling projects (`../MR*` listed in
`/data/lean/papers-lean/workers/reports`; Apache 2.0, same author) may be copied with a provenance line. Record deviations at the end of the module document, under "Implementation notes"; mistakes of the *paper* there too, tagged NOTEBOOK.
Mechanics
* Work only in your own worktree and branch. Never edit `Defs.lean`, `FockHypersurfaces/`, other modules, other projects or `.lake/packages`.
* Build with `scripts/lbuild StrictDensity.X.Y` or, for a scratch file, `scripts/lbuild --file scratch/x.lean` (memory-capped, one build at a time for the whole project, so it may wait). Never plain `lake build`, never `lake update/clean/cache`, no other Lean program.
  Work on scratch files that import only what you need, prove several lemmas per round, build once. Do not poll in tight loops.
* Files use the module system (`module`, `public import`). An unknown identifier is often a missing `public import` of a Tau Ceti file. Only compiled Tau Ceti modules can be imported (the store is read-only).
* Other modules (still `sorry`) may be used through their statements. If you need another statement from them, prove it as a helper in your file and report it.
* Commit often (stage by name), do not push. Messages end with `Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`. `scratch/` is not committed.
Report: per declaration proved / not proved (why), statement problems, last build lines, output of check_statements. An honest partial result is useful; a hidden gap is not.
