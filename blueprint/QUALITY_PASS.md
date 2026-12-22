# Final quality pass
Filters, after the review criteria of Tau Ceti: **Q1** no lemma that Mathlib, Tau Ceti or AnalysisToolkit already have; **Q2** no duplicates inside the project; **Q3** no unused hypotheses, instances or
imports; **Q4** no overlong or fragile proofs (over about 100 lines; no non-terminal `simp`); **Q5** names in Mathlib style and docstrings for public declarations; **Q6** the blueprint describes the final proofs.
Linter warnings are corrected, never suppressed.

| Part | Modules | Report |
|---|---|---|
| A | Abstract: Amalgam, WeakSets, Sjostrand, Sjostrand/Tools, Dual, Density, Fekete | `QUALITY_PASS_A.md` |
| B | Fock: Local, Kernel, KernelDecay (3 files), SizeControl, Compactness, Frame (4 files), Sharp, Deformation, Counterexample (2 files) | `QUALITY_PASS_B.md` |
| C | Abstract/Frame, Fock/WeakLimits, Fock/Strict, Main | below, after they are merged |
