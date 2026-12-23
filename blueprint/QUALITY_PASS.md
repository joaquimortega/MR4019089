# Final quality pass
Filters, after the review criteria of Tau Ceti: **Q1** no lemma that Mathlib, Tau Ceti or AnalysisToolkit already have; **Q2** no duplicates inside the project; **Q3** no unused hypotheses, instances or
imports; **Q4** no overlong or fragile proofs (over about 100 lines; no non-terminal `simp`); **Q5** names in Mathlib style and docstrings for public declarations; **Q6** the blueprint describes the final proofs.
Linter warnings are corrected, never suppressed.

| Part | Modules | Report |
|---|---|---|
| A | Abstract: Amalgam, WeakSets, Sjostrand, Sjostrand/Tools, Dual, Density, Fekete | `QUALITY_PASS_A.md` |
| B | Fock: Local, Kernel, KernelDecay (3 files), SizeControl, Compactness, Frame (4 files), Sharp, Deformation, Counterexample (2 files) | `QUALITY_PASS_B.md` |
| C | Abstract/Frame (5 files), Fock/WeakLimits (3 files), Fock/Strict (5 files) | `QUALITY_PASS_C.md` |

## After the three parts
Duplicates between parts: `amalgamNorm_indicator_ball_lt_top` removed (`amalgamNorm_indicator_one_ball_lt_top`).

Statements that changed after the review of the scaffold (`scripts/check_statements.py scaffold-reviewed .`). All of them only lost hypotheses that were not needed; the definitions did not change.
* `[NeZero n]` (`n ≥ 1`): `Paper.theorem_1_1_density`, `Paper.theorem_2_1`, `one_le_lowerDensity`, `upperDensity_le_one`, `iInf_upperDensity_eq_one`, `iSup_lowerDensity_eq_one`, `exists_add_le_density`. The two main theorems were
  reviewed again (`reviews/rv4_final_statements.md`).
* Relative separation: `eventually_isSamplingSeq_const_mul`, `exists_isSamplingSeq_diff`. The frame in `rangeSpace_mono`. The weight in `exists_gauge_ball` (private). `continuous_mul_exp_neg` moved from `Kernel` (private) to `Local`.
* New main theorem, reviewed in rv4: `Paper.theorem_1_4_printed_false`.

## Checks on the whole project, after the merge
* `lake comparator`: "Your solution is okay!" for the 29 theorems (`comparator/last_run.log`).
* Full build: no warnings except the intended `sorry`s of `SDChallenge.lean`. No `sorry`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `StrictDensity/`.
* `#lint` (14 linters): 0 errors in 663 declarations.
* The 29 theorems of `Main` depend on `propext`, `Classical.choice`, `Quot.sound` only.
* `scripts/check_binders.py`: 5 integrals flagged in auxiliary lemmas of `Compactness` and `KernelDecay/Smooth`; all extend as intended.

## Known limits
* The search for lemmas that the libraries already have was by keyword, with `exact?` on a small number of statements. Most helper lemmas were not searched one by one.
* Whether hypotheses of auxiliary lemmas can be weakened, beyond what `#lint` finds, was not tested.
* Duplicates that remain: `exists_schur_bound` (`Dual`, private) is a case of `exists_tsum_sub_bounds` (`Frame/Series`); `lpNorm_two_coe` (`Dual`, private) of `lpNorm_eq_enorm` (`Local`); `countable_of_encard_inter_ball_le` (`Local`)
  follows from `IsRelSep.countable`; `norm_normKernel_translate` (`Kernel`) from `normKernel_comp_add` (`WeakLimits/Tools`).
* `exists_subseq_weakConv` (`Abstract/WeakSets`), the compactness of weak convergence of sets, is close to `TauCeti.exists_strictMono_isKuratowskiLimit`. We use the definition of the paper, and that Tau Ceti module is not compiled in
  our package store; the relation between the two notions was not formalized.
* The names `IsWeight_translate`, `IsWeight_const_mul`, `IsWeight_mono` do not follow the Mathlib style; they were frozen with the statements.
