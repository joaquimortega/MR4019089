# Quality pass A: Abstract (Amalgam, WeakSets, Sjostrand, Sjostrand/Tools, Dual, Density, Fekete)

Criteria: filters Q1-Q6 as in `QUALITY_PASS.md`. Branch `impl/qa`, starting at `e77bc7c`.

## Checks
* `scripts/lbuild StrictDensity` succeeds. On this branch the only warnings are `sorry`s of modules outside this pass.
* `scripts/check_statements.py scaffold-reviewed .`: `OK: no statement changed`. `Defs.lean` unchanged.
* The 7 files contain no `sorry`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats`; no line exceeds 100 characters.
* `#lint` (14 linters) after importing Sjostrand, Dual, Density, Fekete, WeakSets: no finding.
* `linter.flexible` on scratch copies of the 7 files (with a positive control): no warning. It was run before the last small edits (docstrings, one restored
  lemma, two removed imports, one removed instance argument).
* `scripts/check_binders.py StrictDensity/Abstract`: nothing to review.
* Trial merge (not kept): `impl/qa` with `main` at `f383ffd` and then `impl/qc` at `7222437` builds.

## Q1: library duplicates
Changed:
* the private convolution `econv` and its measurability and associativity lemmas are Mathlib's `lconvolution` (`⋆ₗ`, `measurable_lconvolution`,
  `lconvolution_assoc`); kept: `lconvolution_eq_lintegral_sub`, `lintegral_lconvolution_volume` (no Mathlib version of the latter found by `grep` in `Analysis/LConvolution`);
* `abs_hat_sub_le_one` is `abs_sub_le_of_nonneg_of_le`; boundedness of functions vanishing at infinity is `ZeroAtInftyContinuousMap.isBounded_range`;
  the coefficients of an element of a span are `Submodule.mem_span_image_finset_iff_exists_fun'` (was an induction).

Kept: `exact?` found nothing in `import Mathlib` for `enorm_le_eLpNorm_top`, `isUnit_of_boundedBelow`, `exists_det_basis_ne_zero`, the Minkowski-type bounds of `lpE`
(`(∑ g i ^ p) ^ (1/p) ≤ ∑ g i`) and the count form of `eLpNorm`; one search (`∑ ‖c j‖ₑ² = ‖c‖ₑ²` in `lp`) ran out of heartbeats, which is not evidence of absence.
`exists_separated_net`: Mathlib's `Metric.maximalSeparatedSet` concerns packing numbers and was not used.

Search: keyword `grep` in Mathlib, Tau Ceti and the AnalysisToolkit index, and `exact?` on the statements above (without Tau Ceti imported). Most helper lemmas were not searched one by one.

## Q2: project duplicates
Changed:
* tails of a finite integral: one lemma `tendsto_setLIntegral_norm_gt` (moved from Density to Amalgam; Fekete had a private copy);
  `tendsto_setLIntegral_sup1_tail` is now its special case (kept because `Fock/Strict` on `impl/qc` uses it);
* indicators of balls are envelopes: `amalgamNorm_indicator_one_ball_lt_top` (used by Dual and for the hat windows).

Outside this scope (not edited):
* `amalgamNorm_indicator_ball_lt_top` in `Abstract/Frame/Series` is the case `r = 1` of `amalgamNorm_indicator_one_ball_lt_top`;
* `countable_of_encard_inter_ball_le` in `Fock/Local` follows from `isRelativelySeparated_iff` and `IsRelSep.countable`;
* `amalgamNorm_expEnv_lt_top` in `Fock/Frame/Basic` is `amalgamNorm_exp_lt_top` under a definitional abbreviation.

The comparison with the Fock modules was by names and keywords only.

## Q3: hypotheses, instances, imports
* Removed: `[Countable Λ]` of the private `eLpNorm_top_le_of_partialSums` (found by `#lint`); the imports of `Mathlib.Analysis.LConvolution` (arrives transitively)
  in Tools and of `Amalgam` in Sjostrand (arrives through Tools).
* The three Tau Ceti imports of Amalgam and `MinkowskiIntegral` in Tools are needed (tested by removal). The other modules import one or two project modules that they use.
* Whether a `public import` could be a plain `import` was not tested. Whether hypotheses could be weakened was not tested.

## Q4: proofs
Split (each new lemma is private and has a docstring):
* `exists_fekete_set`: `span_properties`, `sum_mul_mem_rangeSpace_top`, `exists_lagrange_limit`, `enorm_le_sum_of_lagrange`;
* `exists_fekete`: `exists_forall_norm_det_le`, `norm_inv_mulVec_le_one`, `eq_sum_of_interpolation`;
* `exists_localized_pseudoinverse`: `analysis_range_properties`, `min_mul_norm_le_add_one_sub_starProjection`, `pseudoInverse_properties`;
* `exists_envelope_orthogonal`: `norm_le_norm_one_sub_smul_apply`, `tendsto_average_resolvent`;
* `windowNorm_le`: `windowNorm_le_add_commutator`, `lpE_commutator_le`;
* `exists_trace_sub_le`: `lintegral_indicator_norm_gt_le`, `tsum_indicator_norm_gt_le`, `mul_counting_le_ofReal`, `tsum_lintegral_mul_crossing_le`, `tendsto_trace_error`.

The longest declaration is now `exists_envelope_of_boundedBelow` (101 lines with docstring); it and the others between 70 and 100 lines are one argument each and were kept.

## Q5: names and docstrings
All public declarations of the 7 files have docstrings. Renamed (new since the scaffold and unused outside): `exists_radius` → `exists_radius_lintegral_commBound_le`,
`amalgamNorm_econv_le` → `amalgamNorm_lconvolution_le`. Removed: `hat_neg` (unused). Made private: `norm_inv_smul`. No other public name changed.

## Q6: blueprint
`M01-M04_abstract.md` (M01-M03) and `M05-M07_abstract.md` were corrected where the proofs differ from the plan. M04 (Abstract/Frame) is not part of this pass.

Not run: `lake comparator`, `#print axioms`.
