# Quality pass C: Abstract/Frame (with Frame/*), Fock/WeakLimits (with WeakLimits/*), Fock/Strict (with Strict/*)

Criteria: filters Q1-Q6 of `QUALITY_PASS.md`. Branch `impl/qc`, starting at `71329e4`. `Main.lean` was not part of this pass.

## Checks
* `scripts/lbuild StrictDensity`: success, no warnings.
* `check_statements.py scaffold-reviewed .`: exactly the two intended changes, `rangeSpace_mono` (now `SD.rangeSpace_mono`, without the frame) and
  `eventually_isSamplingSeq_const_mul` (without `IsRelativelySeparated Λ`). Its note on `variable` lines in `Sjostrand.lean` predates this pass.
* No `sorry`, `axiom`, `native_decide`, `set_option`, `nolint`, `maxHeartbeats` in the 13 files; no line over 100 characters.
* `#print axioms` of the main results of the three parts: `propext`, `Classical.choice`, `Quot.sound`.
* `linter.flexible` on scratch copies of the 13 files, with a positive control: no warning.
* `#lint` (14 linters): one finding in this scope, `[NeZero n]` unused in `exists_add_le_density` (frozen statement, kept).

## Q1, Q2: duplicates
Replaced by Mathlib: `summable_of_tsum_enorm_ne_top` (`Summable.of_eNorm`), `tendsto_apply_of_tendstoLocallyUniformly`
(`TendstoLocallyUniformly.tendsto_comp`), the proof of `tendstoLocallyUniformly_const_mul` (`mul₀`), the phases in `Frame/Duality`
(`Complex.exists_norm_eq_mul_self`).
Replaced by a project lemma: `memFock_top_of_bound` (`memFock_top_of_le`), `exists_bound_of_memFock_top` (`exists_le_of_memFock_top`),
`exists_norm_normKernel_le` (`exists_normKernel_bounds`), `normKerLp` and `inner_normKerLp` (`kHat`, `inner_kHat_kHat`; also the local copy in
`isInterpolatingSeq_of_boundedBelow`), the majorant in `exists_tsum_envelope` (`IsLocFamily.exists_majorant`), two tail estimates
(`tendsto_setLIntegral_sup1_tail`). Shared now by `Strict/Peak` and `Strict/Riesz`: `exists_half_le_of_dist_le`.
Renamed: `exists_riesz_bounds_kHat`, `isRelativelySeparated_of_kHat_bound`. All removed or renamed declarations are newer than `scaffold-reviewed`.

Search: `exact?` on a handful of statements and keyword `grep` in Mathlib, the AnalysisToolkit index and (only partly) Tau Ceti.
Most helpers were not searched one by one. `tendstoLocallyUniformly_subseq` was not found in Mathlib and is kept.

## Q3: hypotheses and imports
* Removed imports: redundant ones in `WeakLimits`, `WeakLimits/Sampling`, `WeakLimits/Tools`, and Tau Ceti's `UniformLimit` in `Strict/Envelope`.
  The other imports were not removed one at a time. `public import` against `import` was not tested.
* `exists_isSamplingSeq_diff` has a mathematically unnecessary hypothesis `hΛ : IsRelativelySeparated Λ`: its only use now is to fill the
  argument `p ≠ ∞ → …` of the characterization at `p = ∞`. The statement is frozen; kept.
* Whether other hypotheses could be weakened was not tested.

## Q4: proofs
The long proofs were split into private lemmas. Longest declarations now: `envelope_of_weakConv`, `IsLocalizedFrame.exists_isLocFrame` (119 lines),
`exists_limit_dependent` (112), `exists_riesz_kernel` (107); each is one argument, mostly the assembly of the lemmas split off.

## Q5, Q6
Public declarations in scope have docstrings. M04, M14 and M16 describe the final proofs.

## For others (files outside this scope)
* `Abstract/Dual` has a private `amalgamNorm_indicator_ball_lt_top`, a copy of the public one in `Frame/Series`; branch `impl/qa` adds
  `amalgamNorm_indicator_one_ball_lt_top (r)` to `Amalgam`, which generalizes both. After the merge both copies should be replaced by it.
* `Abstract/Dual.exists_schur_bound` is a special case of `Frame/Series.exists_tsum_sub_bounds` (which could move down).
* `Fock/Compactness.tendsto_of_locallyUniformly` looks like Mathlib's `TendstoLocallyUniformlyOn.tendsto_at`.
* `Fock/Kernel.norm_normKernel_translate` follows from `WeakLimits/Tools.normKernel_comp_add` (which would have to move down).
* `lake comparator` was not run. This branch was not built together with `impl/qa` and `impl/qb`: build after the merge.
