# Quality pass B: the Fock modules (Local, Kernel, KernelDecay (3), SizeControl, Compactness, Frame (4), Sharp, Deformation, Counterexample (2))

Criteria: filters Q1-Q6 of `QUALITY_PASS.md`. Branch `impl/qb`, starting at `e77bc7c`.

## Checks on the final tree
* `scripts/lbuild StrictDensity` succeeds. The only warnings are the `sorry`s of `Abstract/Frame`, `Fock/WeakLimits` and `Fock/Strict`,
  which are outside this pass. So nothing that depends on them is axiom-free yet; `#print axioms` was not run.
* `check_statements.py scaffold-reviewed .` reports two **private** declarations and no public one: `exists_gauge_ball` (the unused
  hypothesis `_hφ` was removed) and `continuous_mul_exp_neg` (was private in `Kernel`, is now public in `Local`).
* The 15 files contain no `sorry`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats`; no line exceeds 100 characters.
* `linter.flexible` on scratch copies of the 15 files (with a positive control): no warning.
* `#lint` (14 linters, `in StrictDensity`, importing `Counterexample` and `Deformation`): 3 findings, all `unusedArguments`:
  `one_le_lowerDensity`, `upperDensity_le_one` (`[NeZero n]`, frozen), and a private lemma of `Abstract/Fekete`.
* Longest declarations: 104 lines with docstring.

## Q1: library duplicates
Replaced: an own integrability proof of `e^{-c‖z-w‖}` and `eLpNorm_exp_lt_top` by Tau Ceti's `integrable_exp_neg_mul_norm`,
`memLp_exp_neg_mul_norm`; two copies of the volume of a ball by `Measure.addHaar_real_ball_of_pos`; a private lemma by
`TendstoLocallyUniformly.tendsto_at`; `contDiff_real_of_differentiable` by `Differentiable.contDiff_of_finiteDimensional`; inline proofs
by `levi_eq_zero_of_notMem_tsupport` (vendored).

Kept: `norm_iteratedDeriv_le_of_re_sub_le` (`SizeControl`, private): Tau Ceti's `Complex.norm_iteratedDeriv_le_borelCaratheodory` would
replace it, but its module is not prebuilt. `abs_sqrt_one_add_sq_sub_le`: Tau Ceti's `abs_sqrt_one_add_sq_sub_sqrt_one_add_sq_le`
is a different bound.

Search: keyword `grep` for the plausible helpers and `exact?` on 8 statements (with the project imported, and again with Mathlib only
for three of them). Most helper lemmas were not searched one by one.

## Q2: project duplicates
One copy now:
* `Local`: `continuous_mul_exp_neg`, `norm_mul_ofReal_exp`, `contDiff_re_of_differentiable`;
* `Kernel`: `IsWeight_translate` is a translation followed by `IsWeight.sub_re` (the pluriharmonic argument was written twice);
* `KernelDecay/Smooth`: `integrable_mul_conj_mul_exp`, `integrable_and_integral_sq_norm_sub_le`;
* `KernelDecay/Lower` (private): `integrable_and_integral_le_of_le_indicator`;
* `Frame` (private): `tsum_preimage_ball_eq_sum`.

For another pass (outside these files): `lpNorm_two_coe` (`Abstract/Dual`, private) is a case of `lpNorm_eq_enorm` (`Fock/Local`);
it would need the latter in `Abstract/Amalgam`. The comparison was by signature text and keywords.

## Q3: hypotheses, instances, imports
* Removed imports: `Abstract.{Frame,Density,WeakSets}` from `Frame/Basic` (moved to `Frame/Localizable` and `Frame`, which use them);
  Tau Ceti imports that arrive transitively in `Frame/Basic`, `Kernel`, `KernelDecay`, `Sharp`. All other imports present at the time of
  the test are needed for their file to compile. `public import` versus `import` was not tested.
* `iInf_upperDensity_eq_one` and `iSup_lowerDensity_eq_one` **do compile without `[NeZero n]`**, when the two theorems of `Frame` are
  also stated without it (tested on scratch copies of the four proofs). The four statements were not changed.

## Q4: proofs
All proofs over about 100 lines were split: `exists_global_gauge`, `exists_interpolation_constant`, `exists_key_estimate`,
`exists_decay_smooth`, `exists_approx_smooth`, `exists_small_solution`, `exists_diagonal_ge_smooth`, `exists_gauge_growth`,
`tendsto_fockKernel`, `tendstoUniformly_diagonal`, `lintegral_sq_le_of_oscillation`, `upperDensity_le_one`,
`exists_interpolating_and_sampling`. Some declarations of 80-104 lines remain (`exists_abs_sub_le` and others); each is one argument.

## Q5: names and docstrings
Every public declaration of the 15 files has a docstring. No public declaration present at `scaffold-reviewed` was renamed or removed.
Removed public helpers that were added after it and are used nowhere else: `contDiff_real_of_differentiable`,
`volume_real_ball_eq_pow_mul`, `integrable_exp_neg_mul_norm_sub`, `eLpNorm_exp_lt_top`.

Proposed renames (not done: the names are frozen or used by other branches):

| Now | Proposed |
|---|---|
| `IsWeight_translate` | `FH.IsWeight.translate` |
| `IsWeight_const_mul` | `FH.IsWeight.const_mul` |
| `IsWeight_mono` | `FH.IsWeight.mono` |

## Q6: blueprint
`M08-M11_fock.md`, `M12-M18_fock.md` (not M14, M16) and `M19_counterexample.md` were corrected where the proofs differ. The comparison
was by reading the plans against the proofs, not line by line.

Not run: `lake comparator`.
