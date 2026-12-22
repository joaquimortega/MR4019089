# rv1: the abstract half
Independent referee report on `StrictDensity/Defs.lean`, `StrictDensity/Abstract/*.lean` and `lemma_3_5`, `theorem_7_1`, `lemma_7_4`, `theorem_7_5`, `theorem_7_6` of `StrictDensity/Main.lean`, with
the proofs in `blueprint/M01-M04_abstract.md`, `blueprint/M05-M07_abstract.md`. Read at commit `7ab1957`; `c36db9a` (merged during the review) changes no statement and contains a Lean proof of `Abstract/WeakSets`.

## Verdict per module
| Module | Statements | Proof in the blueprint |
|---|---|---|
| Defs | correct and faithful (one wrong formula number, F7) | - |
| M01 Amalgam | all true, also for `C = 0, ∞`, `N = 0`, `d = 0`, non-measurable `Θ` | correct |
| M02 Sjostrand | true; `W` depends on `Θ, N, K` only (not on `p`, `I`, `J`, `A`) | correct; small omissions (F4) |
| M03 Dual | both true, but **the first one says too little for M11** (F1, blocker) | correct; it also proves the missing part |
| M04 Frame | all true and faithful | correct; F3, F5 |
| M05 WeakSets | all true; bound for separated sets not uniform (F2) | correct (Lean proof without `sorry` is in the tree; I did not rebuild it) |
| M06 Fekete | true and faithful | correct; needs F2, detail F6 |
| M07 Density | true; quantifiers right (`ε` before `K, J, y, B, a, r`) | correct; F3 |
| Main (5 theorems) | faithful; Lemma 3.5 is more general (no relative separation), which is legitimate | reduce to the modules |

I found no false statement. There is one blocker, which is an interface, and no major finding.

## Findings

### F1. `exists_localized_pseudoinverse` (M03) - BLOCKER (true, but not enough for Theorem 2.1 (a))
M11 uses, for a sampling set, that the diagonal of `BG`, `G_ij = ⟪k_i, k_j⟫`, lies in `[0,1]`, "from `(BG)² = BG`, self-adjoint". The theorem gives a hermitian localized `B` with `⟪h,f⟫ = ∑∑ ⟪h,k_i⟫ B_ij ⟪k_j,f⟫`.
This implies `(BG)² = BG`, but not that `BG` is self-adjoint, and the diagonal bound does not follow. `B` is not unique when the frame is redundant.
Example (arithmetic checked in Lean): `H = ℂ`, `J = Fin 2`, `k_0 = k_1 = 1`, `B = diag(5, -4)`. `B` is hermitian, `∑∑ h̄ B_ij f = h̄ f`, all other conclusions hold (for a large enough `W`), and `(BG)_00 = 5`.
So `bergmanMass ≤ #(Λ ∩ B) + ε(r) r^d` cannot be derived from the statement, and Theorem 2.1 (a), then 1.2 (a), would be stuck. The `B` constructed in the blueprint is `G⁺`, for which `BG = P` is the orthogonal projection onto `ran T`, so only the statement must change.

Fix: add one conjunct after the hermitian one,
```lean
(∀ i, ‖∑' l, B i l * inner ℂ (k l) (k i)‖ ≤ 1) ∧
```
Proof to add to M03, step 3: the sum is `(BG)_ii = ⟪e_i, P e_i⟫` and `‖P‖ ≤ 1`. In M11 replace "(get it from `(BG)² = BG`, self-adjoint)" by a reference to this conjunct: `K~(μ,λ) = ⟪k_μ,k_λ⟫`, so
`|∑_{λ∈B} ∑_μ B_{λμ} K~(μ,λ)| ≤ #(Λ ∩ B)`, which is all that is used. Part (b) (interpolation) is fine: `exists_localized_inverse` gives `GB = 1`, and `BG = 1` by conjugation.

### F2. `IsSeparated.isRelativelySeparated` (M05) - minor (interface)
It gives a bound `N` that depends on the set. M06 (tails over `Λ^N`, uniformly in `N`), M14 (`exists_limit_dependent`), M15 and M16 use a bound that depends only on the separation constant. `WeakConv.encard_le` also needs one `N` for all `j`. Fix: add a public lemma
```lean
theorem exists_encard_le_of_le_dist {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ Λ : Set E,
    (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b) → ∀ x, (Λ ∩ ball x 1).encard ≤ N
```
(cover `ball 0 1` by finitely many balls of radius `δ/2`, translate; each contains at most one point).

### F3. Envelopes are not measurable - minor (blueprint, M04 and M07)
`Θ`, `W` are arbitrary functions, but `eLpNorm_tsum_mul_le`, `lpE_lintegral_mul_le` need `Measurable fun x ↦ k x j`, and Tonelli needs measurability too. The blueprint applies them directly to `W(a - x)` (`isSamplingFor_of_envelope`) and to `Θ(z - y_i)`, `Θ 1_{‖·‖>ρ}` (M07).
Fix, one sentence at the start of M04 and M07: "in every integral or `L^p` norm replace `Θ`, `W` by `sup1 Θ`, `sup1 W` (`le_sup1`, `measurable_sup1`, `exists_amalgamNorm_sup1_le`)". Where the kernel is `‖F_γ x‖ₑ`, `‖l_a x‖ₑ`, `‖K x z‖ₑ` it is continuous and nothing changes.

### F4. M02, M03 - minor (text of the proof)
* M02, step 5: the first formula for `W` is garbled (`∫ w(-t-s... )`). It should read `W(t) = K (ψ(-t/R) + ∫ w(-t-s) ψ(s/R) ds)`, evaluated at `t = x_i - y_j`; the "precisely" formula after it is right.
* M02: say that `V` (hence `v`, `w`) is measurable (`t ↦ ∫_{ball t (3R)} sup1 Θ` by `Measurable.lintegral_prod_right'`) and that `a` is measurable, a countable sum or supremum. Both are needed for Tonelli and for the associativity of the convolution. For `p = ∞` Minkowski's inequality is the trivial `sup ∫ ≤ ∫ sup`; `lintegral_Lp_lintegral_le` covers `p < ∞`.
* M03: `N` denotes both the bound of the separation and the exponent in `X^N`. Rename the exponent.

### F5. M04 - minor (helpers not listed)
`kernel_conj` and `continuous_kernel` have no entry (`kernel_eq` with `kernel_eq'`; `|F_γ(x)| ≤ sup1 Θ (x₀-γ)` for `x ∈ ball x₀ 1`, `|G_γ| ≤ C`). The identity `∫ K(x,z) K(z,y) dz = K(x,y)` is used in the Gram inverse and is a hypothesis of `exists_trace_sub_le`;
make it a public lemma of `IsLocFrame` (`kernel_eq`, `reproduces_left`, Fubini).

### F6. M06, step 2 - minor
`exists_subseq_tendstoLocallyUniformly` wants functions of `V^∞`, bounded by `C`, for **every** `j`, but `λ^N ∈ Λ^N` holds only for large `N` (`WeakConv.exists_tendsto`). Put `0` for the other `N`.

### F7. Numbers and names - minor
* `Defs.lean`, `IsUniformlyLocalized`: "(47)" is the arXiv number; it is (55) in the journal, where (47) is the bound of the dual frame. (The other numbers were corrected in `d04db45`.)
* `IsRelSep.exists_encard_le (N) (R)`: `E` is implicit and cannot be inferred from the arguments, and dot notation does not apply (there is no `IsRelSep` argument). Suggest `variable (E) in theorem exists_encard_preimage_ball_le`.
* Many lemmas of M01 (`le_sup1`, `amalgamNorm_mono`, `IsRelSep.countable`, ...) do not use all the instances of the `variable` line, so `linter.unusedSectionVars` fires once the `sorry` is gone (checked for `le_sup1`). `omit [...] in` is the right remedy; `check_statements.py` compares from the keyword on, so it accepts it. Say so in `GUIDE_impl.md`.

### F8. Faithfulness, for the record - no change needed
* Definition 7.3 has `Θ ∈ W(L^∞, L¹)` with essential suprema, Lean has true suprema. Equivalent: if `|F_γ| ≤ Θ(·-γ)` a.e. and `F_γ` is continuous, the local essential supremum of `Θ` is a pointwise envelope with finite `amalgamNorm`.
* `theorem_7_1` drops the continuity of `Θ` and the boundedness of `A`, `P` on `ℓ²` (automatic by Schur). `C` depends on `Θ, N, K` only, as in the paper.
* `theorem_7_6` omits the "in particular" of (i): `f = ∑ a_λ l_λ ∈ V^∞` interpolates `a ∈ ℓ¹`. It follows from what is stated (`mem_rangeSpace_iff`, uniform convergence); optional corollary.
* `IsLocalizedFrame` does not lose anything by quantifying the frame bounds over classes `f ∈ V`: `F_γ ∈ L²`, so the integrals are true integrals.

## What was checked in the proofs
* **M02.** `a ≤ K b + K‖[A,ψ_l]c‖` uses the hypothesis only on the finitely supported `ψ_l c`. Commutator formula; insertion of `∫ψ_k(y_j)dk = κR^d`; both Schur bounds, rows and columns, with the symmetrized `Θ`; `closedBall (l-k) 2R` thickened by `1` is inside `ball (l-k) 3R` because `R ≥ 1`;
  `∫v → 0` with the factor `R^{-d}` cancelled in both parts; iteration with `sup a < ∞`; `∫w ≤ 1`; the final kernel is a function of `x_i - y_j`. Cases `K = 0`, `N = 0`, `d = 0`, `p = ∞`. `I`, `J` in different universes only cost a maximum of two constants.
* **M03.** `‖Gx‖ ≥ a‖x‖` on `ran T`; `‖(1-ωX)c‖ ≥ ‖c‖` for `|ω| = 1`, uniform in `ω`; invertibility; `∑_ω (1-ωX)⁻¹ (1-X^N) = N`; norm convergence to `1-P`; localization of `1-P`, then of `(G+1-P)⁻¹`; `BG = GB = P`; `T*BT = 1`; summability over `J × J`; order of the conjugations. Repeated positions are harmless.
* **M04.** `(I-P)P = 0` for bounded sequences, sum index type with bound `2N`, constants independent of `p, q`. Orientation of all envelopes (`W(a-x)` against `W(x-a)`). Fubini for `f ∈ L^p`, `p < ∞`. Duality for the Gram matrix with `c` of finite support, for `p = 1` and `p = ∞` too; Bessel bound; `⟪K_λ,K_μ⟫ = K(λ,μ)`.
  Banach-Steinhaus in 7.4 is needed (no boundedness of `f_j` is assumed) and is correctly used.
* **M05.** Arzelà-Ascoli with empty `Λ_j`; the contraction argument of `exists_dist_lt` (`s + ρ/4 - 3ρ/4 < s`); in Lemma 3.5 (ii) the subsequence is absorbed by `k` in `weakConv_iff`.
* **M06.** Existence of the maximum, uniform separation, limit of the sums (points of `Λ^N` in a closed ball are matched injectively with points of `Λ`), density of `⋃P_N` in the norm of the coefficients, `Γ` finite or empty.
* **M07.** The identity for the difference, the bound `∑_j |B_ij||K(y_j,z)| ≤ C`, far pairs `≤ C r^d ω(ρ)`, near pairs in the shell, `ρ = √r`, `d = 0` treated apart. The bounds hold for all `r ≥ 1` with this `ρ`, so no separate argument for small `r` is needed.
