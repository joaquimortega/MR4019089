# M01 Abstract/Amalgam
Write `v₁ = volume (ball 0 1)`, `0 < v₁ < ∞`, `volume (ball x r) = r^d v₁`.
* `measurable_sup1`: `{x | a < sup1 Θ x} = ⋃_{y, a<Θ y} ball y 1` is open (`lt_iSup_iff`, symmetry of the ball) for every `Θ`; `measurable_of_Ioi`.
* `exists_amalgamNorm_sup1_le`: `closedBall 0 2` is covered by finitely many `ball e_k 1`; `y ∈ ball x 2` gives `y - x ∈ ball e_k 1`, so
  `sup1 (sup1 Θ) x ≤ sup_{ball x 2} Θ ≤ ∑_k sup1 Θ (x + e_k)`; integrate, translation invariance: `C` = number of balls.
* `amalgamNorm_indicator_one_ball_lt_top`: the local supremum of `1_{ball 0 r}` is at most `1_{ball 0 (r+1)}`.
* `tendsto_setLIntegral_norm_gt`: dominated convergence; used in M02, M06 and M07 for the tails of `sup1 Θ`.
* `amalgamNorm_exp_lt_top`: `sup1 ≤ ofReal (|C| e^c e^{-c‖x‖})`; `TauCeti…integrable_exp_neg_mul_norm`.
* bounded: `Θ x ≤ sup1 Θ u` for `u ∈ ball x 1`; so `Θ x · v₁ ≤ amalgamNorm Θ`.
* `IsRelSep.exists_encard_le`: cover `ball 0 R` by `k` unit balls: `N' = k N`. `countable`: `J = ⋃_m y⁻¹'(ball 0 m)`, each finite.
* `exists_tsum_le`: `Θ (y_j - z) v₁ ≤ ∫ 1_{ball (y_j - z) 1} sup1 Θ`. Sum over `j` (`lintegral_tsum`), and
  `∑_j 1_{ball (y_j - z) 1}(u) = #{j | y_j ∈ ball (u+z) 1} ≤ N`. `C = v₁⁻¹`. The indicator version is the same with `ball (y_j-z) 1 ⊆ thickening 1 S`.
  Measurability of the terms: `measurable_sup1` and indicators of balls.
* `exists_tsum_mul_le`: for `u ∈ ball (y_j) 1`: `Θ(x-y_j) ≤ sup1 Θ (x-u)`, `Θ'(y_j-z) ≤ sup1 Θ' (u-z)`. As above the sum is
  `≤ N v₁⁻¹ ∫ sup1 Θ (x-u) sup1 Θ' (u-z) du =: W(x-z)`, `W(t) = N v₁⁻¹ ∫ sup1 Θ (t-s) sup1 Θ' (s) ds` (put `u = z+s`).
  `sup1 W (t) ≤ N v₁⁻¹ ∫ sup1 (sup1 Θ) (t-s) sup1 Θ' (s) ds`; Tonelli: `amalgamNorm W ≤ N v₁⁻¹ amalgamNorm (sup1 Θ) · amalgamNorm Θ'`.
  `exists_lintegral_mul_le` is the same without `N v₁⁻¹`.
* Schur: `TauCeti.eLpNorm_lintegral_mul_le` (file `MeasureTheory/Integral/SchurTest`) with counting measures (`⊤` σ-algebra on `J`);
  `lpE p g = eLpNorm g p count` for `1 ≤ p` (`TauCeti…eLpNorm_count_eq_tsum`; for `∞` `eLpNorm_count_top`). Both row and column bounds are `C`, and
  `C^{1-1/p} C^{1/p} = C` for every `C ∈ [0,∞]` and `1 ≤ p ≤ ∞`. The countability of `J` gives σ-finiteness.

# M02 Abstract/Sjostrand
Notation: `ψ(t) = max(0, 1-‖t‖)`, `ψ_l(y) = ψ((l-y)/R)` for `l ∈ E`, `R ≥ 1`; `ψ(0)=1`, supported in the unit ball, 1-Lipschitz. `κ = ∫ψ > 0`, so
`∫ ψ_k(y) dk = κ R^d`. Work with `ℝ≥0∞`-valued functions. Fix a bounded `c`, and put `a(l) = ‖ψ_l(y_·) c‖_p`, `b(l) = ‖ψ_l(x_·)(A c)‖_p` (`lpNorm`).
1. `ψ_l c` has finite support (M01), hence `a(l) ≤ K ‖A(ψ_l c)‖_p ≤ K b(l) + K ‖[A,ψ_l] c‖_p`, with `([A,ψ_l]c)_i = ∑_j A_ij (ψ_l(y_j) - ψ_l(x_i)) c_j` (all sums
   converge absolutely: rows of `Θ` are summable and `c` is bounded). `a` is bounded: at most `N'` nonzero terms, `a ≤ N' ‖c‖_∞` for all `p ≥ 1`.
2. `|c_j| = (κR^d)⁻¹ ∫ ψ_k(y_j)|c_j| dk`, so `|[A,ψ_l]c|_i ≤ (κR^d)⁻¹ ∫ ∑_j T^{lk}_{ij} (ψ_k(y_j)|c_j|) dk`, `T^{lk}_{ij} = Θ(x_i-y_j)|ψ_l(y_j)-ψ_l(x_i)| 1_{‖y_j-k‖≤R}`.
   Minkowski's integral inequality (`TauCeti.MeasureTheory.Integral.MinkowskiIntegral`; `I` countable with counting measure) and Schur:
   `‖[A,ψ_l]c‖_p ≤ (κR^d)⁻¹ ∫ V(l-k) a(k) dk`, `V(l-k)` a bound of the row and column sums of `T^{lk}`.
3. Schur bounds (`exists_commutator_schur`, `Θ` even: replace it by `Θ(x)+Θ(-x)`). (i) If `‖l-k‖ ≤ 4R`: `|ψ_l(y)-ψ_l(x)| ≤ min(1, ‖x-y‖/R)`, so the sums are
   `≤ C N ‖nearPart Θ R‖`, `nearPart Θ R (t) = Θ(t) min(1,‖t‖/R)`, `‖·‖` the amalgam norm, which tends to `0` as `R → ∞` (`tendsto_amalgamNorm_nearPart`, dominated convergence).
   (ii) If `‖l-k‖ > 4R`: `‖y_j-k‖<R` gives `ψ_l(y_j)=0`, a nonzero term has `‖x_i-l‖<R`, so `x_i-y_j ∈ ball (l-k) (2R)` (`commutator_far`) and the sums are
   `≤ C N ballPart Θ R`, `ballPart Θ R (t) = ∫_{ball t (3R)} sup1 Θ` (`exists_tsum_indicator_le`, both at `l-k` and at `k-l`).
   So `V = commBound Θ R (C N)` and `v := K (κR^d)⁻¹ V` has `∫ v ≤ C' N K (‖nearPart Θ R‖ + ∫_{‖u‖>R} sup1Θ) → 0` (`lintegral_commBound_le`, Tonelli;
   `tendsto_setLIntegral_norm_gt`). Choose `R ≥ 1` with `∫ v ≤ 1/2` (`exists_radius_lintegral_commBound_le`): it depends on `Θ,N,K` only.
4. `a ≤ K b + v ⋆ a` (`windowNorm_le`: the estimate with the norm of the commutator, then the commutator as an average of its blocks). Iterate:
   `a ≤ b' + ∑_{m<M} v^{⋆(m+1)} ⋆ b' + v^{⋆(M+1)} ⋆ a`, `b' = K b`, and the last term `≤ 2^{-(M+1)} sup a → 0`. With `w = ∑_{m≥1} v^{⋆m}`, `∫ w ≤ 1`: `a ≤ K b + w ⋆ (K b)`
   (`exists_econv_neumann`). The convolutions are Mathlib's `lconvolution` (`⋆ₗ`, `lconvolution_assoc`); `lconvolution_eq_lintegral_sub` puts the translation on the first factor.
5. `b(l) ≤ ∑_i ψ_l(x_i)|(Ac)_i|` (ℓ^p norm ≤ ℓ¹ norm), and `|c_j| = ψ_{y_j}(y_j)|c_j| ≤ a(y_j)`. So with `h = ψ(·/R)` and `G = h + w ⋆ h` the envelope is
   `W(t) = K G(-t)`, evaluated at `t = x_i - y_j`. `amalgamNorm W < ∞`: `h ≤ 1_{ball 0 R}`, and `‖w ⋆ h‖ ≤ (∫ w) ‖h‖` (`amalgamNorm_lconvolution_le`).

   Measurability: `ballPart` (so `V`, `v`, `w`) by `Measurable.lintegral_prod_right'`; `a`, `b` are countable sums or suprema. For `p = ∞` Minkowski is `sup ∫ ≤ ∫ sup`.

# M03 Abstract/Dual
(`X^N` below: this `N` is an exponent, not the bound of the separation.)
Let `T : H → ℓ²(J)`, `(Tf)_j = ⟪k_j, f⟫`. Bounded: `‖∑ c_j k_j‖² = ∑ conj c_i G_ij c_j ≤ C‖c‖²` by `2|c_i||c_j| ≤ |c_i|²+|c_j|²` and the row sums, `G_ij = ⟪k_i,k_j⟫`; so `T* c = ∑ c_j k_j`, `TT* = G`.
`exists_localized_pseudoinverse`: `‖Tf‖² ≥ a‖f‖²`. Then `ran T` is closed, `ker G = (ran T)^⊥`, and for `x = Tf`: `‖x‖² = ⟪f, T*x⟫ ≤ a^{-1/2}‖x‖‖T*x‖`, so
`‖T*x‖ ≥ √a‖x‖`, `‖Gx‖ = ‖T T*x‖ ≥ a‖x‖` (`analysis_range_properties`). Let `P` be the orthogonal projection onto `ran T` (commutes with `G`).
1. `X = (2/a) G`. For `|ω| = 1`: `‖(1-ωX)c‖ ≥ ‖c‖`: on `ran T` `‖ωXx‖ ≥ 2‖x‖`, on `ker G` it is the identity, and the two parts are orthogonal.
   Matrix of `1-ωX`: envelope `Θ₁ = 1_{ball 0 1}·1 + (2/a)Θ` (diagonal entries are at `y_j - y_j = 0`; distinct `j` with the same point are harmless: the entry is `0 ≤`).
   M02 with `p = 2`, `K = 1` gives `W₁`, the same for all `ω`. `1-ωX` is invertible: bounded below and its adjoint `1-ω̄X` too
   (`norm_le_norm_one_sub_smul_apply`, `isUnit_of_boundedBelow`). Column `c = (1-ωX)⁻¹ e_m`: `|c_j| ≤ ∑_i W₁(y_i-y_j) δ_im = W₁(y_m-y_j)`.
2. `(1-X^N)⁻¹ = (1/N) ∑_{ω^N=1} (1-ωX)⁻¹` (`average_roots_mul`: multiply each resolvent by `1-X^N = (1-(ωX)^N)`, a geometric sum, and sum over the roots).
   It is `1` on `ker G`; on `ran T` `‖(1-X^N)⁻¹x‖ ≤ ‖x‖/(2^N-1)`. So it converges strongly to `1-P` (`tendsto_average_resolvent`), and the entries of `1-P` are bounded by `W₁(y_m-y_j)`.
3. `G+(1-P)` is bounded below by `min(a,1)` and invertible, localized: M02 again gives `W₂` for its inverse. (`min_mul_norm_le_add_one_sub_starProjection`). `B := (G+1-P)⁻¹ - (1-P) = G⁺`; `B` selfadjoint; `B G = P = G B` (`pseudoInverse_properties`), so `|(BG)_ii| = |⟪e_i, P e_i⟫| ≤ 1`.
4. `⟪h,f⟫`: `T*BT = 1` since `T(T*BT) = GBT = PT = T`, `T` injective. `⟪h,f⟫ = ⟪Th, B Tf⟫ = ∑_i∑_j conj((Th)_i) B_ij (Tf)_j`; absolutely summable over `J×J` by `|conj c_i B_ij d_j| ≤ W(y_i-y_j)(|c_i|²+|d_j|²)` and the row and column sums (`summable_bilinear`).
`exists_localized_inverse`: `‖T*c‖² ≥ a‖c‖²` on finite `c`, so on `ℓ²`; `⟪Gc,c⟫ ≥ a‖c‖²`; `G` invertible, `‖Gc‖ ≥ a‖c‖`; M02 gives `B = G⁻¹` with `|B_jm| ≤ W(y_m-y_j)`.

# M04 Abstract/Frame
Files: `Frame.lean` (statements of Section 7.2 and Theorem 7.5), `Frame/Series.lean` (`lpE`, Schur bounds, series of localized functions: `IsLocFamily`), `Frame/Duality.lean` (Hölder and its sharpness), `Frame/Wiener.lean` (Theorem 7.1), `Frame/DualFrame.lean` (`IsLocFrame`).
`Θ`, `W` need not be measurable: in every integral or `L^p` norm replace them by `sup1 Θ`, `sup1 W` (`le_sup1`, `measurable_sup1`, `exists_amalgamNorm_sup1_le`). The same in M07.
`kernel_conj`: `kernel_eq` and `kernel_eq'`. `continuous_kernel`: `|F_γ(x)| ≤ sup1 Θ (x₀-γ)` on `ball x₀ 1`, `|G_γ| ≤ C`, dominated series. `integral_kernel_mul_kernel`: `kernel_eq` in the second factor, `reproduces_left`, Fubini.
* `exists_boundedBelow_range` (Theorem 7.1): as in the paper, `Ã c = ((AP)c, (I-P)c)`; index type `Λ ⊕ Γ` with positions in `E` (M02 allows repeated positions, so the lift to `ℝ^{d+1}` is not needed).
  Relative separation of the sum family `≤ 2N`; envelope `1_{ball 0 1} + Θ + W`, `W` from `exists_tsum_mul_le`. For finitely supported `c`: `‖c‖_p ≤ ‖Pc‖_p + ‖(I-P)c‖_p ≤ (K+1)‖Ãc‖_p`.
  The pointwise estimate is `exists_envelope_range` (the lower bound for `Ã` is `lpNorm_le_of_range`). Apply it to the bounded sequence `Pc`, `c ∈ ℓ^q ⊆ ℓ^∞`: `(I-P)Pc = 0` (associativity by absolute convergence), `(AP)(Pc) = A(Pc)`. Then Schur in `ℓ^q`.
* `exists_isLocFrame`: `H = V` (closed, so complete), `k_γ` = class of `F_γ`. `|⟪k_i,k_j⟫| ≤ ∫Θ(x-i)Θ(x-j)dx ≤ W(i-j)` (`exists_lintegral_mul_le`, with reflections). M03 gives `B`.
  `G_γ(x) = ∑_i F_i(x) B_iγ`, `K(x,z) = ∑_{i,j} F_i(x) B_ij conj(F_j(z))`; envelopes by `exists_tsum_mul_le`; continuity: locally uniform convergence (`continuous_tsum` on balls with the bound `sup1 Θ`).
  For `f ∈ V` put `d = B·(⟪k_j,f⟫)_j`; the series `∑ d_i k_i` converges in `L²` to an element of `V` which by `⟪h,f⟫ = ∑∑…` has the same inner products as `f`, so `f = ∑ d_iF_i = ∫K(·,z)f(z)dz` a.e. (`exists_coeff_of_mem`); for `f = F_γ` both sides are continuous, so everywhere (`reproduces_of_coeff`).
  `V` is a complex subspace, order of `inner`: conjugate-linear in the first variable.
* `mem_rangeSpace_iff`: (→) `f = ∑ c_γ F_γ`, Schur `eLpNorm_tsum_mul_le`, Fubini. (←) `c_γ = ∫ f conj G_γ`, `lpE_lintegral_mul_le`, `f = ∫K f = ∑ c_γ F_γ`.
* `SD.rangeSpace_mono` (not in the namespace `IsLocFrame`, no frame hypothesis): `ℓ^p ⊆ ℓ^q`.
* `exists_lpNorm_restrict_le`: `f(λ) = ∑ c_γ F_γ(λ)` with `c_γ = ∫ f conj G_γ`; two Schur tests; constant independent of `p`.
* sampling envelope: matrices `A_{λγ} = F_γ(λ)`, `P_{γγ'} = ∫ F_γ' conj G_γ` (idempotent: `∑_μ P_{γμ}P_{μγ'} = ∫(K F_γ') conj G_γ`). `Pc = (⟪·⟫)` of `f = ∑c_γF_γ`, `APc = f|Λ`, `‖Pc‖_p ≤ C‖f‖_p ≤ C'‖f|Λ‖_p`.
  `exists_envelope_range` bounds the coefficients of `f ∈ V^∞` by its values on `Λ` (`exists_envelope_coeff`), then `|f(x)| ≤ ∑_γ Θ(x-γ)|(Pc)_γ|` and `exists_tsum_mul_le`.
* `isSamplingFor_of_envelope`: Schur, and `exists_lpNorm_restrict_le`; `V^q ⊆ V^∞`.
* Gram inverse: by the open mapping theorem interpolation has a constant (`exists_coeff_of_isInterpolatingFor`): `a = f|Λ`, `‖b‖_{ℓ^p} ≤ C‖a‖_p`, `f = ∑ b_γF_γ`. For `c` finitely supported on `Λ`,
  `‖c‖_{p'} = sup |∑ a_λ conj c_λ|` over `‖a‖_p ≤ 1` finitely supported `= sup |∑_γ b_γ conj(∑_λ conj F_γ(λ) c_λ)| ≤ C‖A* c‖_{p'}`, `A*_{γλ} = conj F_γ(λ)` (`exists_lpNorm_le_adjoint`, with `exists_lpNorm_le_enorm_sum`). M02 for `A*`, then Schur: `‖c‖₂ ≤ C‖A*c‖₂`.
  With the frame bounds, `⟪𝒢c,c⟫ = ‖∑ c_λ K_λ‖² ≥ C⁻¹ ∑_γ |⟪F_γ, ∑c_λK_λ⟫|² = C⁻¹‖A*c‖²` where `𝒢_{λμ} = K(λ,μ)`, `K_λ = K(·,λ)`, `⟪K_λ,K_μ⟫ = K(λ,μ)`. (The bound `∑|⟪f,F_γ⟫|² ≤ C‖f‖²` is Schur. This is `exists_riesz_kernel`.) M03 `exists_localized_inverse`, `H = L²`.
* Lagrange: `l_a = ∑_x K(·,x) B_xa`. In `V¹`: `mem_rangeSpace_iff`. `isInterpolatingFor_of_lagrange`: `f = ∑ a_λ l_λ`, Schur, reproduces by Fubini.
* `exists_subseq_…`: `c^j_γ = ∫f_j conj G_γ` are bounded by `C‖Θ‖₁`; a subsequence converging for each `γ` (compactness of a countable product of discs); `f_j(x) = ∑c^j_γF_γ(x)`; on `ball 0 R` the tails are uniformly small.
* `tendsto_apply_of_weak`: `g = ∑ b_γ F_γ`, `b ∈ ℓ¹`: the functionals `b ↦ ∑ conj b_γ ⟪…⟫` on `ℓ¹` are pointwise bounded, so by Banach-Steinhaus `sup_{j,γ}|∫f_j conj F_γ| < ∞` (`integral_mul_conj_synthesis`, `exists_coeff_bound_of_weak`); `f_j(x) = ∑_γ (∫f_j conj F_γ) G_γ(x)`; each coefficient
  converges (`g = F_γ ∈ V¹`), tails uniform on compact sets, so `f_j → f₀` locally uniformly.
