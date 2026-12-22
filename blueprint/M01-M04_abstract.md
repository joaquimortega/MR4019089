# M01 Abstract/Amalgam
Write `v₁ = volume (ball 0 1)`, `0 < v₁ < ∞`, `volume (ball x r) = r^d v₁`.
* `measurable_sup1`: `{x | a < sup1 Θ x} = ⋃_{y, a<Θ y} ball y 1` is open (`lt_iSup_iff`, symmetry of the ball) for every `Θ`; `measurable_of_Ioi`.
* `exists_amalgamNorm_sup1_le`: `closedBall 0 2` is covered by finitely many `ball e_k 1`; `y ∈ ball x 2` gives `y - x ∈ ball e_k 1`, so
  `sup1 (sup1 Θ) x ≤ sup_{ball x 2} Θ ≤ ∑_k sup1 Θ (x + e_k)`; integrate, translation invariance: `C` = number of balls.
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
  `lpE p g = eLpNorm g p count` for `1 ≤ p` (`TauCeti…eLpNorm_count_eq_tsum`; for `∞` `essSup_count`). `A^{1-1/p} B^{1/p} ≤ C` when `A, B ≤ C`
  (cases `C = 0`, `C = ∞`: `C^{1-1/p} C^{1/p} = C` holds also there for `1 ≤ p`; check `p = 1` and `p = ∞`). The countability of `J` gives σ-finiteness.

# M02 Abstract/Sjostrand
Notation: `ψ(t) = max(0, 1-‖t‖)`, `ψ_l(y) = ψ((l-y)/R)` for `l ∈ E`, `R ≥ 1`; `ψ(0)=1`, supported in the unit ball, 1-Lipschitz. `κ = ∫ψ > 0`, so
`∫ ψ_k(y) dk = κ R^d`. Work with `ℝ≥0∞`-valued functions. Fix a bounded `c`, and put `a(l) = ‖ψ_l(y_·) c‖_p`, `b(l) = ‖ψ_l(x_·)(A c)‖_p` (`lpNorm`).
1. `ψ_l c` has finite support (M01), hence `a(l) ≤ K ‖A(ψ_l c)‖_p ≤ K b(l) + K ‖[A,ψ_l] c‖_p`, with `([A,ψ_l]c)_i = ∑_j A_ij (ψ_l(y_j) - ψ_l(x_i)) c_j` (all sums
   converge absolutely: rows of `Θ` are summable and `c` is bounded). `a` is bounded: at most `N'` nonzero terms, `a ≤ N' ‖c‖_∞` for all `p ≥ 1`.
2. `|c_j| = (κR^d)⁻¹ ∫ ψ_k(y_j)|c_j| dk`, so `|[A,ψ_l]c|_i ≤ (κR^d)⁻¹ ∫ ∑_j T^{lk}_{ij} (ψ_k(y_j)|c_j|) dk`, `T^{lk}_{ij} = Θ(x_i-y_j)|ψ_l(y_j)-ψ_l(x_i)| 1_{‖y_j-k‖≤R}`.
   Minkowski's integral inequality (`TauCeti.MeasureTheory.Integral.MinkowskiIntegral`; `I` countable with counting measure) and Schur:
   `‖[A,ψ_l]c‖_p ≤ (κR^d)⁻¹ ∫ V(l-k) a(k) dk`, `V(l-k)` a bound of the row and column sums of `T^{lk}`.
3. Schur bounds. (i) Always `|ψ_l(y)-ψ_l(x)| ≤ min(1, ‖x-y‖/R)`, so sums are `≤ C N e(R)`, `e(R) = ∫ sup1Θ(u) min(1,(‖u‖+1)/R) du` (symmetrize `Θ` first:
   replace it by `Θ(x)+Θ(-x)`). `e(R) → 0` by dominated convergence. (ii) If `‖l-k‖ > 4R`: `‖y_j-k‖≤R` gives `ψ_l(y_j)=0`, a nonzero term has `‖x_i-l‖≤R`, so
   `x_i-y_j ∈ closedBall (l-k) (2R)` and the sums are `≤ C N ∫_{ball (l-k) (3R)} sup1 Θ` (`exists_tsum_indicator_le`).
   Hence `V(t) = C N (e(R) 1_{‖t‖≤4R} + 1_{‖t‖>4R} ∫_{ball t 3R} sup1Θ)` and
   `v := K (κR^d)⁻¹ V` has `∫ v ≤ C' N K (e(R) + ∫_{‖u‖>R} sup1Θ) → 0` (Tonelli: `∫_{‖t‖>4R}∫_{ball t 3R} ≤ vol(ball 0 3R) ∫_{‖u‖>R}`). Choose `R` with `∫ v ≤ 1/2`: depends on `Θ,N,K` only.
4. `a ≤ K b + v ⋆ a` pointwise. Iterate: `a ≤ ∑_{m<M} v^{⋆m} ⋆ (K b) + v^{⋆M} ⋆ a`, last term `≤ 2^{-M} sup a → 0`. With `w = ∑_{m≥1} v^{⋆m}`, `∫ w ≤ 1`: `a ≤ K b + K (w ⋆ b)`.
   (Mathlib: `lconvolution`, `⋆ₗ`, associativity `lconvolution_assoc`; or define the iterates by recursion as operators `f ↦ ∫ v(l-k) f(k) dk`.) `b` measurable: countable sums.
5. `b(l) ≤ ∑_i ψ_l(x_i)|(Ac)_i|` (ℓ^p norm ≤ ℓ¹ norm), and `|c_j| = ψ_{y_j}(y_j)|c_j| ≤ a(y_j)`. So
   `W(t) = K (ψ(-t/R) + ∫ w(-t-s) ψ(s/R) ds)`, evaluated at `t = x_i - y_j`: `|c_j| ≤ K ∑_i [ψ((y_j-x_i)/R) + ∫ w(y_j-k) ψ((k-x_i)/R) dk] |(Ac)_i|`, a function of `x_i - y_j`.
   `amalgamNorm W < ∞`: `sup1` of the convolution `≤ w ⋆ sup1(ψ(·/R))`, integral `≤ 1 · ∫ sup1 ψ(·/R) < ∞` (bounded, compact support).

   Measurability: `V` (so `v`, `w`) by `Measurable.lintegral_prod_right'`; `a`, `b` are countable sums or suprema. For `p = ∞` Minkowski is `sup ∫ ≤ ∫ sup`.

# M03 Abstract/Dual
(`X^N` below: this `N` is an exponent, not the bound of the separation.)
Let `T : H → ℓ²(J)`, `(Tf)_j = ⟪k_j, f⟫`. Bounded: `‖∑ c_j k_j‖² = ∑ conj c_i G_ij c_j ≤ C‖c‖²` by Schur, `G_ij = ⟪k_i,k_j⟫`; so `T* c = ∑ c_j k_j`, `TT* = G`.
`exists_localized_pseudoinverse`: `‖Tf‖² ≥ a‖f‖²`. Then `ran T` is closed, `ker G = (ran T)^⊥`, and for `x = Tf`: `‖x‖² = ⟪f, T*x⟫ ≤ a^{-1/2}‖x‖‖T*x‖`, so
`‖T*x‖ ≥ √a‖x‖`, `‖Gx‖ = ‖T T*x‖ ≥ a‖x‖`. Let `P` be the orthogonal projection onto `ran T` (commutes with `G`).
1. `X = (2/a) G`. For `|ω| = 1`: `‖(1-ωX)c‖ ≥ ‖c‖`: on `ran T` `‖ωXx‖ ≥ 2‖x‖`, on `ker G` it is the identity, and the two parts are orthogonal.
   Matrix of `1-ωX`: envelope `Θ₁ = 1_{ball 0 1}·1 + (2/a)Θ` (diagonal entries are at `y_j - y_j = 0`; distinct `j` with the same point are harmless: the entry is `0 ≤`).
   M02 with `p = 2`, `K = 1` gives `W₁`, the same for all `ω`. `1-ωX` is invertible (it preserves both subspaces; on `ran T` `X` is selfadjoint `≥ 2`, `|1-ωt| ≥ 1`; or: bounded below and
   its adjoint `1-ω̄X` too). Column `c = (1-ωX)⁻¹ e_m`: `|c_j| ≤ ∑_i W₁(y_i-y_j) δ_im = W₁(y_m-y_j)`.
2. `∏`/partial fractions: `(1-X^N)⁻¹ = (1/N) ∑_{ω^N=1} (1-ωX)⁻¹` (check: `∑_ω 1/(1-ωt) = N/(1-t^N)`; for operators multiply by `1-X^N = ∏(1-ωX)` or use `∑_{ω}(1-ωX)⁻¹(1-X^N) = ∑_ω ∑_{k<N} ω^k X^k = N`).
   On `ker G` it is `1`; on `ran T` `‖(1-X^N)⁻¹x‖ ≤ ‖x‖/(2^N-1)`. So `(1-X^N)⁻¹ → 1-P`, the entries of `1-P` are bounded by `W₁(y_m-y_j)`.
3. `G+(1-P)` is bounded below by `min(a,1)` and invertible, localized: M02 again gives `W₂` for its inverse. `B := (G+1-P)⁻¹ - (1-P) = G⁺`; `B` selfadjoint; `B G = P = G B`, so `|(BG)_ii| = |⟪e_i, P e_i⟫| ≤ 1`.
4. `⟪h,f⟫`: `T*BT = 1` since `T(T*BT) = GBT = PT = T`, `T` injective. `⟪h,f⟫ = ⟪Th, B Tf⟫ = ∑_i∑_j conj((Th)_i) B_ij (Tf)_j`; absolutely summable over `J×J` by Schur and Cauchy-Schwarz.
`exists_localized_inverse`: `‖T*c‖² ≥ a‖c‖²` on finite `c`, so on `ℓ²`; `⟪Gc,c⟫ ≥ a‖c‖²`; `G` invertible, `‖Gc‖ ≥ a‖c‖`; M02 gives `B = G⁻¹` with `|B_jm| ≤ W(y_m-y_j)`.

# M04 Abstract/Frame
`Θ`, `W` need not be measurable: in every integral or `L^p` norm replace them by `sup1 Θ`, `sup1 W` (`le_sup1`, `measurable_sup1`, `exists_amalgamNorm_sup1_le`). The same in M07.
`kernel_conj`: `kernel_eq` and `kernel_eq'`. `continuous_kernel`: `|F_γ(x)| ≤ sup1 Θ (x₀-γ)` on `ball x₀ 1`, `|G_γ| ≤ C`, dominated series. `integral_kernel_mul_kernel`: `kernel_eq` in the second factor, `reproduces_left`, Fubini.
* `exists_boundedBelow_range` (Theorem 7.1): as in the paper, `Ã c = ((AP)c, (I-P)c)`; index type `Λ ⊕ Γ` with positions in `E` (M02 allows repeated positions, so the lift to `ℝ^{d+1}` is not needed).
  Relative separation of the sum family `≤ 2N`; envelope `1_{ball 0 1} + Θ + W`, `W` from `exists_tsum_mul_le`. For finitely supported `c`: `‖c‖_p ≤ ‖Pc‖_p + ‖(I-P)c‖_p ≤ (K+1)‖Ãc‖_p`.
  Apply the pointwise estimate to the bounded sequence `Pc`, `c ∈ ℓ^q ⊆ ℓ^∞`: `(I-P)Pc = 0` (associativity by absolute convergence), `(AP)(Pc) = A(Pc)`. Then Schur in `ℓ^q`.
* `exists_isLocFrame`: `H = V` (closed, so complete), `k_γ` = class of `F_γ`. `|⟪k_i,k_j⟫| ≤ ∫Θ(x-i)Θ(x-j)dx ≤ W(i-j)` (`exists_lintegral_mul_le`, with reflections). M03 gives `B`.
  `G_γ(x) = ∑_i F_i(x) B_iγ`, `K(x,z) = ∑_{i,j} F_i(x) B_ij conj(F_j(z))`; envelopes by `exists_tsum_mul_le`; continuity: locally uniform convergence (`continuous_tsum` on balls with the bound `sup1 Θ`).
  `⟪h,f⟫ = ∑∑…` for `h, f ∈ V` gives `f = ∫K(·,z)f(z)dz` a.e. (test against `h ∈ V` and against `h ∈ V^⊥`, both sides in `V`); for `f = F_γ` both sides are continuous, so everywhere.
  `V` is a complex subspace, order of `inner`: conjugate-linear in the first variable.
* `mem_rangeSpace_iff`: (→) `f = ∑ c_γ F_γ`, Schur `eLpNorm_tsum_mul_le`, Fubini. (←) `c_γ = ∫ f conj G_γ`, `lpE_lintegral_mul_le`, `f = ∫K f = ∑ c_γ F_γ`.
* `rangeSpace_mono`: `ℓ^p ⊆ ℓ^q`.
* `exists_lpNorm_restrict_le`: `f(λ) = ∑ c_γ F_γ(λ)` with `c_γ = ∫ f conj G_γ`; two Schur tests; constant independent of `p`.
* sampling envelope: matrices `A_{λγ} = F_γ(λ)`, `P_{γγ'} = ∫ F_γ' conj G_γ` (idempotent: `∑_μ P_{γμ}P_{μγ'} = ∫(K F_γ') conj G_γ`). `Pc = (⟪·⟫)` of `f = ∑c_γF_γ`, `APc = f|Λ`, `‖Pc‖_p ≤ C‖f‖_p ≤ C'‖f|Λ‖_p`.
  Use the pointwise estimate from the proof of 7.1 (state it as a separate lemma `|(Pc)_γ| ≤ ∑_λ W(λ-γ)|(A P c)_λ|` for bounded `c`), then `|f(x)| ≤ ∑_γ Θ(x-γ)|(Pc)_γ|` and `exists_tsum_mul_le`.
* `isSamplingFor_of_envelope`: Schur, and `exists_lpNorm_restrict_le`; `V^q ⊆ V^∞`.
* Gram inverse: by the open mapping theorem (or the Baire argument of M08) interpolation has a constant: `a = f|Λ`, `‖b‖_{ℓ^p} ≤ C‖a‖_p`, `f = ∑ b_γF_γ`. For `c` finitely supported on `Λ`,
  `‖c‖_{p'} = sup |∑ a_λ conj c_λ|` over `‖a‖_p ≤ 1` finitely supported `= sup |∑_γ b_γ conj(∑_λ conj F_γ(λ) c_λ)| ≤ C‖A* c‖_{p'}`, `A*_{γλ} = conj F_γ(λ)`. M02 for `A*`, then Schur: `‖c‖₂ ≤ C‖A*c‖₂`.
  With the frame bounds, `⟪𝒢c,c⟫ = ‖∑ c_λ K_λ‖² ≥ C⁻¹ ∑_γ |⟪F_γ, ∑c_λK_λ⟫|² = C⁻¹‖A*c‖²` where `𝒢_{λμ} = K(λ,μ)`, `K_λ = K(·,λ)`, `⟪K_λ,K_μ⟫ = K(λ,μ)`. (The bound `∑|⟪f,F_γ⟫|² ≤ C‖f‖²` is Schur.) M03 `exists_localized_inverse`, `H = L²`.
* Lagrange: `l_a = ∑_x K(·,x) B_xa`. In `V¹`: `mem_rangeSpace_iff`. `isInterpolatingFor_of_lagrange`: `f = ∑ a_λ l_λ`, Schur, reproduces by Fubini.
* `exists_subseq_…`: `c^j_γ = ∫f_j conj G_γ` are bounded by `C‖Θ‖₁`; diagonal subsequence (`Γ` countable) converging for each `γ`; `f_j(x) = ∑c^j_γF_γ(x)`; on `ball 0 R` the tails are uniformly small.
* `tendsto_apply_of_weak`: `g = ∑ b_γ F_γ`, `b ∈ ℓ¹`: the functionals `b ↦ ∑ conj b_γ ⟪…⟫` on `ℓ¹` are pointwise bounded, so by Banach-Steinhaus `sup_{j,γ}|∫f_j conj F_γ| < ∞`; `f_j(x) = ∑_γ (∫f_j conj F_γ) G_γ(x)`; each coefficient
  converges (`g = F_γ ∈ V¹`), tails uniform on compact sets, so `f_j → f₀` locally uniformly.
