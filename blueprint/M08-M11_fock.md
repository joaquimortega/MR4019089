# M08 Fock/Local
Every `IsWeight m M φ` with `n ≥ 1` has `0 < m ≤ M`; for `n = 0` `Cn 0` is a point (treat `n = 0` apart, or replace `M` by `max M 0`, `IsWeight` is monotone in `M`).
**Smoothing** (public helper `IsWeight.exists_smooth`): for `δ > 0` there is `ψ` smooth, `IsWeight m M ψ`, `|φ-ψ| ≤ δ` everywhere: `ψ = (∫k)⁻¹ avg k φ`, `k` an `IsCutoff (r/2) r`, `M r² ≤ δ`; `IsWeight.levi_inv_mul_avg_mem`, `IsWeight.abs_avg_sub_le`,
`abs_inv_mul_sub_le`; the pointwise bounds of `levi` give `IsWeight` by `integral_mul_levi`.
* `exists_submean`: smooth case `weighted_submean` (kernel `k` = `IsCutoff (r/2) r`, divide by `∫k`); then `δ → 0` with `|φ-ψ| ≤ δ`, constant `e^{pMr²}/∫k`. (`f` is only holomorphic on `ball z r`; if the right side is `∞` nothing to prove; convert `∫` to `∫⁻`, `k` has compact support in the open ball so everything is integrable.)
* `exists_global_gauge`: translate to `z₀ = 0`; `ψ` smooth with `|φ-ψ| ≤ 1`; `exists_entire_approx` gives `H, a` with `ψ - Re H = 2 Re a =: q`, `∫|a|²e^{-|z|²} ≤ A(n,M)`. `±q + M|x-z|²` has `levi ≥ 0`: `mul_integral_le_of_levi_nonneg` with a cut-off `(1/2,1)`:
  `|q(z)| ≤ C(∫_{ball z 1}|q| + M)` and `∫_{ball z 1}|q| ≤ C (e^{(‖z‖+1)²} A)^{1/2}`. So `C(R) = 1 + C((e^{(R+1)²}A)^{1/2} + M)`.
* `exists_modulus`: `u = φ - Re H` satisfies the same Levi bounds as `φ`, so for `k` an `IsCutoff (r/2) r`, `r ≤ 1/2`, `u_r = (∫k)⁻¹avg k u`: `|u_r-u| ≤ M r²` (`abs_avg_sub_le`, `u` is an `IsWeight`), and on `ball z₀ 1`
  `|u_r(z)-u_r(w)| ≤ C·sup_{ball z₀ 2}|u| · (∫k)⁻¹∫|k(x-z)-k(x-w)|dx ≤ C(r)·C·‖z-w‖`. Choose `r` with `M r² ≤ ε/4`, then `δ`.
* `exists_abs_sub_le`: `δ ≤ 1/4`. Gauge `H` at `z` with `|φ-Re H| ≤ C₂` on `ball z 2`. `g = f e^{-H}` is entire, `|f|e^{-φ} = |g| e^{-u}`. On `ball z (1/2)`: `|g| ≤ C S`, `S = ∫_{ball z 1}|f|e^{-φ}` (submean with radius `1/2`), Cauchy:
  `|g(z)-g(w)| ≤ C S‖z-w‖` (`TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`), and `|e^{-u(z)}-e^{-u(w)}| ≤ e^{C₂}·|u(z)-u(w)|`-type bound with `exists_modulus`.
* `exists_le_mul_dist`: the same with `g(w) = 0`; for `dist ≥ 1/4` trivial.
* `fockNorm_eq_eLpNorm`: `p<∞`: same norm of values; `p = ∞`: `essSup` of a continuous function is its supremum (`volume` is positive on open sets).
* `exists_bessel`: sum `exists_submean` (`r=1`) over `Λ`; `∑ 1_{ball λ 1} ≤ N`; `N^{1/p} ≤ N` for `N ≥ 1` (`N = 0` forces `Λ = ∅`).
* `exists_interpolation_constant`: Baire. `X = lp (fun _ : Λ ↦ ℂ) p` (complete), data `a_x = b_x e^{φ(x)}`. `X_k = {b | ∃ f, MemFock φ p f, fockNorm ≤ k, f|Λ = a}`, `⋃X_k = X`. `X_k` is closed: `b_j → b`, `f_j` locally bounded (submean), Montel (`TauCeti…montel`), Fatou gives
  `fockNorm f ≤ k`. Some `X_k ⊇ ball b₀ r`; then `ball 0 r ⊆ X_{2k}` by differences; scale. (`seqNorm < ∞` ⇔ `b ∈ lp`.)
* `isSeparated_of_isInterpolatingSeq`: data `e^{φ(λ)}` at `λ`, `0` elsewhere: `fockNorm φ p f ≤ C`, so `|f|e^{-φ} ≤ C'` (submean) and `exists_le_mul_dist` with `f(λ')=0`: `1 ≤ C''‖λ-λ'‖`.

# M09 Fock/Kernel
Let `H` = closure-free: `fockSubmodule φ` is closed in `L²` (submean ⇒ locally uniform convergence ⇒ holomorphic limit); point evaluations are bounded; Riesz (`InnerProductSpace.toDual`) gives `K_w`; choose for each class its unique entire representative. All identities follow from
`f(w) = ⟪K_w, f e^{-φ}⟫`. `conj`: `K(z,w) = ⟪K_z,K_w⟫`. Joint continuity: `w ↦ K_w ∈ L²` is continuous (`‖K_w-K_{w'}‖ = sup_{‖f‖≤1}|f(w)-f(w')e^{…}|` by local equicontinuity), and evaluation is locally bounded.
`IsReproducingKernel.eq`: `K_w - K'_w ∈ A²` is orthogonal to itself. `fockKernel_translate`: the right side satisfies `IsReproducingKernel` for the new weight (change of variables). `IsWeight_translate`: `levi_re_eq_zero` with `integral_mul_levi`, translation of test functions.
`isSamplingSeq_translate_iff`, `isInterpolatingSeq_translate_iff`: `f ↦ e^H f(·-ζ)` is a bijection of `A^p` that preserves the weighted moduli; prove one implication for all data and apply it to `-ζ` and `-H(·+ζ)`.

# M10 Fock/KernelDecay
All constants depend on `n, m, M`. Smooth weights first; the weight of Hörmander's theorem is `2φ`, `levi (2φ) ≥ 2m`.
1. Upper bound: `|K_w(w)|² ≤ C e^{2φ(w)}‖K_w‖² = C e^{2φ(w)}K(w,w)`, so `K(w,w)e^{-2φ(w)} ≤ C`.
2. **Key identity.** `F` smooth with compact support, `u` the canonical solution (`FH.exists_canonical_solution`) of `∂̄u = ∂̄F`. `h = F-u` is entire, in `A²_φ`, and `u ⟂ A²_φ`: `h(w) = ∫ F conj(K_w)e^{-2φ}`. `FH.localized_estimate` (`κ = min(2m, √(m/2))`, `c=2m`) at `z₀ = w`.
3. Decay. `‖z-w‖ ≥ 3`, `θ` a cut-off `(1/2,1)` around `z`, `F = θK_w`. `F = 0` near `w`, so `∫θ|K_w|²e^{-2φ} = -u(w)`. `u` is holomorphic on `ball w 1`; submean for `|·|²`:
   `|u(w)|²e^{-2φ(w)} ≤ C∫_{ball w 1}|u|²e^{-2φ} ≤ C'∫|u|²e^{-2φ}e^{-κ√(1+|·-w|²)} ≤ C''∫|∂̄θ|²|K_w|²e^{-2φ}e^{-κ√…} ≤ C''' e^{-κ‖z-w‖}K(w,w)`. Hence `∫_{ball z 1/2}|K_w|²e^{-2φ} ≤ C e^{2φ(w)}e^{-κ‖z-w‖/2}`; submean at `z`. For `‖z-w‖<3` use step 1 and Cauchy-Schwarz.
4. Lower bound of the diagonal. Translate to `w = 0`; `H` a gauge, `|φ-Re H| ≤ C` on `ball 0 2`; `θ` cut-off `(1/2,1)`, `F = θe^H`. Weight `Φ = 2φ - m|z|² + (n+1)log(|z|²+t²)`, `0<t≤1`: smooth, `levi Φ ≥ m` since `levi log(|z|²+t²)(v) = (|v|²(|z|²+t²) - |⟪z,v⟫|²)/(|z|²+t²)² ≥ 0`.
   `FH.hormander`: `∫|u|²e^{-Φ} ≤ m⁻¹∫|∂̄θ|²e^{2Re H}e^{-Φ} ≤ C` (on `1/2≤|z|≤1`), `C` independent of `t`. `e^{-Φ} ≥ c e^{-2φ}` everywhere (`e^{m|z|²} ≥ c(|z|²+1)^{n+1}`), so `u ∈ L²(e^{-2φ})` with norm `≤ C`; on `ball 0 t` `e^{-Φ} ≥ (2t²)^{-(n+1)}e^{-2φ}`, so submean with radius `t/2 `
   (constant `C t^{-2n}`, `u` is holomorphic there) gives `|u(0)|²e^{-2φ(0)} ≤ C t²`. Fix `t` with `|u(0)|e^{-φ(0)} ≤ ½|e^{H(0)}|e^{-φ(0)}`. `h = F-u ∈ A²`, `‖h‖ ≤ C`, `|h(0)|e^{-φ(0)} ≥ c`; `sq_norm_le_fockKernel`.
   Submean with radius `t/2`: use `weighted_submean` directly to see the constant `∫k ~ t^{2n}`, or scale; alternatively apply `exists_submean` with the fixed `t`: `t` is chosen after the constant, so the explicit power is needed.
5. Approximate reproducing formula. `χ(z) = Real.smoothTransition (R - √(1+‖z-w‖²))`: smooth, `1` where `√ ≤ R-1`, `0` where `√ ≥ R` (so supported in `ball w R`), `|∂̄χ| ≤ C`, `∂̄χ ≠ 0` only if `R-2 ≤ ‖z-w‖ ≤ R`. `F = χf`; by 2, `f(w) = ∫χf conj(K_w)e^{-2φ} + u(w)`, and for `R ≥ 4` as in 3
   `|u(w)|²e^{-2φ(w)} ≤ C S²R^{2n}e^{-κ(R-1)}`. Replacing `χ` by `1_{ball w R}` costs `S∫_{‖z-w‖≥R-2}C e^{-c‖z-w‖}`. For `2≤R<4` everything is `≤ CS`.
6. General weights. `φ_ε` smooth, `|φ-φ_ε| ≤ ε`, same `m,M`. The spaces coincide and the norms are `e^{±ε}`-equivalent; `K_ε(w,w) → K(w,w)`, `‖K_{ε,w}-K_w‖²_φ ≤ K(w,w) - 2K_ε(w,w) + e^{2ε}K_ε(w,w) → 0`, so `K_ε(z,w) → K(z,w)`; pass to the limit in 1-5 (dominated convergence on `ball w R`).
* `MemFock.reproduces`: `|f|e^{-φ}` is bounded (submean); 5 with `R → ∞`; the integrand is integrable by the decay. `MemFock.mono`: submean and `∫|f|^q ≤ sup^{q-p}∫|f|^p`.

# M11 Fock/Frame
* Proposition 7.7. **The frame of the paper does not work** (NOTEBOOK). Take `F_γ = K~(·,γ)`, `γ ∈ Γ`, a maximal `δ`-separated set (`exists_separated_net univ`) with Voronoi-type measurable partition `Q_γ ⊆ ball γ δ` (`Γ` countable: `Q_γ = ball γ δ \ ⋃_{earlier}`); `⟪F_γ,f⟫ = f(γ)` for `f = ge^{-φ}` (exactly, no unimodular factor).
  Upper bound: `exists_bessel`. Lower bound: on `Q_γ`, `||f(z)|-|f(γ)|| ≤ ε∫_{ball z 1}|f|` (`exists_abs_sub_le`), so `‖f‖₂ ≤ (∑|Q_γ||f(γ)|²)^{1/2} + ε‖∫_{ball · 1}|f|‖₂ ≤ (v∑|f(γ)|²)^{1/2} + εC‖f‖₂`. Choose `ε = 1/(2C)`, then `δ`.
  Envelope `C e^{-c‖x‖}`. Uniformity: `exists_abs_sub_le` with `‖f‖_∞ ≤ 1`. Range spaces: `mem_rangeSpace_iff` with the kernel of `exists_isLocFrame`; it equals `K~`: `L = K-K~` is Hermitian and continuous, `∫L(x,z)f(z)dz = 0` for `f ∈ V`, and `K(·,w)`, `K~(·,w)` are in `V`, so `∫|L(x,z)|²dz = 0`; `f = K~f` ⇔ `f = ge^{-φ}`, `g` entire (holomorphy of `∫K(z,w)…dw`: `K(·,w)` entire and locally dominated); (⊇) `MemFock.reproduces`.
* Theorem 3.4: `IsSamplingSeq φ p Λ ↔ IsSamplingFor (rangeSpace F p) p Λ` by `fockNorm_eq_eLpNorm`, `seqNorm_eq_lpNorm`. Interpolating sets are separated (M08) so relatively separated.
* `isRelativelySeparated_of_isSamplingSeq`: `f = K_x e^{-φ(x)}`: norm `≤ C`, `|f(y)|e^{-φ(y)} ≥ c/2` for `‖x-y‖ ≤ δ` (`exists_abs_sub_le`), so `#(Λ∩ball x δ) ≤ C`; cover unit balls.
* `isSamplingSeq_top_of_subset`: the upper inequality for `p = ∞` holds for every set and every `φ`, with constant `1` (both norms are suprema). `exists_separated_isSamplingSeq_subset`: `K` the sampling constant, `δ` from `exists_abs_sub_le` (with the integral bounded by `|ball 1| ‖f‖_∞`) such that `||f(z)|e^{-φ(z)}-|f(w)|e^{-φ(w)}| ≤ ‖f‖/(2K)` for `‖z-w‖ ≤ δ`, `Λ'` a `δ`-net of `Λ` (`exists_separated_net`): `‖f‖ ≤ K sup_Λ ≤ K sup_{Λ'} + ‖f‖/2`.
* `isInterpolatingSeq_of_gram`: `k_λ = K~_λ` in `L²`, `exists_localized_inverse`, `l_λ = e^{…}∑_x K_x B_xλ`, `isInterpolatingSeq_of_lagrange`.
* Mass bounds: `exists_kernel_bounds`.
* Theorem 2.1 (a): `k_λ = K~_λ` is a frame of `V²`; M03 with `H = fockSubmodule φ` gives `B`, `K~(z,w) = ∑∑K~(z,λ)B_{λμ}K~(μ,w)`, so the integral in M07 is `bergmanMass φ a r`. `∑_μB_{λμ}K~(μ,λ) = (BG)_{λλ}`, `BG = P` an orthogonal projection of `ℓ²(Λ)`, with diagonal bounded by `1` (third conclusion of `exists_localized_pseudoinverse`, `K~(μ,λ) = ⟪k_μ,k_λ⟫`). So `bergmanMass ≤ #(Λ∩B) + ε(r)r^d`; divide by `bergmanMass ≥ c r^d`: ratio `≥ 1 - ε(r)/c` for all centres; `liminf`.
  (b): `B = G⁻¹`, diagonal `1`; `∑∑K~(z,λ)B_{λμ}K~(μ,z) = ‖projection of K~_z on the span‖² ≤ K~(z,z)`. So `#(Λ∩B) ≤ bergmanMass + ε(r)r^d`.
* Corollary 2.3: for `p < ∞` pass to `p = 2`, `1 ≤ lowerDensity` gives a radius such that every ball of this radius contains a point. `p = ∞`: directly, `f = K_xe^{-φ(x)}`: `c ≤ |f(x)|e^{-φ(x)} ≤ C sup_Λ C'e^{-c‖λ-x‖}`, so `dist(x,Λ) ≤ R`. This argument needs no density; use it also for `p<∞` after Theorem 3.4 (`q = ∞`). `n=0`: `Λ ≠ ∅`.
