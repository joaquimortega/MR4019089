# M12 Fock/SizeControl
`exists_gauge_growth`. `M = 0`: then `n = 0` (trivial, `H` constant). `M>0`: divide by `M`, so `M = 1`. `B_R = ball 0 R`.
1. `φ_k(z) = 4^{-k}φ(2^k z)` is a weight with the same bounds. `exists_global_gauge` (at `0`, radius `2`): `|φ_k - Re G_k| ≤ C₁` on `B_2`; `H_k(z) = 4^kG_k(2^{-k}z)`: `|φ-Re H_k| ≤ C₁4^k` on `B_{2^{k+1}}`. Subtract imaginary constants: `Im H_k(0) = 0`.
2. `D_k = H_{k+1}-H_k`, `|Re D_k| ≤ 5C₁4^k` on `B_{2^{k+1}}`. `P_k(z) = D_k(0) + D_k'(0)z + ½D_k''(0)(z,z)` (entire), `E_k = D_k-P_k`. For fixed `z ≠ 0` the function `t ↦ D_k(tz)` of one variable is holomorphic with real part bounded by `5C₁4^k` for `|t| < 2^{k+1}/‖z‖`; its Taylor
   coefficients satisfy `|a_i| ≤ 2·5C₁4^k(‖z‖/2^{k+1})^i`, `i ≥ 1` (coefficients of a holomorphic function from its real part; Borel–Carathéodory is in Mathlib as `Complex.borelCaratheodory…`, search). So for `‖z‖ ≤ 2^k`: `|E_k(z)| ≤ C4^k(‖z‖/2^k)³ = C‖z‖³2^{-k}`, and for all `z` `|P_k(z)| ≤ C4^k(1+‖z‖/2^k)²`.
3. `H = H_0 + ∑_k E_k`, locally uniformly convergent, entire. For `j ≥ 0`, `H = H_j - ∑_{k<j}P_k + ∑_{k≥j}E_k`. If `‖z‖ ≤ 2^j` and (`j = 0` or `2^{j-1} < ‖z‖`): `|φ-Re H| ≤ C₁4^j + ∑_{k<j}C(2^k+‖z‖)² + C‖z‖³2^{-j} ≤ C4^j(1+j) ≤ C'(1+‖z‖)²log(2+‖z‖)`.
`density_gauge`: `fockKernel_translate` with `ζ = 0`: `K'(w,w)e^{-2φ'(w)} = K(w,w)e^{-2φ(w)}`.

# M13 Fock/Compactness
* `exists_subseq_weight`: `u_j = φ_j - Re H_j` are weights, bounded on balls, equicontinuous (`exists_modulus` at each point); Arzelà–Ascoli. `isWeight_of_tendsto`: pass to the limit in the integrals against test functions (compact support).
* `tendsto_fockKernel`: `Z` compact, `z, w ∈ Z`. Apply `exists_approx_reproducing` for the weight `ψ` to the function `K_j(·,w)` at `z`: `K_j(z,w) = ∫_{ball z R}K_j(ζ,w)conj K_ψ(ζ,z)e^{-2ψ(ζ)} + O(C_Z e^{-cR})`; for the weight `φ_j` to the function `K_ψ(·,z)` at `w` and conjugate:
  `K_ψ(z,w) = ∫_{ball w R}K_j(ζ,w)conj K_ψ(ζ,z)e^{-2φ_j(ζ)} + O(C_Ze^{-cR})`. (`S`: on `ball _ R`, `|K_j(ζ,w)|e^{-ψ(ζ)} ≤ C e^{φ_j(w)}e^{|φ_j-ψ|}` and `|φ_j-ψ| ≤ 1` there for `j ≥ j(R)`.) The difference of the integrals: the symmetric difference of the balls is far from both points (decay), and `e^{-2ψ}-e^{-2φ_j} → 0` uniformly on
  `ball 0 (R+R_Z)`. So first `R`, then `j`. This replaces the extremal argument of the paper with the same tool (Hörmander with a cut-off).
* `exists_subseq_memFock`: Montel.
* Proposition 4.3: `H_j = -` (gauge of `φ(·-ζ_j)` from `exists_gauge_growth`; `M` replaced by `max M 0`); the previous results.
* Proposition 4.4: by contradiction `δ_j → 0`, `z_j`, differences `≥ ε`. `u_j = φ(·+z_j)-Re H_j → ψ` along a subsequence; `(1+δ_j)u_j → ψ` locally uniformly; both diagonals at `0` tend to `K_ψ(0,0)e^{-2ψ(0)}` (`fockKernel_translate`; use bounds `m/2, 2M` for all these weights, `IsWeight_mono`). Quotient: lower bound (10).

# M14 Fock/WeakLimits
* Proposition 5.1. By Theorem 3.4 `Λ` is sampling for `p = ∞` and relatively separated (bound `N`); envelope inequality (`exists_envelope_of_isSamplingSeq`) with `W`; it is invariant under the translations: `φ_j = φ(·-ζ_j)+Re H_j`, `Λ_j = Λ+ζ_j`, same `W`. Let `f ∈ A^∞_ψ`, `S` its norm. For `R`, and `j ≥ j(R)`,
  `g_j(z) = ∫_{ball 0 R}f(ζ)K_j(z,ζ)e^{-2φ_j(ζ)}dζ`: entire, `|g_j|e^{-φ_j} ≤ CS`, and for `‖z‖ ≤ R/2` `|g_j(z)-f(z)|e^{-φ_j(z)} ≤ CSe^{-cR}` (`exists_approx_reproducing`). Hence for fixed `z`
  `|f(z)|e^{-φ_j(z)} ≤ CSe^{-cR} + ∑_{λ∈Λ_j,‖λ‖<R/2}W(λ-z)(|f(λ)|e^{-φ_j(λ)}+CSe^{-cR}) + CS∑_{‖λ‖≥R/2}W(λ-z)`. `j → ∞`: the points of `Λ_j` in `ball 0 (R/2)` are within `ε` of the finitely many points of `Γ ∩ closedBall 0 (R/2)`, at most `N` near each; then `R → ∞`:
  `|f(z)|e^{-ψ(z)} ≤ N∑_{γ∈Γ}sup1 W(γ-z)|f(γ)|e^{-ψ(γ)}`. `isSamplingSeq_of_envelope` (`Γ` relatively separated by `WeakConv.encard_le`). (The paper does the same cut-off and correction with an `L²` contradiction argument.)
* Proposition 5.2. Theorem 3.4: `p = ∞`. `Γ` is separated. Data `b` on `Γ`, `|b_γ|e^{-ψ(γ)} ≤ 1`. For each `j` the points of `Γ∩ball 0 j'` have different nearest points `γ_j ∈ Λ_j` (`j' → ∞` slowly); data `b_γ e^{φ_j(γ_j)-ψ(γ)}` at `γ_j`, `0` elsewhere; `f_j`, norm `≤ C` (`exists_interpolation_constant`, transported).
  `exists_subseq_memFock`: `f_j → f`, `f(γ) = b_γ`.
* `exists_limit_not_uniqueness`: not sampling with constant `j+1` ⇒ `f_j` with `sup|f_j|e^{-φ_j} = 1`-normalized, `sup_{Λ_j} ≤ 1/(j+1)` (the upper inequality always holds with constant `1`). `x_j` with `|f_j(x_j)|e^{-φ_j(x_j)} ≥ 1/2`, `ζ_j = -x_j`, gauges `H_j` of `φ_j(·+x_j)` (`exists_global_gauge`), subsequences for weights, sets (`exists_subseq_weakConv`),
  functions `e^{H_j}f_j(·+x_j) → f`: `|f(0)|e^{-ψ(0)} ≥ 1/2`, and `f = 0` on `Γ` (`WeakConv.exists_tendsto`).
* Theorem 5.3: (→) 5.1 with `q = ∞`. (←) previous with constant sequences, then Theorem 3.4. A joint limit along `k` is an `IsWeakLimit`.
* `exists_limit_dependent`: as Lemma 5.4 in the paper. `a_j ∈ Λ_j` with `|c^j_{a_j}| ≥ 1/2`. `φ'_j = φ_j(·+a_j)+Re H_j → ψ`, `Λ_j-a_j → Γ` along a subsequence, `Γ` closed and `δ`-separated. `normKernel φ_j z b = u_j(z)conj(u_j(b)) normKernel φ'_j (z-a_j) (b-a_j)`, `|u_j| = 1` (`fockKernel_translate`). Put `d^j_b = c^j_{b+a_j}conj u_j(b+a_j)`.
  For `γ ∈ Γ` the unique point `γ_j ∈ Λ_j-a_j` near it; diagonal subsequence `d^j_{γ_j} → c'_γ`; `0 ∈ Γ`, `|c'_0| ≥ 1/2`. For `z_j → z`: `∑_b d^j_b normKernel φ'_j z_j b → ∑_γ c'_γ normKernel ψ z γ` (points in `ball 0 R` converge, tails `≤ C∑_{‖b‖>R}e^{-c‖z-b‖}` uniformly small, `tendsto_fockKernel`). Apply with `z_j = γ_j → γ`, and with `z_j = z`.
* `eq_zero_of_isInterpolatingSeq`: Gram inverse `B`: `c = B(Gc) = 0` (Fubini for absolutely convergent sums).
* `isInterpolatingSeq_of_boundedBelow`: by homogeneity `‖c‖_∞ ≤ ε⁻¹‖Gc‖_∞` for bounded `c`. M02 (`p = ∞`): pointwise estimate, Schur: `‖c‖₂ ≤ C‖Gc‖₂`. `G ≥ 0` bounded: `⟪Gc,c⟫ ≥ ‖Gc‖²/‖G‖ ≥ a‖c‖²`. `isInterpolatingSeq_of_gram`.

# M15 Fock/Deformation
(a) By 3.4 `p = ∞`, `Λ` relatively separated and relatively dense. If the conclusion fails, there is a subsequence with no sampling set; `exists_limit_not_uniqueness`: `k, ζ_j, H_j, ψ, Γ`. `exists_dist_lt`: `a_j ∈ Λ`, `‖τ_{kj}a_j + ζ_j‖ < R`; subsequence `τ_{kj}a_j+ζ_j → v`. Then `φ(z+τ_{kj}a_j)+Re H_j(z+τ_{kj}a_j+ζ_j) → ψ(z+v)` locally
uniformly, and by `IsCompatibleDeformation` also `φ(z+a_j)+Re H'_j(z) → ψ(z+v)`. `weakConv_iff`, `WeakConv.add_tendsto`: `Λ-a_j → Γ-v`. So `(Γ-v, ψ(·+v))` is a weak limit of `(Λ,φ)`, a uniqueness pair by 5.3; translate back: `Γ` is a uniqueness set for `ψ`. Contradiction. (The constant `C` in the compatibility for all `R, ε`: `H` depends on `R, ε, j`; choose `R = m`, `ε = 1/m` along a slow sequence.)
(b) `Λ` is separated, `τ_jΛ` uniformly separated (`exists_le_dist`; `τ_j` injective on `Λ`). If it fails along a subsequence, `isInterpolatingSeq_of_boundedBelow` with `ε = 1/(j+1)` gives `c^j`; `exists_limit_dependent`: here `a_j = τ(b_j)` is a point of the set, so no density is needed; as in (a) `(Γ,ψ)` is a weak limit of `(Λ,φ)`; 5.2 and `eq_zero_of_isInterpolatingSeq`: contradiction.
* displacement: gauge `H` at `a` (`exists_global_gauge`), `q = φ(a+·)-Re H`; `φ(z+τa)-φ(z+a) = q(z+τa-a) - q(z) + Re(H(z+τa-a)-H(z))`; `exists_modulus` on `ball 0 R`.
* dilations: `(tendsto)`, `(local_isometry)`: `|t-1|R ≤ ε`; `(proper)`: `R' = 2R`. Homogeneous weights: `φ(z+ta) = t²φ(z/t+a)`, `q` as before: `φ(z+ta)-φ(z+a) = t²q(z/t)-q(z) + Re(t²H(z/t)-H(z))`, and `t²q(z/t)-q(z) → 0` uniformly on `ball 0 R` and in `a`.

# M16 Fock/Strict
**Why not the proof of the paper**: NOTEBOOK. Weights below are `tφ`, `t` near `1`, all with bounds `m/2, 2M`.
* `eventually_isSamplingSeq_const_mul`: otherwise `t_j → 1`; `exists_limit_not_uniqueness` for `φ_j = t_jφ`, `Λ_j = Λ`: `t_{kj}φ(z-ζ_j)+Re H_j → ψ`; dividing by `t_{kj}`, `φ(z-ζ_j)+Re H_j/t_{kj} → ψ`; so `(Γ,ψ)` is a weak limit of `(Λ,φ)`; contradiction with 5.3.
* `eventually_isInterpolatingSeq_const_mul`: otherwise `isInterpolatingSeq_of_boundedBelow` + `exists_limit_dependent` for `φ_j = t_jφ`, `Λ_j = Λ`; 5.2 and `eq_zero_of_isInterpolatingSeq`.
* `exists_isSamplingSeq_diff`: otherwise `R_j → ∞`, `Λ'_j ⊆ Λ` `R_j`-separated, `Λ\Λ'_j` not sampling. `exists_limit_not_uniqueness`: `ψ`, `Γ'`, `f ∈ A^∞_ψ`, `f ≠ 0`, `f|Γ' = 0`. Subsequence: `Λ+ζ_j → Γ`, `Λ'_j+ζ_j → Γ''`, `Γ''` has at most one point (`WeakConv.le_dist` for all `R`). `Γ ⊆ closure Γ' ∪ Γ''`. If `Γ'' = {g₀}` let `q(z) = z_0-(g₀)_0`
  (first coordinate, `n ≥ 1`), else `q = 1`. Fix `ε` with `Λ` sampling for `(1+ε)φ`; then `Γ` is a uniqueness set for `A^∞_{(1+ε)ψ}` (5.3 for the weight `(1+ε)φ`, limit `(1+ε)ψ`). For every `ζ`, `F(z) = q(z)f(z)K_{εψ}(z,ζ)` is entire, vanishes on `Γ`, and `|F|e^{-(1+ε)ψ} ≤ C|q(z)|e^{-c‖z-ζ‖}` is bounded. So `F = 0`; at `z = ζ`, `K_{εψ}(ζ,ζ) ≠ 0`:
  `q f = 0`, so `f = 0` off a hyperplane, and `f = 0` by continuity.
* `exists_isInterpolatingSeq_union`. Let `ε ∈ (0,1)` with `Λ` interpolating for `φ₁ = (1-ε)φ`, `φ₂ = εφ`. Claim: there are `ρ`, `U` with `amalgamNorm U < ∞` and for every `p ∈ Cn n` a point `q_p`, `‖q_p-p‖ ≤ ρ+1`, and `f_p` entire, `f_p = 0` on `Λ`, `|f_p(q_p)|e^{-φ(q_p)} = 1`, `|f_p(z)|e^{-φ(z)} ≤ U(z-q_p)`.
  (i) If `a ∈ Λ`, `‖a-p‖ ≤ ρ`: `l_a` Lagrange function for `φ₁` (`exists_lagrange_of_isInterpolatingSeq`), `g(z) = l_a(z)K_{φ₂}(z,a)e^{-φ₂(a)}`, `|g|e^{-φ} ≤ C e^{-c‖z-a‖}`, `|g(a)|e^{-φ(a)} ≥ c`; `f(z) = (z_0-a_0)g(z)`. `exists_abs_sub_le`: `|g|e^{-φ} ≥ c/2` on `ball a t₀`, so at `q_p = a+(t₀/2)e₀` `|f|e^{-φ} ≥ ct₀/4`. Normalize.
  (ii) If `‖a-p‖ > ρ` for all `a ∈ Λ`: `q_p = p`, `f = K_pe^{-φ(p)} - ∑_a K~(a,p)·l^φ_a` with the Lagrange functions for `φ`; `|f(p)|e^{-φ(p)} ≥ c - C∑_{‖a-p‖>ρ}e^{-c‖a-p‖} ≥ c/2` for `ρ` large; envelope by `exists_tsum_mul_le`.
  Now `P` a maximal `T`-separated set of `Cn n`, `Λ' = {q_p : p ∈ P}`: separated by `T-2ρ-2`, relatively dense, disjoint from `Λ`. `M_{p'p} = f_p(q_{p'})e^{-φ(q_{p'})}`: modulus `1` on the diagonal, off-diagonal row sums `≤ 1/2` for `T` large (`exists_tsum_indicator_le`): the equation `Mβ = b` is solvable in `ℓ^∞` (Neumann). Given data on `Λ ∪ Λ'`: `g ∈ A^∞_φ` with the data on `Λ`, add `∑β_pf_p`.
* `exists_add_le_density`: `#(Λ'∩ball z r) ≥ c r^d` for `r` large (disjoint balls of radius `R` inside contain points), `bergmanMass ≤ C r^d`: ratio `≥ c' `; `encard` is additive on disjoint sets; `limsup(a+c) = limsup a + c` in `ℝ≥0∞`.
* Theorem 1.2 (a): `p<∞`: `Λ` relatively separated and sampling for `∞`. `p = ∞`: choose `δ` by `exists_abs_sub_le` and a `δ`-net `Λ₀ ⊆ Λ` (`exists_separated_net`): `sup_Λ ≤ sup_{Λ₀}+ε‖f‖`, so `Λ₀` is sampling, separated; the density is monotone in `Λ`. Then `R` from `exists_isSamplingSeq_diff`, `Λ' ⊆ Λ` an `R`-net, relatively dense;
  `1 ≤ lowerDensity φ (Λ\Λ')` (Theorems 3.4, 2.1), so `1 + c ≤ lowerDensity φ Λ`. (b): `upperDensity φ Λ + c ≤ upperDensity φ (Λ∪Λ') ≤ 1`.
* Corollary 1.3: `1 < D⁻ ≤ D⁺ < 1` (`liminf inf ≤ limsup sup`, `atTop` on `ℝ` is nontrivial). Riesz basis: single `c` give `|a_λ|²K(λ,λ) ∈ [A,B]`, so `α_λ = a_λe^{φ(λ)}` is bounded above and below; `isInterpolatingSeq_of_gram` needs `Λ` relatively separated: from the upper bound `B`, testing with `K~_x`: `∑_λ|K~(x,λ)|² ≤ B'` (Bessel inequality, the synthesis operator has norm `≤ √B`)
  and `|K~(x,λ)| ≥ c/2` near `x`. Sampling: the synthesis operator is bounded below with dense range (completeness), so invertible, its adjoint `f ↦ (⟪f,a_λK_λ⟫)` is bounded below.

# M17 Fock/Sharp
As in the paper. `F` from Proposition 7.7 for `φ`; Theorem 7.6: `Λ`, `l_λ = h_λe^{-φ}`, `|h_λ|e^{-φ} ≤ 1`. `n = 0`: `Cn 0` is a point: check that the general proof covers it.
* Interpolation for `(1+ε)φ`: `h_λ(z)K_{εφ}(z,λ)/K_{εφ}(λ,λ)·e^{…}` are Lagrange functions with exponential decay: `isInterpolatingSeq_of_lagrange` (all `p`).
* Sampling for `(1-ε)φ`: `f ∈ A^∞_{(1-ε)φ}`, `g(z) = f(z)K_{εφ}(z,z₀) ∈ A¹_φ`; `|g(z₀)|e^{-φ(z₀)} ≤ ∑|g(λ)|e^{-φ(λ)}`: envelope inequality with `W = Ce^{-c‖·‖}`; `isSamplingSeq_of_envelope`.
* Densities. `≤`: Theorem 2.1 (`D⁻ ≤ D⁺ ≤ 1` for interpolating, `1 ≤ D⁻ ≤ D⁺` for sampling). `sup D⁻ ≥ 1`: `ε` small, weight `φ' = φ/(1+ε)`: `Λ` interpolating for `φ` and sampling for `tφ`, `t = (1-ε)/(1+ε)`; `1 ≤ lowerDensity (tφ) Λ`; Proposition 4.4: `bergmanMass (tφ) ≥ (1-δ)bergmanMass φ`, so `lowerDensity φ Λ ≥ 1-δ`.
  `inf D⁺ ≤ 1`: weight `φ/(1-ε)`: sampling for `φ`, interpolating for `tφ`, `t = (1+ε)/(1-ε)`; `upperDensity φ Λ ≤ 1+δ`.

# M18 Main
`proposition_2_6`: `ψ = φ - Re H` (`exists_gauge_growth`, `M` replaced by `max M 0`), `isSamplingSeq_translate_iff` and `isInterpolatingSeq_translate_iff` with `ζ = 0`, `density_gauge`.
`lemma_5_4`: `exists_limit_dependent` with `φ_j = φ`, `ε j = (⨆…).toReal`; the first terms may be `∞`: pass to `j ≥ j₀`.
