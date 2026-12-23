# M05 Abstract/WeakSets
* `exists_subseq_weakConv`: `d_j(x) = min (infDist x (Λ j)) 1` (value `1` if `Λ j = ∅`; `infDist` of the empty set is `0` in Mathlib, so treat it apart, e.g. with `infEdist`). The `d_j` are 1-Lipschitz with
  values in `[0,1]`; Arzelà-Ascoli (`TauCeti.Topology.ContinuousMap.Ascoli`, `EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn`): `d_{k j} → d` locally uniformly. `Γ = {d = 0}`, closed.
  `Γ ∩ ball 0 R ⊆ thickening ε`: `d_{kj} < min ε 1` on `ball 0 R ∩ Γ` for large `j`. Converse by contradiction: `x_j ∈ Λ_{kj} ∩ ball 0 R`, `infDist x_j Γ ≥ ε` (or `Γ = ∅`) along a subsequence, `x_j → x`, `d(x) = lim d_{kj}(x_j) = 0`, so `x ∈ Γ`.
* `exists_tendsto`: take `x_j ∈ Λ_j` (when nonempty) with `‖a-x_j‖ < infDist a (Λ j) + 1/(j+1)`; `infDist a (Λ j) → 0`. `mem_closure`: `x_j ∈ thickening ε Γ` frequently, for all `ε`.
* `encard_le`: `N+1` points of `Γ ∩ ball x 1` are limits of points of `Λ_j` (`exists_tendsto`), which for large `j` are `N+1` different points of `Λ_j ∩ ball x 1`. `le_dist`: limits; `x_j ≠ y_j` for large `j`.
* `exists_separated_net`: Zorn (`zorn_subset`) on the subsets whose points are at distance `≥ δ`.
* Deformations. `exists_le_dist`: `R'` for `R = 1` in `proper`; if `‖τa-τb‖ ≤ 1` then `‖a-b‖ ≤ R'` and `local_isometry` with `ε = δ/2` gives `‖τa-τb‖ ≥ δ/2`. `exists_encard_le`: the points `a` with `τa ∈ ball x 1` lie in a ball of radius `R'(2)` around one of them.
* `exists_dist_lt`: let the balls of radius `ρ` around `Λ` cover `E`. Claim: for large `j` the balls of radius `R = 4ρ` around `τ_jΛ` do. Let `s = inf_a ‖x - τa‖` (`Λ ≠ ∅`). If `s ≥ 4ρ`, take `a` with `‖x-τa‖ ≤ s+ρ/4`, `u = (x-τa)/‖x-τa‖`, and
  `b ∈ Λ` with `‖(a+2ρu) - b‖ < ρ`; `‖a-b‖ ≤ 3ρ`, so for `j` large `‖(τb-τa)-(b-a)‖ ≤ ρ/4`. Then `‖x-τb‖ ≤ ‖x-τa-2ρu‖ + ρ + ρ/4 = ‖x-τa‖ - 2ρ + 5ρ/4 ≤ s + ρ/4 - 3ρ/4 < s`. Contradiction.
* `weakConv_iff`: given `R, ε`: if `‖τb-τa_j‖ ≤ R` then `‖b-a_j‖ ≤ R'` (`proper`), and then the two differences differ by `≤ ε/2` (`local_isometry`), for `j` large, uniformly. So the two sequences of sets are `ε/2`-close on balls; both directions.
* Lemma 3.5: (i) `k = id`, translations by `-a_j`. (ii) `a_j` with `‖x_j - τ_j a_j‖ < R`; along a subsequence `x_j - τ_ja_j → v`; then `τ_jΛ - τ_ja_j → Γ + v` weakly, so `Λ - a_j → Γ+v`, `Λ - a_j - v → Γ`.
  Need: weak convergence is preserved by convergent translations (helper lemma, public: `WeakConv.add_tendsto`; it is used again in M14, M15).

# M06 Abstract/Fekete
* `exists_fekete`: imitates `BeurlingLandau/Fekete.lean` of MR2956935 (same author, Apache 2.0). `n = dim P`, basis `b_1…b_n`, `det (b_i(z_j))` on `E^n` is continuous, tends to `0` when some `z_j → ∞`
  (the `b_i` are bounded and vanish at infinity) and is not identically `0` (`exists_det_basis_ne_zero`); so its modulus has a maximum `> 0` (`exists_forall_norm_det_le`).
  Lagrange functions `L_j(x) = (A⁻¹ b(x))_j`, `A = (b_i(z_j))`; `|L_j| ≤ 1` by Cramer's rule and maximality (`norm_inv_mulVec_le_one`); `f = ∑_j f(z_j) L_j` (`eq_sum_of_interpolation`).
* Theorem 7.6, as in the paper. Step 1: `Γ` is countable; `S_n` exhausts it and `P_n = span {F_γ : γ ∈ S_n}`. Functions of `P_n` are continuous, belong to `V^∞` and vanish at infinity (`span_properties`):
  `|F_γ(x)| v₁ ≤ ∫_{ball x 1} sup1 Θ(u-γ) du → 0`. (`dim V = ∞` is not needed.) `exists_fekete` gives `Λ^n`, `l^n`. Uniform localization with `ε = 1/2` gives `δ`, independent of `n`, with
  `Λ^n` `δ`-separated. Subsequence with `Λ^n → Λ` weakly.
* Step 2 (`exists_lagrange_limit`): for `a ∈ Λ` (countable) points `y^j_a ∈ Λ^j` with `y^j_a → a`; the functions `l^j_{y^j_a}` (or `0`) are bounded by `1`. A common subsequence converging locally uniformly
  comes from compactness of a countable product in `C(E,ℂ)` (`exists_subseq_tendstoLocallyUniformly_family`), not from a diagonal argument. The limits satisfy `g_a(b) = δ_ab`.
* Step 4: `f ∈ P_n`, `j` large: `|f(x)| ≤ ∑_{Λ^j}|f|` (`enorm_le_sum_of_lagrange`). Pass to the limit (`le_tsum_enorm_of_weakConv`): the sums have uniformly small tails (`exists_tail_le`,
  `exists_tsum_indicator_le`), and each point of `Λ^j` in `ball 0 R` is close to one of the finitely many points of `Λ` in `closedBall 0 (R+1)`.
* Density (`eLpNorm_top_le_of_partialSums`): for `f = ∑c_γF_γ`, `c ∈ ℓ¹`, the partial sums over `S_n` are in `P_n` and converge to `f` uniformly and in `ℓ¹(Λ)`.

# M07 Abstract/Density
Put `x_i = y i`, `1_B` indicator of `ball a r`. `∫K(y_j,z)K(z,y_i)dz = K(y_j,y_i)`, so the difference is `∑_i∑_j B_ij ∫(1_B(y_i) - 1_B(z)) K(y_j,z)K(z,y_i)dz` (Fubini: absolutely convergent once localized as below).
`∑_j|B_ij||K(y_j,z)| ≤ C` (bounded by `exists_tsum_mul_le` and boundedness). So the modulus is `≤ C ∑_i∫|1_B(y_i)-1_B(z)| Θ(z-y_i) dz` (`enorm_trace_sub_le`; `Θ`, `W` replaced by `sup1 Θ`, `sup1 W`). Fix `ρ ≥ 1`.
Pairs with `‖z-y_i‖ > ρ`: `≤ #{i: y_i∈B} ∫_{‖u‖>ρ}Θ + ∫_B ∑_i (Θ1_{‖·‖>ρ})(z-y_i)dz ≤ C r^d ω(ρ)`, `ω(ρ) = ∫_{‖u‖>ρ-1} sup1Θ → 0` (`#{i : y_i ∈ ball a r} ≤ C N r^d` for `r ≥ 1`).
Pairs with `‖z-y_i‖ ≤ ρ`: `y_i` is in the shell `r-ρ ≤ ‖y_i-a‖ ≤ r+ρ`; the number of these `i` is `≤ N v₁⁻¹ vol(shell thickened by 1) ≤ C((r+ρ+1)^d - (r-ρ-1)_+^d)`, times `‖Θ‖₁`. Divided by `r^d` this tends to `0` as `r → ∞`.
The proof takes `ρ = √r`: `((r+√r+1)^d-(r-√r-1)_+^d)/r^d → 0` and `ω(√r) → 0`. The statement is for `r ≥ 1`. `ω` is taken with the reflected envelope `Θ(-·)`. `d = 0`: `E` is a point, both error terms: balls contain everything, difference `0`.
