# M05 Abstract/WeakSets
* `exists_subseq_weakConv`: `d_j(x) = min (infDist x (Λ j)) 1` (value `1` if `Λ j = ∅`; `infDist` of the empty set is `0` in Mathlib, so treat it apart, e.g. with `infEdist`). The `d_j` are 1-Lipschitz with
  values in `[0,1]`; Arzelà-Ascoli (`TauCeti.Topology.ContinuousMap.Ascoli`, `EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn`): `d_{k j} → d` locally uniformly. `Γ = {d = 0}`, closed.
  `Γ ∩ ball 0 R ⊆ thickening ε`: `d_{kj} < min ε 1` on `ball 0 R ∩ Γ` for large `j`. Converse by contradiction: `x_j ∈ Λ_{kj} ∩ ball 0 R`, `infDist x_j Γ ≥ ε` (or `Γ = ∅`) along a subsequence, `x_j → x`, `d(x) = lim d_{kj}(x_j) = 0`, so `x ∈ Γ`.
* `exists_tendsto`: with `R > ‖a‖`, `ε = 1/m` choose `j_m` increasing; for `j_m ≤ j < j_{m+1}` a point of `Λ_j` within `1/m`. `mem_closure`: `x_j ∈ thickening ε Γ` frequently, for all `ε`.
* `encard_le`: `N+1` points of `Γ ∩ ball x 1`: take `ε` less than half their distances and than their distance to the sphere: `N+1` different points of `Λ_j ∩ ball x 1`. `le_dist`: limits; `x_j ≠ y_j` for large `j`.
* `exists_separated_net`: Zorn (`Metric.IsSeparated`, or `exists_maximal`), see `AnalysisToolkit.Sequences.Separated`.
* Deformations. `exists_le_dist`: `R'` for `R = 1` in `proper`; if `‖τa-τb‖ ≤ 1` then `‖a-b‖ ≤ R'` and `local_isometry` with `ε = δ/2` gives `‖τa-τb‖ ≥ δ/2`. `exists_encard_le`: the points `a` with `τa ∈ ball x 1` lie in a ball of radius `R'(2)` around one of them.
* `exists_dist_lt`: let the balls of radius `ρ` around `Λ` cover `E`. Claim: for large `j` the balls of radius `R = 4ρ` around `τ_jΛ` do. Let `s = inf_a ‖x - τa‖` (`Λ ≠ ∅`). If `s ≥ 4ρ`, take `a` with `‖x-τa‖ ≤ s+ρ/4`, `u = (x-τa)/‖x-τa‖`, and
  `b ∈ Λ` with `‖(a+2ρu) - b‖ < ρ`; `‖a-b‖ ≤ 3ρ`, so for `j` large `‖(τb-τa)-(b-a)‖ ≤ ρ/4`. Then `‖x-τb‖ ≤ ‖x-τa-2ρu‖ + ρ + ρ/4 = ‖x-τa‖ - 2ρ + 5ρ/4 ≤ s + ρ/4 - 3ρ/4 < s`. Contradiction.
* `weakConv_iff`: given `R, ε`: if `‖τb-τa_j‖ ≤ R` then `‖b-a_j‖ ≤ R'` (`proper`), and then the two differences differ by `≤ ε/2` (`local_isometry`), for `j` large, uniformly. So the two sequences of sets are `ε/2`-close on balls; both directions.
* Lemma 3.5: (i) `k = id`, translations by `-a_j`. (ii) `a_j` with `‖x_j - τ_j a_j‖ < R`; along a subsequence `x_j - τ_ja_j → v`; then `τ_jΛ - τ_ja_j → Γ + v` weakly, so `Λ - a_j → Γ+v`, `Λ - a_j - v → Γ`.
  Need: weak convergence is preserved by convergent translations (helper lemma, public: `WeakConv.add_tendsto`; it is used again in M14, M15).

# M06 Abstract/Fekete
* `exists_fekete`: imitate `BeurlingLandau/Fekete.lean` of MR2956935 (`exists_isFekete`, `IsFekete.exists_lagrange`; same author, Apache 2.0). `N = dim P`, basis `p_1…p_N`, `Δ(x) = |det (p_i(x_j))|` on `E^N` is continuous and tends to `0` when some `x_j → ∞`
  uniformly in the others (the `p_i` are bounded), and it is not identically `0`; so it has a maximum `> 0`. Lagrange functions as quotients of determinants (Cramer), `|l| ≤ 1` by maximality.
* Theorem 7.6, as in the paper. Step 1: `V¹` is separable for the norm of `ℓ¹(Γ)`; it is enough to use `P_N = span {F_γ : γ among the first N nodes}` (`Γ` countable), `⋃ P_N` is dense in `V¹`: for `f = ∑c_γF_γ`, `c ∈ ℓ¹`, partial sums converge
  in `L^∞` and `∑_{λ∈Λ}|f-f_N|(λ) ≤ C‖c-c_N‖₁` for separated `Λ`. Functions of `P_N` vanish at infinity: `|F_γ(x)| ≤ Θ(x-γ)` with `F_γ` continuous: `∫ sup1 Θ < ∞` gives, with `|F_γ(x)|·v₁ ≤ ∫_{ball x 1} sup1 Θ(u-γ)du → 0`.
  (`dim V = ∞` is not needed: if `Γ` is finite the sequence is eventually constant.) `exists_fekete` gives `Λ^N`, `l^N`. (Bounds for separated sets that depend only on `δ`: `exists_encard_le_of_le_dist`.) Separation: `1 = ||l_λ(λ)| - |l_λ(μ)||`, `l_λ ∈ V^∞`, `‖l_λ‖_∞ ≤ 1`, uniformity with `ε = 1/2`: `δ`, independent of `N`.
  Subsequence with `Λ^N → Λ` weakly, `δ`-separated.
* Step 2: for each `λ ∈ Λ` (countable), `λ^N → λ`, diagonal subsequence with (put `0` for the small `N` with `λ^N ∉ Λ^N`) `l^N_{λ^N} → l_λ` locally uniformly (`exists_subseq_tendstoLocallyUniformly`), `|l_λ| ≤ 1`, `l_λ(λ)=1`, `l_λ(μ) = lim l^N_{λ^N}(μ^N) = 0`.
* Step 4: `f ∈ P_n`, `N ≥ n`: `|f(x)| ≤ ∑_{Λ^N}|f|`. Pass to the limit: for `R` fixed, in `ball 0 R` the finitely many points of `Λ^N` converge to those of `Λ` (use `R` with no point of `Λ` on the sphere, or bound `limsup` by the closed ball); outside,
  `∑_{λ∈Λ^N,‖λ‖>R}|f(λ)| ≤ C ∫_{‖u‖>R-1} sup1(|f|)` small uniformly in `N` (`exists_tsum_indicator_le`; `|f|` has finite amalgam norm).

# M07 Abstract/Density
Put `x_i = y i`, `1_B` indicator of `ball a r`. `∫K(y_j,z)K(z,y_i)dz = K(y_j,y_i)`, so the difference is `∑_i∑_j B_ij ∫(1_B(y_i) - 1_B(z)) K(y_j,z)K(z,y_i)dz` (Fubini: absolutely convergent once localized as below).
`∑_j|B_ij||K(y_j,z)| ≤ C` (bounded by `exists_tsum_mul_le` and boundedness). So the modulus is `≤ C ∑_i∫|1_B(y_i)-1_B(z)| Θ(z-y_i) dz`. Fix `ρ ≥ 1`.
Pairs with `‖z-y_i‖ > ρ`: `≤ #{i: y_i∈B} ∫_{‖u‖>ρ}Θ + ∫_B ∑_i (Θ1_{‖·‖>ρ})(z-y_i)dz ≤ C r^d ω(ρ)`, `ω(ρ) = ∫_{‖u‖>ρ-1} sup1Θ → 0` (`#{i : y_i ∈ ball a r} ≤ C N r^d` for `r ≥ 1`).
Pairs with `‖z-y_i‖ ≤ ρ`: `y_i` is in the shell `r-ρ ≤ ‖y_i-a‖ ≤ r+ρ`; the number of these `i` is `≤ N v₁⁻¹ vol(shell thickened by 1) ≤ C((r+ρ+1)^d - (r-ρ-1)_+^d)`, times `‖Θ‖₁`. Divided by `r^d` this tends to `0` as `r → ∞`.
Take `ε(r) = inf` over `ρ`, or `ρ = √r`: `((r+√r+1)^d-(r-√r-1)_+^d)/r^d → 0` and `ω(√r) → 0`. (For small `r`, where `r < ρ+1`, the bound `C r^d·const` is enough.) `d = 0`: `E` is a point, both error terms: balls contain everything, difference `0`.
