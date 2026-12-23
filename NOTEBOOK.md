# Notebook

Mistakes, gaps, wrong constants, clarifications and possible simplifications found in

> K. Gröchenig, A. Haimi, J. Ortega-Cerdà, J. L. Romero, *Strict density inequalities for sampling and interpolation in weighted spaces of holomorphic functions*, J. Funct. Anal. **277** (2019), 108282 (MR4019089)

while formalizing it. Pages and numbers are those of the printed article. **E** false statement, **P** wrong step in a proof of a true statement, **G** gap, **K** wrong constant, **T** misprint, **C** clarification, **S** simplification.

All corrections are in `fixed/strict_density_fixed.pdf`, with the numbering of the printed article.

All the results named below as formalized are proved in Lean without `sorry` and without hypotheses from the literature; the statements are in `StrictDensity/Main.lean` (namespace `SD.Paper`).

**Main results.** Theorems 1.2, 7.1, 7.5 and 7.6 stand. Theorem 1.1 stands for `0 < ε < 1` (N-08). Theorem 3.4(a) for `p = ∞`, and the converse part of Theorem 5.3 for `p < ∞`, need `Λ` relatively separated (N-05). Theorem 1.4 is false as printed (N-01); it holds under an extra compatibility between the deformation and the weight. Theorem 1.2 is true, but its proof uses Theorem 1.4 and Lemma 6.1, which is false too (N-02); it needs a different proof (N-03).

| Entry | Page | Kind | Subject |
|---|---|---|---|
| N-01 | 5, 21–23 | E | Theorem 1.4: stability under Lipschitz deformations |
| N-02 | 23–24 | E | Lemma 6.1: density of a dilated set |
| N-03 | 23 | P | Proof of Theorem 1.2 |
| N-04 | 31–32 | P | The frame in Proposition 7.7 |
| N-05 | 10, 16–18 | E, C | Relative separation when `p = ∞` |
| N-06 | 9 | E | (15) for exponents `r < 1` |
| N-07 | 7, 8, 12 | K | `log(1+‖z‖)` in (12), (13), (17) |
| N-08 | 3 | C | Theorem 1.1 needs `ε < 1`; Theorem 1.2 and Corollary 1.3 need `n ≥ 1` |
| N-09 | 16 | G | Proposition 5.1: points can merge in weak limits |
| N-10 | – | T | Misprints |
| N-11 | – | S, C | Differences between the Lean proofs and the paper |

## N-01 (E). Theorem 1.4 is false as printed
**The wrong step** (p. 21, and again p. 23). From `Λ_j - ζ_j → Γ` and `φ_{-ζ_j} → ψ` the proof concludes, by Lemma 3.5, that `Γ ∈ W(Λ)`, and then uses Theorem 5.3 (part (a)) and Proposition 5.2 (part (b)) for the pair `(Γ, ψ)`. Lemma 3.5 gives `Λ - ζ'_j → Γ` with *other* translations `ζ'_j`: if `Λ_j = τ_j(Λ)` and `τ_j(a_j)` is near `ζ_j`, then `ζ'_j` is near `a_j`.
The set is translated by `a_j` and the weight by `τ_j(a_j)`, and `τ_j(a_j) - a_j` need not be bounded. The pair `(Γ, ψ)` is then not a weak limit of `(Λ, φ)`. For `φ = π|z|²/2` this does not matter, for a general weight it does.

**Counterexample**, `n = 1`. Let `S_k = {4^k ≤ Re z < 4^{k+1}}`, `k ≥ 0`, and `φ(z) = |z|² + F(Re z)`, `F ∈ C^{1,1}(ℝ)` with `F'' = 12` on the strips with `k` odd and `F'' = 0` elsewhere. So `∂²φ/∂z∂z̄ = 1 + F''/4` is `4` on the odd strips and `1` elsewhere, and (1) holds with `m = 1`, `M = 4`.
On a ball `B_{D+1}(z)` where `F''` is constant, `φ` is `|z|²` or `4|z|²` up to the real part of an entire function, so by the continuity of the kernel (Proposition 4.1) `K_φ(z,z)e^{-2φ(z)} = 2c/π + o(1)` as `D → ∞`, with `c = 1` or `c = 4`.
Put `a_j = 1 + 1/j`; `a_jΛ → Λ` Lipschitz-wise.

(a) By Theorem 1.1 there is a sampling set `Λ` for `A²_φ` with `D⁺_φ(Λ) < 4`. Fix `j`, and a large `r`. For `k` even and large, the strip `4^{k+1} < Re z < a_j4^{k+1}` has width `4^{k+1}/j`, much larger than `r`; take `z` in the middle of it. The ball `B_r(z)` is in `S_{k+1}`, where the density is `4`, but `a_jΛ ∩ B_r(z) = a_j(Λ ∩ B_{r/a_j}(z/a_j))` and `B_{r/a_j}(z/a_j)` is in `S_k`, where it is `1`. Hence
`#(a_jΛ ∩ B_r(z)) / ∫_{B_r(z)}K_φe^{-2φ} ≤ (D⁺_φ(Λ)+o(1)) · 2(r/a_j)² / (8r²) · (1+o(1))`, so `D⁻_φ(a_jΛ) ≤ D⁺_φ(Λ)/(4a_j²) < 1`. By Theorem 2.1 **no** `a_jΛ` is a sampling set.

(b) By Theorem 1.1 there is an interpolating set `Λ` with `D⁻_φ(Λ) > 1/2`. The same with `k` odd, where a dense part of `Λ` moves to a strip with density `1`, gives `D⁺_φ(a_jΛ) ≥ 4D⁻_φ(Λ)/a_j² > 1` for `j ≥ 3`: no such `a_jΛ` is interpolating.

Both parts are proved in Lean, with a continuous `F''` and for `p = 2`: `theorem_1_4_printed_false`. By Theorem 3.4 the same sets are counterexamples for every `p`.

**Correction.** Assume in addition that the weight does not change along the deformation (`SD.IsCompatibleDeformation`): for all `R, ε > 0` and all large `j`, for every `a ∈ Λ` there is an entire `H` with `|φ(z + τ_j(a)) - φ(z + a) - Re H(z)| ≤ ε` for `|z| ≤ R`. With it the proof of the paper works. The condition holds if `sup_a |τ_j(a) - a| → 0`, if `∂∂̄φ` is constant, and for 2-homogeneous `φ` and dilations (`theorem_1_4_homogeneous`), which includes the weights of Lindholm.

## N-02 (E). Lemma 6.1 is false
In the last chain of the proof, `#(aΛ ∩ B_r(z)) = #(Λ ∩ B_{r/a}(z/a))`, but the ball in the denominator stays centred at `z`; the paper writes `#(Λ ∩ B_{r/a}(z))`. For `φ` and `Λ` as in N-01(b), and `1 < a² < 2`, `D⁺_φ(aΛ) ≥ 4D⁻_φ(Λ)/a² > 1 ≥ D⁺_φ(Λ)`. Also the strict inequalities fail when the densities are `0` or `∞` (`Λ = ∅`). For 2-homogeneous `φ` one has `D^±_φ(aΛ) = a^{-2n}D^±_φ(Λ)`, by (6), so the lemma holds for `0 < D < ∞`. This corrected form is in `fixed/`; it is not needed for the Lean proofs and is not formalized.

## N-03 (P). The proof of Theorem 1.2
It applies Theorem 1.4 and Lemma 6.1 to `(1+1/j)Λ` (for interpolation it has to be `(1-1/j)Λ`; with the factor `1+1/j` one gets only `D⁺ ≤ (1+1/j)^{2n}`), so it proves the theorem only for weights such as the 2-homogeneous ones. The theorem is true for all weights. The proof used here deforms the *weight* instead of the set.
1. If `Λ` is sampling (interpolating) for `φ`, it is so for `tφ`, `t` near `1`: a limit of translates of `t_jφ`, `t_j → 1`, is a limit of translates of `φ`, and the arguments of Section 6 apply without the difficulty of N-01.
2. Sampling. There is `R` such that `Λ∖Λ'` is sampling for every `R`-separated `Λ' ⊆ Λ`. Otherwise a weak limit gives `(Γ, ψ)` and `f ≠ 0` in `A^∞_ψ` that vanishes on `Γ` except at one point `g₀`. Then `(z-g₀)₁ f(z) K_{εψ}(z,ζ)` is in `A^∞_{(1+ε)ψ}` and vanishes on `Γ`, a uniqueness set for this space by step 1; so `f = 0`. Taking `Λ'` relatively dense, `D⁻(Λ) ≥ D⁻(Λ∖Λ') + c ≥ 1 + c`.
3. Interpolation. By step 1 there are, near every point of `ℂⁿ`, a point `q` and a function that vanishes on `Λ`, has modulus `1` at `q` and decays exponentially away from `q`. For a sparse relatively dense set `Λ'` of such points a Neumann series shows that `Λ ∪ Λ'` is interpolating, so `D⁺(Λ) + c ≤ 1`.

## N-04 (P). Proposition 7.7
`F_γ` is the projection of the indicator of the cube `δI+γ`, and the lower frame bound compares `f` with its mean over the cube by (15). But (15) controls `∇(|f|e^{-φ})`, not the gradient of `fe^{-φ}`, whose phase can turn quickly. The family is not a frame, for any `δ`, even for `φ = |z|²`, `n = 1`: the normalized kernels `f_w(z) = e^{2zw̄-|w|²-|z|²}` have modulus `e^{-|z-w|²}` and phase `2Im(zw̄)`; for `w > 0` an integration in `Im z` gives `|⟨f_w, F_γ⟩| ≤ C_δ w^{-1}e^{-c|γ-w|²}`, so `∑_γ|⟨f_w,F_γ⟩|² → 0` as `w → ∞`, while `‖f_w‖` is constant.
The proposition is true: the normalized reproducing kernels at the points of a fine net are a frame, and there only `|f|` enters.

## N-05 (E, C). `p = ∞` and sets that are not relatively separated
`Λ = ℂⁿ` is a sampling set for `A^∞_φ` according to the definition on p. 2, and not for `p < ∞`. So Theorem 3.4(a) needs `Λ` relatively separated when it passes from `p = ∞` to `q < ∞`, and the converse part of Theorem 5.3 needs it when `p < ∞`. For `p < ∞` a sampling set is relatively separated by the upper inequality. Theorem 1.2(a), the corrected Theorem 1.4(a) and Proposition 5.1 hold for `p = ∞` without it: `Λ` contains a separated sampling set.

## N-06 (E). Formula (15)
For every fixed `0 < r < 1` it is false: for `f(w) = w₁` the gradient of `|f|^r` is not bounded near the zeros of `f`. It holds for `r ≥ 1`, and only `r = 1` and `r = 2` are used. The Lean statement is the equicontinuity of `|f|e^{-φ}` (`exists_abs_sub_le`), which is what is needed, and avoids the points where `|f|` is not differentiable.

## N-07 (K). Growth of the solution
(12), (13) and (17) would force `u(0) = 0`; read `log(2+|z|)`. In (17) `|φ_ζ|` is meant. Lemma 2.4 is stated in Lean for `θ = i∂∂̄φ`, the only case used.

## N-08 (C). Theorems 1.1 and 1.2
For `ε ≥ 1` the weight `(1-ε)φ` does not satisfy (1); assume `0 < ε < 1`. For `n = 0` the space is one-dimensional and the point is sampling and interpolating, with density `1`; so Theorem 1.2 and Corollary 1.3 need `n ≥ 1` (`[NeZero n]` in Lean). The other results hold for `n = 0`.

## N-09 (G). Proposition 5.1 and the use of `rel(Λ)`
In weak limits of relatively separated sets different points may converge to the same point, so an error `ε` at each point of the limit becomes `rel(Λ)·ε`: on p. 16, `‖h|_{Λ+ζ_j}‖² ≤ 2ε` should be `≤ 2 rel(Λ) ε`. In Lemma 5.4 the sets are uniformly separated and this does not occur.

## N-10 (T). Misprints
* p. 2: "weighted Beurling upper densities" should be "weighted Beurling densities". p. 3: `K(w,z) = e^{π w̄z}` should be `K(z,w) = e^{π z w̄}`.
* p. 5: "converge to `Λ` in Lipschitz-wise"; Lemma 7.1 is Theorem 7.1.
* p. 7: `ℝ^{2d}` should be `ℝ^{2n}`; p. 32: `ℝ^d` too.
* p. 8: in the proof of Lemma 2.4, `v_{1,0}` is the conjugate of `v_{0,1}`, without the minus sign (with it `dv = 0` for constant coefficients); `v(z) ≤` should be `|v(z)| ≤`.
* p. 9: for `φ̃ = φ + Re G` the kernel is `K_φ̃(z,w) = e^{G(z)+conj G(w)}K_φ(z,w)`; the paper has the exponent `G(z) - conj G(w)`. The diagonal, which is what is used, is right.
* p. 10: "interpolating set `A^p_φ`": "for" is missing. p. 13: the supremum over `z ∈ ℂ` should be over a ball of `ℂⁿ`; the global one is infinite in general.
* p. 14–15: `B_r` should be `B_R`, `u` should be `u_j`; the inequality in (22) is reversed, and `ε` should be `ε^{1/2}` in the bound of `‖h*_j‖`.
* p. 16–17: in the proof of Proposition 5.1 `f|Λ` should be `f|Γ`; the constant of Hörmander's theorem is of the form `C/m`, not `1/(2m)^n`; `ε` should be `ε^{1/2}` in (27). p. 18: `f(γ_j) = a_j` should be `f(γ) = a_γ`.
* p. 19–22: `φ_{λ_j}` should be `φ_{-λ_j}` (p. 19, 22), `λ_{j_k} ∈ Λ_{j_k}` (p. 19), `Λ^j` is `Λ_j` (p. 20); a bracket `[` stands for `|` (p. 19, 21). p. 20–21: `f_{j,w}` and `f_w` should be `K(w,z)…`, not `K(z,w)…`, to agree with (33) and (34); `f_{w,j}` is `f_{j,w}`. p. 21: `ζ_j ∈ ℂ` should be `ℂⁿ`.
* p. 22: in (36) `∑_{z∈Λ_j}|f_j(z)|^{-φ(z)}` should be `sup_{z∈Λ_j}|f_j(z)|e^{-φ(z)}`; Proposition 5.3 is Theorem 5.3.
* p. 24, 26: Theorem 7.1 uses envelopes in `W(C₀,L¹)`, Definition 7.3 in `W(L^∞,L¹)`. p. 27: `ℓ^p(Λ)` should be `ℓ^p(Γ)`; in (49) the two expansions are interchanged. p. 28: `S*C̃` should be `C̃S*`.
* p. 33: `sup|f| ≤ sup_Λ|f|` lacks a constant; the formula for `C_Λ` lacks the sum over `λ`. Step 2 uses Proposition 4.2, which assumes (13); this is no restriction by Proposition 2.6.

## N-11 (S, C). Differences between the Lean proofs and the paper
In Lean a weight satisfies both bounds of (1) everywhere. Lemma 2.4, Lemma 3.1 and Corollaries 3.2 and 3.3 are printed for weights with only the upper bound (in 3.1 and 3.2 only near the points); they are used only for weights with (1), and the constant in Lemma 2.4 does not depend on `m`.
The translated weights `φ_ζ` are not fixed: Proposition 4.1 and Lemma 5.4 give some entire `H_j`, and `W(Λ, φ)` allows every choice. The conclusions about sets do not depend on it.
Results that the paper quotes are proved: Sjöstrand's form of Wiener's lemma, the localization of the dual frame, the density theorem of [12], the bounds (10), (11) of the kernel, and the growth estimate of [5]. The last one is obtained by adding local solutions at dyadic scales, without an integral formula. The density theorem is proved by comparing a trace with a number of points through the localization of the dual system, without spectral estimates of concentration operators. The kernels of a convergent sequence of weights are compared with an approximate reproducing formula instead of an extremal problem.
