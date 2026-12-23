# M19 Fock/Counterexample (NOTEBOOK N-01)
`n = 1`, `x = Re (z 0)`.
1. **The weight.** `O = ⋃_{k odd} (4^k, 4^{k+1})` (open), `h(x) = min 1 (infDist x Oᶜ)`: continuous, `0 ≤ h ≤ 1`, `h = 0` off `O`, `h = 1` on `[4^k+1, 4^{k+1}-1]`, `k` odd. `F(x) = ∫_0^x ∫_0^t 12 h(s) ds dt`, of class `C²`, `F'' = 12h`.
   `φ(z) = ‖z‖² + F(x)`. `levi φ z v = (1 + F''(x)/4)‖v‖² ∈ [‖v‖², 4‖v‖²]`; `isWeight_of_levi_mem`.
2. **Local form.** If `h = 0` on `[Re w - D, Re w + D]`, then `φ(w+z) = ‖z‖² + Re H(z)` for `‖z‖ ≤ D` with `H` entire (affine; `F` is affine there: `F(x) = F(x₀)+F'(x₀)(x-x₀)`). If `h = 1` there, `φ(w+z) = 4‖z‖² + Re H(z)`:
   `F(x₀+s) = F(x₀)+F'(x₀)s+6s²`, and `6 (Re z)² = 3‖z‖² + 3 Re(z²)`.
3. **Constants.** `κ = (fockKernel ‖·‖² 0 0).re > 0` (`exists_kernel_bounds`). For the weight `4‖·‖²` the value at `0` is `4κ`: `f ↦ f(2·)` maps `A²_{‖·‖²}` to `A²_{4‖·‖²}`; so `4 K(2z,2w)` satisfies `IsReproducingKernel` for `4‖·‖²` (change of variables in `ℂ`, real dimension 2; `IsReproducingKernel.eq`).
4. **Limit of the diagonal.** For `η > 0` there is `D` such that for all `w`: `h = 0` on `[Re w - D, Re w + D]` implies `|K~_φ(w,w) - κ| ≤ η`; `h = 1` there implies `|K~_φ(w,w) - 4κ| ≤ η`, `K~_φ(w,w) = (fockKernel φ w w).re e^{-2φ(w)}`.
   By contradiction: `w_j`, `D_j = j`, `H_j` from 2; the weights `φ(·+w_j) - Re H_j` tend locally uniformly to `‖·‖²` (they are equal on `ball 0 j`); `tendsto_fockKernel` at `(0,0)`; `fockKernel_translate` (`ζ = -w_j`): `K~` at `0` of this weight is `K~_φ(w_j,w_j)`.
5. **(a)** `iInf_upperDensity_eq_one`: a sampling set `Λ` with `upperDensity φ Λ < 2`. Fix `j`, `a = 1+1/(j+1)`. If `aΛ` were sampling, `1 ≤ lowerDensity φ (aΛ)` (`one_le_lowerDensity`). Let `η = κ/8`, `D` from 4. By the definitions there is `r ≥ 1`, as large as we want, with
   `#(Λ ∩ ball u s) ≤ 2 bergmanMass φ u s` for all `u` and all `s ≥ r/2`, and `#(aΛ ∩ ball z r) ≥ (7/8) bergmanMass φ z r` for all `z`. Take `k` even so large that the strip `4^{k+1}+1 < Re z < a4^{k+1}-…` contains `z` with `h = 1` on `[Re z-r-D, Re z+r+D]`, and `h = 0` on `[Re z/a-r-D, Re z/a+r+D]`:
   `Re z = (1+(a-1)/2)4^{k+1}`, `(a-1)4^{k+1}/8 ≥ r+D+2` (and `Re z + r + D + 1 ≤ 4^{k+2}`, `Re z/a - r - D ≥ 4^k`). `aΛ ∩ ball z r = a(Λ ∩ ball (z/a) (r/a))`, so
   `#(aΛ ∩ ball z r) ≤ 2(κ+η)|ball (r/a)| ≤ 2·(9/8)κ|ball r|`, and `≥ (7/8)(4κ-η)|ball r| ≥ (7/8)(31/8)κ|ball r|`. Since `9/4 < 217/64`, contradiction. (`a ≤ 2`, so `r/a ≥ r/2`.)
6. **(b)** `iSup_lowerDensity_eq_one`: an interpolating set with `lowerDensity φ Λ > 7/8`. Now `k` odd: near `z/a` the density is `4κ`, near `z` it is `κ` (strip `k+1` is even). `#(aΛ ∩ ball z r) = #(Λ ∩ ball (z/a) (r/a)) ≥ (7/8)(4κ-η)|ball r|/a²`. If `aΛ` is interpolating, `upperDensity φ (aΛ) ≤ 1` and this is `≤ (9/8)(κ+η)|ball r| = (81/64)κ|ball r|` for large `r`.
   For `j ≥ 1`, `a ≤ 3/2`, `a^{-2} ≥ 4/9`, `(7/8)(31/8)(4/9) > 81/64`: contradiction.
7. `isLipschitzDeformation_dilation` with `t j = 1+1/(j+1) → 1`.
