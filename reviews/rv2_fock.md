# Review rv2: the Fock space part (Defs, `Fock/*`, `Main.lean`, M08–M18)

Read: `FockHypersurfaces/Defs.lean`, `StrictDensity/Defs.lean`, `StrictDensity/Fock/*.lean`, `StrictDensity/Main.lean`, `blueprint/README`, `M08-M11`, `M12-M18`, the statements of `Abstract/*` and the proof of M03, the printed paper (text of the PDF).
Section A was derived from the paper before `Main.lean`, M12–M18, `NOTEBOOK.md` or `STATE.md` were opened. No Lean was run. Two numerical sanity checks (Python) are mentioned where used.
`SDChallenge.lean` was compared by script with `Main.lean`: the 27 statements agree.

## A. The three questions about the paper

### A1. Theorem 1.4 is false as printed (both parts)
**The wrong step** (p. 21–23). `ψ = lim φ_{-ζ_j}` and `Γ = lim (Λ_j - ζ_j)`. Lemma 3.5 gives `Γ = lim (Λ - x_j)` for *some* `x_j`, near `τ_j^{-1}(ζ_j)`. Proposition 5.1/Theorem 5.3 need `(Γ, ψ) ∈ W(Λ, φ)`, that is, the *same* translations for the set and for the weight. `x_j - ζ_j` is `a_j - τ_j(a_j)` up to a bounded error; it is unbounded in general.
Even a bounded displacement with limit `v ≠ 0` gives the pair `(Γ, ψ(·+v))`, not `(Γ, ψ)`.

**Counterexample, any `n ≥ 1`.** `c_k = 4^k e₁`, `r_k = 2^k`, `k ≥ k₀`; `h` smooth, `h(s) = s` for `s ≤ 1`, constant for `s ≥ 2`; `φ(z) = |z|² + η ∑_k r_k² h(|z-c_k|²/r_k²)`, `η > 0` small. The gradients of the terms have disjoint supports and the Hessians are bounded by `Cη`, so (1) holds (constants 1/2, 2).
On `D_k = B(c_k, r_k)` the weight is `(1+η)|z|²` up to a pluriharmonic function, and off `∪B(c_k, √2 r_k)` it is `|z|²` up to constants. By Proposition 4.1 the density `K(w,w)e^{-2φ(w)}` tends to `κ(1+η)ⁿ` deep inside the `D_k` and to `κ` far away from them.
(a) Theorem 1.1 for `φ/(1-ε)`: `Λ` sampling for `A²_φ` and interpolating for `A²_{tφ}`, `t = (1+ε)/(1-ε)`; by Theorem 2.1 and Proposition 4.2, `D⁺_φ(Λ) ≤ 1+δ(ε)`, and we choose `1+δ < (1+η)ⁿ`. `Λ_j = (1+1/j)Λ` satisfies (a)–(d) of Section 3.5.
For fixed `j` and `k → ∞`, `(1+1/j)^{-1}D_k` is at distance `~4^k/j ≫ 2^k` from all the `D_l`. So in balls of radius `r` deep in `D_k`, `Λ_j` has at most `(1+δ+o(1))κ|B_r|` points and the mass is `(1+η)ⁿκ|B_r|`: `D⁻_φ(Λ_j) ≤ (1+δ)/(1+η)ⁿ < 1`. By Theorem 2.1 **no** `Λ_j` is sampling.
(b) `Λ` interpolating for `A²_φ` with `D⁻_φ(Λ) ≥ 1-δ`; near `(1+1/j)c_k`, where the density is `κ`, `Λ_j` has relative density `≥ (1-δ)(1+η)ⁿ(1+1/j)^{-2n} > 1` for large `j`: not interpolating.
Theorems 1.1, 2.1 and Proposition 4.2 do not use Theorem 1.4, so there is no circularity. The deformations used are the dilations of p. 23, so the printed proof of Theorem 1.2 breaks too.
The different counterexample in NOTEBOOK N-01 (strips, `n = 1`) was checked afterwards, (a) and (b): correct.

### A2. Lemma 6.1 is false
`#(aΛ ∩ B_r(z)) = #(Λ ∩ B_{r/a}(z/a))`; the paper keeps the centre `z` in the third line, so set and weight are compared at different places. Trivial failure: densities `0` or `∞` (`Λ = ∅`: `0 < 0`).
Real failure for `D⁻`, `0 < D⁻ < ∞`: `n = 1`, critical density `4` on `D_k`, `1` away from them; `Λ` of density `1`, but `100` on `a^{-1}D_k`, `1 < a < 2`. `D⁻_φ(Λ) = 1/4` (seen in `D_k`), while `aΛ` has density `100/a²` on `D_k` and `≥ 1/a²` elsewhere, so `D⁻_φ(aΛ) ≥ 1/a² > 1/4`.
(The transition rings do not matter: take critical density `≤ 4` there and density `100` on slightly larger discs.) For `D⁺`: `Λ` of A1(b). True for `2`-homogeneous `φ` and `0 < D < ∞`.

### A3. Proposition 7.7: the statement is true, the frame in its proof is not a frame
(62) uses (15) for `f - f̃`, but (15) controls `∇|f|`, not `∇f`; the phase of `f = ge^{-φ}` is uncontrolled. `φ = |z|²`: `f_w(z) = e^{2⟨z,w⟩-|w|²-|z|²}` has modulus `e^{-|z-w|²}` and phase `2Im⟨z,w⟩`, frequency `2|w|`; by integration by parts `|⟨f_w, F_γ⟩| ≤ C_δ|w|^{-1}e^{-c|γ-w|²}` for `w` along a real axis.
So `∑_γ|⟨f_w,F_γ⟩|² → 0`, `‖f_w‖` constant: no lower frame bound, for any `δ`. (Numerically, `n=1`, `δ=1/4`: the sum falls from 24.9 at `w=0` to 0.08 at `w=40`.)
Repair: `F_γ = K~(·,γ)` on a fine net; `|⟨f,F_γ⟩| = |f(γ)|` contains only `|f|`. This is M11, and it is correct. The other consequences drawn in the paper (Theorem 3.4) stand.

### A4. The corrected Theorem 1.4 and the new proof of Theorem 1.2
* `IsCompatibleDeformation` is the right hypothesis: it makes `φ(·+τ_j a_j)` and `φ(·+a_j)` have the same limits up to gauge, exactly what is missing. It holds for `∂∂̄φ` constant and any deformation, for displacements tending to `0` uniformly, and for `2`-homogeneous weights with dilations (checked: `φ(z+ta)-φ(z+a) = t²q(z/t)-q(z)+Re(t²H(z/t)-H(z))`). Both parts of M15 are correct. One hypothesis of (a) is superfluous (finding 2).
* M16 is **correct**; every step was redone. Weight perturbation: dividing `t_jφ(·-ζ_j)+Re H_j` by `t_j → 1` keeps the limit, with the *same* translations for set and weight, so the gap of A1 does not occur. Removal of points: `Γ ⊆ closure Γ' ∪ closure Γ''`, `Γ''` at most one point, `F = q f K_{εψ}(·,ζ)` is in `A^∞_{(1+ε)ψ}`, vanishes on `Γ`, so `qf = 0`.
  Addition of points: cases (i), (ii), the disjointness (`f_p(q_p) ≠ 0`, `f_p|Λ = 0`), the uniformity of `ρ, t₀, U` in `p` and the Neumann series are right. The density step needs no comparison of dilated sets. No use of Theorem 1.4 or Lemma 6.1. Theorem 1.2 is true for all weights with (1), `n ≥ 1`, `1 ≤ p ≤ ∞`.

## B. Verdict per module

| Module | Statements | Proof |
|---|---|---|
| `FH/Defs`, `SD/Defs` | correct, faithful (9) | – |
| M08 Local | correct | correct; order of dependencies (5) |
| M09 Kernel | correct | correct, terse |
| M10 KernelDecay | correct | correct |
| M11 Frame | correct | **Theorem 2.1(a) cannot be completed from the interface of M03 (1)**; import (6); rest correct |
| M12 SizeControl | correct | correct; radius in Borel–Carathéodory (7) |
| M13 Compactness | correct | correct |
| M14 WeakLimits | correct; superfluous hypotheses (2) | correct |
| M15 Deformation | correct; superfluous hypothesis in (a) (2) | correct; one omitted step (8) |
| M16 Strict | correct | correct |
| M17 Sharp | correct | correct |
| M18 Main | no false statement; (2), (3), (4) | correct |

## C. Findings

**1. MAJOR (stops Theorem 2.1(a) as written).** `SD.exists_localized_pseudoinverse` (M03) ↔ `one_le_lowerDensity` (M11).
M11 needs `0 ≤ (BG)_{λλ} ≤ 1` and says "get it from `(BG)² = BG`, self-adjoint". `(BG)² = BG` follows from the statement of M03 (`GBG = G`), but self-adjointness does not: the statement gives only `B* = B` and `T*BT = 1`, which does not determine `B`.
Example: `H = ℂ`, `k₁ = k₂ = 1/√2`, `G = ½[[1,1],[1,1]]`, `B = G + 3·diag(1,-1)`: Hermitian, `T*BT = 1`, `GBG = G`, and `diag(BG) = (2,-1)`. So the diagonal bound is false for a `B` that satisfies the statement. The `B` *constructed* in M03 is `G⁺` and does commute with `G` (step 3: `BG = P = GB`); the statement does not export it.
*Fix.* Add to the conclusion of `exists_localized_pseudoinverse`
`(∀ i j, ∑' l, B i l * inner ℂ (k l) (k j) = ∑' l, inner ℂ (k i) (k l) * B l j)`.
Then `(BG)* = GB = BG`, an orthogonal projection, diagonal in `[0,1]`. No change in the proof of M03. Part (b) is not affected (`B = G⁻¹`).

**2. MAJOR (superfluous hypothesis, false justification).** `theorem_1_4_a`, `theorem_1_4_homogeneous`, `proposition_5_1_5_2`, `theorem_5_3`, and their sources `eventually_isSamplingSeq_deformation`, `IsWeakLimit.isSamplingSeq`, `isSamplingSeq_iff_forall_isWeakLimit`; NOTEBOOK N-05.
The docstring says "for `p = ∞` the set has to be relatively separated". It does not. That hypothesis is needed only to pass from `p = ∞` to `q < ∞` (Theorem 3.4(a)); here the exponent does not change. The paper has no such hypothesis, so this is an unjustified difference.
*Proof without it, `p = ∞`.* As in M16, a `δ`-net `Λ₀ ⊆ Λ` is separated and sampling for `A^∞_φ`; for `p = ∞` the upper inequality is trivial, so a set that contains a sampling set is sampling.
Theorem 1.4(a): `τ` restricted to `Λ₀` is a compatible Lipschitz deformation; `τ_jΛ₀` is sampling for large `j`, hence `τ_jΛ` is.
Proposition 5.1: along a subsequence `Λ₀+ζ_j → Γ₀` with `Γ₀ ⊆ closure Γ` (`WeakConv.mem_closure`); `Γ₀` is sampling for `ψ`, and `sup_{closure Γ} = sup_Γ` by continuity.
Theorem 5.3, `p = ∞`: (→) the previous line; (←) `exists_limit_not_uniqueness` allows arbitrary sets.
*Fix.* Delete `hΛ` in `theorem_1_4_a`, `eventually_isSamplingSeq_deformation`, `theorem_1_4_homogeneous`, `IsWeakLimit.isSamplingSeq`, `proposition_5_1_5_2`. In Theorem 5.3 replace `hΛ` by `(hΛ : p ≠ ∞ → IsRelativelySeparated Λ)` (needed there only for (←): `Λ = ℂⁿ`). Correct N-05. Put the net argument in a lemma (`exists_separated_isSamplingSeq_subset`) in `Fock/Frame`; M16 uses it too.

**3. minor (numbering).** The printed article has Propositions **4.1** and **4.2**, not 4.3 and 4.4 (4.3 is a Remark). Rename `proposition_4_3` → `proposition_4_1`, `proposition_4_4` → `proposition_4_2` in `Main`, `SDChallenge`, both comparator files, docstrings of `Compactness`, blueprint. In `Defs.lean`, `IsUniformlyLocalized`: the uniformity property is (55), not (47).

**4. minor (coverage).** Corollary 3.2 is a numbered result and is missing in `Main` (it is proved in the scaffold as `exists_bessel`): add `corollary_3_2 := exists_bessel n M hp`. Formula (15) of Lemma 3.1 is also missing; it is false as printed for `0 < r < 1` (`f(z) = z`, `|∇|f|^r| = r|z|^{r-1} → ∞`), and `exists_abs_sub_le` replaces it. Say this in the docstring of `lemma_3_1`.

**5. minor (order of modules).** M08 (`exists_global_gauge`, `exists_modulus`, `exists_abs_sub_le`) uses that `φ(·-ζ)+Re H` is a weight, but `IsWeight_translate` is in `Fock/Kernel.lean`, which imports `Fock/Local.lean`. *Fix:* move `IsWeight_translate`, `IsWeight_const_mul`, `IsWeight_mono` to the beginning of `Fock/Local.lean`. (M08 also calls `exists_smooth_weight` by another name, `IsWeight.exists_smooth`.)

**6. minor (import).** M11 uses `exists_separated_net` and `IsSeparated.isRelativelySeparated`; `Fock/Frame.lean` does not import `StrictDensity.Abstract.WeakSets`. Add the import, and M05 in the README row of M11. In the same place "unimodular factors: check": there are none, `∫ f conj(K~(·,γ)) = f(γ)` exactly.
Also "it equals `K~` (both reproduce `V²`, continuous)" deserves its argument: `L = K - K~` is Hermitian and continuous, `∫L(x,z)f(z)dz = 0` for `f ∈ V`; `K(·,w)` (an `ℓ¹` combination of the `F_γ`) and `K~(·,w)` are in `V`, so `∫L(x,z)L(z,x)dz = 0`, `L = 0`.

**7. minor (constant that matters).** M12, step 2: Mathlib's `Complex.borelCaratheodory` bounds `|f|` on smaller discs, not the coefficients; with Cauchy's estimate on half the radius gives only `|a_i| ≤ CA(2/ρ)^i`, `ρ = 2^{k+1}/‖z‖`, and for `‖z‖ = 2^k` the series `∑_i (2/ρ)^i` diverges. Prescribe the radius `¾ρ` (ratio `2/3`), or prove `|a_i| ≤ 2A/ρ^i` by the integral formula. Then the rest of M12 is right.

**8. minor (omitted steps).** M15(a): to return from `p = ∞` to `p < ∞`, `τ_jΛ` must be relatively separated: cite `IsLipschitzDeformation.exists_encard_le`. M13–M16: for the weights `t_jφ` "bounds `m/2, 2M`" needs `max M 0` (for `n = 0`, `M` may be negative).
M14 (5.2): the constant of interpolation is "transported"; `isInterpolatingSeq_translate_iff` has no constant, so the map `f ↦ e^{H}f(·-ζ)` has to be used directly. M17: "`n = 0`: check": it is covered (`Λ` is the point; the inequality of Theorem 7.6 excludes `Λ = ∅`).

**9. minor (scope, to be recorded in N-11).** `IsWeight` contains `m > 0` and a global weight. Lemma 3.1 and Corollaries 3.2, 3.3 are printed for plurisubharmonic `ψ` with the upper bound only (in 3.1 and 3.2 only near the points). The Lean versions are weaker in this respect; it is harmless for the paper, since they are applied only to weights with (1), but it should be stated. Lemma 2.4 for `θ = i∂∂̄φ` only: already in N-07.

## D. Checks without findings
* Junk values: `fockNorm`, `seqNorm` for `p = ∞` and `p = 0` (the only place without `1 ≤ p` is Proposition 2.6, true also for `p = 0`); `bergmanMass` with `r ≤ 0`, `0/0`, infinite counts; `Λ = ∅`; `n = 0` (`[NeZero n]` is necessary in 1.2 and 1.3: for `n = 0` the point is sampling and interpolating with density `1`; in 1.1 (7) and 2.1 it is only convenient); Bochner integrals in `IsReproducingKernel`, `IsRieszBasisOfKernels`: integrable integrands.
* `ε < 1` in Theorem 1.1 is necessary for `(1-ε)φ` to be a weight; all exponents `p` are a strengthening.
* `IsWeakLimit` allows every gauge `H_j`; uniqueness, sampling and interpolation do not depend on the gauge, so Theorem 5.3 is equivalent to the printed one.
* Theorem 3.4(a) really needs relative separation for `p = ∞`, `q < ∞` (`Λ = ℂⁿ`).
* `IsRieszBasisOfKernels` with arbitrary multiples `a_λ` contains the printed statement.
