# Review rv4: the final statements

Independent referee report on (1) `theorem_1_4_printed_false`, (2) the plan to delete `[NeZero n]`, (3) the 28 other statements of `StrictDensity/Main.lean`.
Read at commit `a25d7ed`: `Main.lean`, `StrictDensity/Defs.lean`, `FockHypersurfaces/Defs.lean`, `Fock/Counterexample.lean`, the first part of `Fock/Counterexample/Weight.lean`, the density theorems of `Fock/Frame.lean` and `Fock/Sharp.lean`, `NOTEBOOK.md`, `README.md`, the printed paper (text of the PDF).
**No Lean was run**: that the statements are proved, with standard axioms, is taken from the project. By script, the 29 statements of `SDChallenge.lean` agree with those of `Main.lean`.

## Verdict
| Point | Verdict |
|---|---|
| 1. `theorem_1_4_printed_false` | **Correct.** It contradicts the printed Theorem 1.4, (a) and (b), for `n = 1`, `p = 2`. N-01 and the README text are mathematically right; optional wording in F4, F5 |
| 2. `[NeZero n]` | **Delete it** in the six theorems: they are true for `n = 0`. It is necessary in `theorem_1_2_a`, `theorem_1_2_b`, `corollary_1_3`, which are false for `n = 0`. The notebook must change at the same time (F1) |
| 3. The other statements | **No serious problem.** Two small differences are not recorded (F2, F3) |

## 1. Theorem 1.4 is false as printed

### The Lean statement against the printed theorem
| Printed | Lean | |
|---|---|---|
| `φ : ℂⁿ → ℝ` plurisubharmonic with (1), `m, M > 0` | `IsWeight 1 4 φ`, `n = 1`: continuous, both bounds as currents. This implies plurisubharmonic | ok |
| No other standing assumption in the statement. Its proof reduces to (13) by Proposition 2.6 | None. The Lean weight is `‖z‖²` for `Re z ≤ 4` and `O(‖z‖²)` everywhere, so it also satisfies (13): that assumption would not save the theorem | ok |
| every `p ∈ [1,∞]` | `p = 2`; one exponent is enough to refute | ok (F5) |
| `Λ` sampling: `A‖f‖^p ≤ ∑ ≤ B‖f‖^p`, `A, B > 0` | one constant `C ≥ 0` for both inequalities between norms. `C` may be increased, so it is the same notion | ok |
| `Λ` interpolating: every `a ∈ ℓ^p_φ(Λ)` is attained | the same; the data are functions on `ℂⁿ` of which only the values on `Λ` matter | ok |
| no condition on `Λ` in 1.4 | none. Besides, a sampling set for `p = 2` is relatively separated and an interpolating set is separated, so the sets are not pathological | ok |
| `τ_j : Λ → ℂⁿ`, `Λ_j = τ_j(Λ)` (3.5(a)) | `τ_j` is defined on `ℂⁿ`; its restriction is a map as in the paper. The function in `IsLipschitzDeformation` and the one in the image `'' Λ` are the same expression | ok |
| 3.5(b) `τ_j(λ) → λ` | `tendsto` | ok |
| 3.5(c) `sup_{‖λ-λ'‖≤R} ‖…‖ → 0` | `local_isometry`, the `ε`-form of the same limit | ok |
| 3.5(d) `∃ R', j₀` | `proper`: `∃ R' > 0, ∀ᶠ j`, the same order of quantifiers | ok |
| "for sufficiently large `j`" | (a) `∀ j, ¬ …`; (b) `∀ᶠ j, ¬ …`. `atTop` on `ℕ` is not trivial, so each one excludes `∀ᶠ j, …` | ok |

Direct check of 3.5 for `τ_j(z) = a_j z`, `a_j = 1 + 1/(j+1)`: the difference in (c) is at most `R/(j+1)`; in (d) `|λ-λ'| ≤ R/a_j ≤ R`. The paper itself gives dilations as an example (p. 11, `A_jΛ` with `A_j → I`) and uses these ones on p. 23.

* **Index.** `j ≥ 0` in Lean with `1 + 1/(j+1)` is the sequence `1 + 1/j`, `j ≥ 1`, of p. 23, with nothing omitted. (a) includes the factor `2`.
* **Casts.** `(j + 1 : ℝ)` is the real number, so `1 / (j + 1 : ℝ)` is a real division, not a division in `ℕ`. The real factor is then cast to `ℂ`.
* **Precedence.** `∃ φ, IsWeight ∧ (∃ Λ, sampling ∧ deformation ∧ ∀ j, ¬ …) ∧ ∃ Λ, interpolating ∧ deformation ∧ ∀ᶠ j, ¬ …`. The first `∃ Λ` is in parentheses and the second extends to the end. The same `φ` serves for both parts, which is more than needed.
* **Not trivially true.** The conclusions are negations of the correct notions, and the hypotheses are positive statements about the same `Λ`. `Λ = ∅` is not sampling, and its dilates are interpolating; `Λ = ℂ` is not sampling for `p = 2`. No junk value is involved.
* **No circularity.** The proof uses Theorems 1.1 and 2.1 and the kernel estimates, not Theorem 1.4 or Lemma 6.1.

### The example of N-01, redone by hand
* `∂²/∂z∂z̄` of `|z|² + F(Re z)` is `1 + F''/4`, which is `1` or `4`. If `F'' = 12` on an interval, `F = 6x² +` affine, and `6x² = 3|z|² + 3Re z²`. So `φ` is `4|z|²` up to the real part of an entire function.
* For `c|z|²`, `K(z,z)e^{-2φ} = 2c/π`, so the mass of `B_r` is `2cr²`: `2r²` or `8r²`.
* (a) `k` even, `4^{k+1} < Re z < a_j4^{k+1}`, `a_j ≤ 2`: `z ∈ S_{k+1}` (density 4) and `z/a_j ∈ S_k` (density 1). For fixed `r` and large `k` both balls are deep in their strips. The quotient is at most `(D⁺+o(1))·2(r/a_j)²/(8r²)`, so `D⁻_φ(a_jΛ) ≤ D⁺_φ(Λ)/(4a_j²) < 1` when `D⁺_φ(Λ) < 4`. Correct for every `j ≥ 1`.
* (b) `k` odd: the quotient is at least `(D⁻-o(1))·8(r/a_j)²/(2r²)`, so `D⁺_φ(a_jΛ) ≥ 4D⁻_φ(Λ)/a_j²`, which exceeds `2/a_j²` when `D⁻_φ(Λ) > 1/2`. This is `> 1` if `a_j² ≤ 2`, that is, `j ≥ 3` (`(4/3)² = 16/9`; `j = 2` gives `9/4`). The bound `j ≥ 3` is right.
* The Lean proof uses `D⁺ < 2`, and `D⁻ > 7/8` with `a ≤ 3/2` (`4·(7/8)/(9/4) = 14/9 > 1`), with errors `κ/8`. The numbers agree with the text.
* The diagnosis of the wrong step (pp. 21 and 23: Lemma 3.5 gives other translations) is right. The three sufficient conditions in "Correction" are right.
* README: the row of the table and the paragraph on N-01 are correct.

## 2. The hypothesis `[NeZero n]`

### `n = 0` by hand
`Cn 0` is one point `o`. Its volume is `1`; the argument only needs `0 < v < ∞`, `v = vol{o}`.
* `IsWeight m M φ` says only `0 < m` (`v = 0`, and all the integrals of the Levi form are `0`). So there are weights, for example `φ = 0`, `m = M = 1`.
* Every function is entire with finite norm. The reproducing kernel is the number `e^{2φ(o)}/v`: it exists and is unique, and `fockKernel` equals it. Hence `bergmanMass φ o r = v · (1/v) = 1` for every `r > 0`.
* The quotient in (2), (3) is constant for `r > 0`. So `D⁺(∅) = D⁻(∅) = 0/1 = 0` and `D⁺({o}) = D⁻({o}) = 1/1 = 1`. The values for `r ≤ 0` do not matter for `atTop`.
* `{o}` is sampling and interpolating for every `p ≥ 1`. `∅` is interpolating (no condition) and not sampling (`f = 1`).

| Statement for `n = 0` | |
|---|---|
| `one_le_lowerDensity`, `theorem_2_1` (sampling) | only `{o}`: `1 ≤ 1`. True |
| `upperDensity_le_one`, `theorem_2_1` (interpolation) | `∅`: `0 ≤ 1`; `{o}`: `1 ≤ 1`. True |
| `iInf_upperDensity_eq_one`, `theorem_1_1_density` | `⨅` over the only sampling set, `{o}`; the other set contributes `⨅ over ∅ = ∞`. Value `1`. True |
| `iSup_lowerDensity_eq_one`, `theorem_1_1_density` | `max(0, 1) = 1`. True |
| `theorem_1_2_a`, `theorem_1_2_b` | `{o}` would give `1 < 1`. **False** |
| `corollary_1_3` | `{o}` is both. Also the multiple `a = 1` of the kernel is a Riesz basis of the one-dimensional space. **Both parts are false** |

In the source, the proofs of the six theorems contain nothing that depends on `n ≥ 1`, and the lemmas they call have no such hypothesis. The build has to confirm it.

### Is it an improvement?
Yes. The statements become more general, an unused hypothesis disappears, and `[NeZero n]` remains exactly where the theorem needs it, which is informative. A reader could only be confused by texts that still say that Theorem 1.1 needs `n ≥ 1`: see F1. One sentence in the docstrings of 1.2 and 1.3 is enough.

## 3. The other 28 statements
Read next to the paper; only what could be serious was checked.
* **Precedence.** In Mathlib the body of `⨅`, `⨆` is parsed at level 60 and that of `∑'` at 67. So `⨅ …, upperDensity φ Λ = 1 ∧ ⨆ …, lowerDensity φ Λ = 1` is `(⨅ …) = 1 ∧ (⨆ …) = 1`. In `theorem_7_1`, `∑' l, P i l * P l j = P i j` is `(∑' …) = P i j`, and `∑' i, A l i * ∑' j, P i j * c j` is `A(Pc)`. In `theorem_3_4`, `lemma_3_5`, `theorem_1_4_homogeneous`, `proposition_5_1_5_2` the implications are in parentheses on both sides of `∧`.
* **Hypotheses.** None is vacuous. `IsWeight`, `IsLocalizedFrame` (by `proposition_7_7`), `IsCompatibleDeformation` (by `theorem_1_4_homogeneous`) and the hypotheses of `lemma_5_4` can be satisfied.
* **Constants.** `kernel_bounds`, `lemma_2_4`, `proposition_2_6`, `lemma_3_1`, `corollary_3_2`, `proposition_4_1`, `theorem_7_1` have the constants before `φ`, `Λ`, `p`, `q` as the paper claims.
* **Weaker than printed, with a note:** `ε < 1` (N-08), compatibility in 1.4 (N-01), relative separation for 3.4(a) and 5.3 (N-05), (15) (N-06), `θ = i∂∂̄φ` and the logarithm (N-07), both bounds of (1) in 3.1–3.3 (N-11), Lemma 6.1 (N-02, README).
* **Weaker than printed, without a note:** F2 and F3. Both are minor.

## Findings

**F1. (to do together with point 2) Where `n ≥ 1` is needed.** The table of `NOTEBOOK.md` says "Theorem 1.1 needs `ε < 1`, and `n ≥ 1`". The text of N-08 does not mention `n`, and the claim is wrong: Theorem 1.1 with (7) holds for `n = 0`; Theorem 1.2 and Corollary 1.3 do not.
*Fix.* Table: "Theorem 1.1 needs `ε < 1`; Theorem 1.2 and Corollary 1.3 need `n ≥ 1`". Add to N-08: "For `n = 0` the space is one-dimensional and the point is sampling and interpolating, with density `1`; so Theorem 1.2 and Corollary 1.3 need `n ≥ 1` (`[NeZero n]` in Lean). The other results hold for `n = 0`."
Also: delete the last sentence of the implementation notes of `Fock/Frame.lean` ("The proofs … do not use the hypothesis `NeZero n`"); regenerate `SDChallenge.lean` (`theorem_1_1_density`, `theorem_2_1`) and repeat the comparator; add "(`n ≥ 1`)" to the docstrings of 1.2 and 1.3.

**F2. (minor) The gauge in Proposition 4.1 and Lemma 5.4.** The paper fixes one weight `φ_ζ` for every `ζ` (Section 4.1), and Proposition 4.1 says that a subsequence of *these* converges. `proposition_4_1` and `lemma_5_4` say that there *exist* entire `H_j` for which the subsequence converges; `H_j` may depend on the sequence. The printed form follows with the general lemmas already in `Fock/Compactness` (`exists_subseq_weight`, for any gauge with a locally uniform bound, and `tendsto_fockKernel`), so nothing is lost. Only the docstring of `IsWeakLimit` mentions the freedom of the gauge.
*Fix.* One sentence in N-11: "The translated weights `φ_ζ` are not fixed: Proposition 4.1 and Lemma 5.4 give some entire `H_j`, and `W(Λ, φ)` allows every choice. The conclusions about sets do not depend on it."

**F3. (minor) Lemma 2.4 and the lower bound.** The printed lemma is for `0 ≤ θ ≤ M`; in Lean `IsWeight m M φ` includes `m > 0`. The constant does not depend on `m`, so this is harmless, but N-11 names only 3.1, 3.2 and 3.3.
*Fix.* Add Lemma 2.4 to that sentence of N-11.

**F4. (minor) "with a smoothed `F''`"** (N-01, last line of the counterexample). In Lean `F''` is `12·min(1, distance to the complement of the odd strips)`: continuous, not smooth. *Fix:* "with a continuous `F''`".

**F5. (optional) The other exponents.** The Lean theorem is for `p = 2`. The same sets refute the printed theorem for every `p ∈ [1,∞]`, by Theorem 3.4: the dilates of the sampling set are relatively separated, so the transfer from `p = ∞` is allowed. One sentence in N-01 would prevent the question whether the failure is special to `p = 2`. A change in Lean is not necessary.

**F6. (reminder)** The section "Status" of `README.md` still says "some proofs are still missing", and its row on `reviews/` does not mention this report.
