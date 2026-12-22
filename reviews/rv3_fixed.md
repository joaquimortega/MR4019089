# rv3: the corrected version `fixed/strict_density_fixed.tex` and `NOTEBOOK.md`
Referee report. Lines are those of `strict_density_fixed.tex` (112988 bytes, generated 22 Dec 22:51, not yet committed). Printed pages are those of `literature/2019JFA.pdf`. Reference [14] was read in its arXiv source (1311.3861).

## Verdict
The corrections are right. The new proof of Theorem 1.2 (Lemmas 6.2, 6.3, 6.4) is correct for all weights with (1) and all `p`, the corrected Theorem 1.4 is correct in both parts, and so is the new frame in Proposition 7.7. The counterexamples in N-01, N-02 and N-04 are correct.
**No blocker. Three majors**: one false sentence in the TeX, which occurs twice (F1, only the 2-homogeneous side remark; the proof of Theorem 1.2 does not use it), and two wrong statements in the notebook (F2, F3). The rest is minor.

I compiled the original and the corrected file in a scratch folder: every label of the original has the same number in both, only 6.2, 6.3 and 6.4 are new, and there is no undefined reference.

## Majors

### F1. Major. Dilations with factor > 1 do not give part (b) (lines 416-417 and 1608-1609)
The text says that for 2-homogeneous `φ` Theorem 1.2 follows from Theorem 1.4 with `Λ_j = (1+1/j)Λ`. This is right for sampling: `D⁻(Λ) = (1+1/j)^{2n}D⁻(Λ_j) > 1`. For interpolation it gives only `D⁺(Λ) = (1+1/j)^{2n}D⁺(Λ_j) ≤ (1+1/j)^{2n}`, which is no information. One needs the contraction `(1-1/j)Λ`, and Lemma 6.1 is stated only for `a > 1`. (The printed paper hides this in "follows similarly".)

Line 416, replace `In the last case ... $\Lambda_j=(1+\tfrac1j)\Lambda$.` by
```tex
In the last case Theorem~\ref{th_intro} follows from Theorem~\ref{th_lip_main} with
$\Lambda_j=(1+\tfrac1j)\Lambda$ for sampling, and $\Lambda_j=(1-\tfrac1j)\Lambda$ for interpolation.
```
Lines 1608-1609, replace by
```tex
\chg{If $\phi$ is $2$-homogeneous, the theorem follows from Theorem \ref{th_lip_main}, the next lemma and
Theorem \ref{th_non_strict}: if $\Lambda$ is sampling, so is $\Lambda_j:=(1+1/j)\Lambda$ for some $j$, and
$D^-_\phi(\Lambda)=(1+1/j)^{2n}D^-_\phi(\Lambda_j)>1$; if $\Lambda$ is interpolating, so is
$\Lambda_j:=(1-1/j)\Lambda$ for some $j\geq2$, and $D^+_\phi(\Lambda)=(1-1/j)^{2n}D^+_\phi(\Lambda_j)<1$.}
```
Lemma 6.1 (line 1614): `$a>1$` → `\chg{$a>0$}`. The proof is the same. In N-03 write "to `(1±1/j)Λ`".

### F2. Major (notebook). "Theorems 1.1, 1.2, 3.4, 5.3, 7.1, 7.5 and 7.6 stand" contradicts N-05 and N-08
As printed, Theorem 3.4(a) is false: `Λ = ℂⁿ` is sampling for `A^∞_φ` and for no `p < ∞`. The converse half of Theorem 5.3 is false for `p < ∞`, with the same `Λ` (every weak limit is dense in `ℂⁿ`, so it is a uniqueness set). Theorem 1.1 needs `ε < 1`. So N-05 is of kind **E** for these two statements, not C. Replacement:
> **Main results.** Theorems 1.2, 7.1, 7.5 and 7.6 stand. Theorem 1.1 stands for `0 < ε < 1` (N-08). Theorem 3.4(a) for `p = ∞`, and the converse part of Theorem 5.3 for `p < ∞`, need `Λ` relatively separated (N-05). Theorem 1.4 is false as printed (N-01); ...

and kind `E, C` for N-05 in the table and in its title.

### F3. Major (notebook). N-06 describes the error wrongly
In (15) `r` is the exponent of `|f|`, not a radius (table: "(15) for small radii"). The printed lemma lets the constant depend on `r`, so "cannot be uniform for `0 < r < 1` as the text suggests" is not the problem. For **each** `r ∈ (0,1)` inequality (15) is false: with `f(w) = w₁`, `|∇|f|^r| = r|w₁|^{r-1}` tends to infinity at the zeros, and the right-hand side is bounded. The correction in the TeX (`r ≥ 1`) is right. Replacement:
> | N-06 | 9 | E | (15) for exponents `r < 1` |
>
> ## N-06 (E). Formula (15)
> For every fixed `0 < r < 1` it is false: for `f(w) = w₁` the gradient of `|f|^r` is not bounded near the zeros of `f`. It holds for `r ≥ 1`, and only `r = 1` and `r = 2` are used. The Lean statement is ...

## Minor findings: the new text

**F4 (l. 833-834, unchanged sentence that is now wrong).** "In many situations, as in this article, Lipschitz deformations preserve sampling sets and interpolating sets." This is what N-01 refutes. Replace by
```tex
In many situations Lipschitz deformations preserve sampling sets and interpolating sets\chg{; in this article
we need an additional condition}.
```

**F5 (l. 836-848, compatible deformations).** The definition is right and its three examples are true, but only the third one is justified, and "by equicontinuity" uses a fact that is not stated. The letter `q` is also used in Section 4.2. Replace the text after the display by
```tex
This holds, for the weights with \eqref{eq:subharm_bounds}, in the following cases: if $\partial\bar\partial\phi$ is
constant (take the difference as $\mathrm{Re}\,H$); if $\sup_{\lambda}|\tau_j(\lambda)-\lambda|\to0$; and if
$\phi(sz)=s^2\phi(z)$ for $s>0$ and $\tau_j(\lambda)=t_j\lambda$ with $t_j\to1$. For the last two write
$\phi(\lambda+z)=\mathrm{Re}\,G_\lambda(z)+u_\lambda(z)$ with $G_\lambda$ entire and $u_\lambda$ given by Lemma
\ref{lem:poincare-lelong}. The functions $u_\lambda$ are bounded and equicontinuous on compact sets, uniformly in
$\lambda$, because $\Delta u_\lambda$ is bounded. In the second case, with $h=\tau_j(\lambda)-\lambda$, the
difference is $\mathrm{Re}(G_\lambda(z+h)-G_\lambda(z))+u_\lambda(z+h)-u_\lambda(z)$. In the third case
$\phi(t\lambda+z)=t^2\phi(\lambda+z/t)=t^2\mathrm{Re}\,G_\lambda(z/t)+t^2u_\lambda(z/t)$, and
$t^2u_\lambda(z/t)-u_\lambda(z)\to0$ as $t\to1$.
```

**F6 (l. 1499-1512, proof of Theorem 1.4(a)).** I checked the claim `(Γ-v, ψ_v) ∈ W(Λ,φ)`, with its signs; it is right. Three points are missing or out of place.
(i) "the sets `Λ_j` are relatively dense, uniformly for large `j`" is not obvious; it is part (c) of the lemma of [14] that the paper already cites for the separation (Lemma 6.7; part (b) is the uniform relative separation).
(ii) "there exists a separated set Γ" (l. 1499, printed text): for a relatively separated `Λ` the limit is only relatively separated.
(iii) The last step "applying Theorem 3.4 once more" now needs `Λ_j` relatively separated.
All three are solved by reducing to a separated set at the beginning, for every `p`. At the end of the first paragraph of Part (a) add
```tex
\chg{Here we use that $\Lambda_j$ is relatively separated for large $j$ if $\Lambda$ is \cite[Lemma 6.7]{grorro15}. By the
remark after Theorem \ref{thm_wiener_samp}, $\Lambda$ contains a separated sampling set $\Lambda_0$ for
$A^\infty_\phi$. The restrictions of $\tau_j$ to $\Lambda_0$ satisfy the same hypotheses, and $\Lambda_j$ is
sampling for $A^\infty_\phi$ if $\tau_j(\Lambda_0)$ is. So we may assume that $\Lambda$ is separated.}
```
delete "(For `p=∞` we first replace ... contained in it.)" in l. 1503, and write `and then the sets $\Lambda_j$ are relatively dense, uniformly for large $j$ \cite[Lemma 6.7]{grorro15}`.

**F7 (Theorem 1.4 and Section 6.1).** The paper now says "Without the compatibility the statement is false" (l. 413), "the density of `aΛ` can be larger" and "need not be sampling or interpolating" (l. 1624-1625), but gives no example; the only one is in `NOTEBOOK.md`. A reader of the paper needs it. After the proof of Theorem 1.4 add
```tex
\chg{\emph{Example.} Let $n=1$ and $\phi(z)=|z|^2+F(\mathrm{Re}\,z)$, where $F\in C^{1,1}(\Rst)$, $F''=12$ on
$[4^k,4^{k+1})$ for $k\geq1$ odd, and $F''=0$ elsewhere. Then $\partial^2\phi/\partial z\partial\bar z$ is $4$ on
the strips $4^k\leq\mathrm{Re}\,z<4^{k+1}$ with $k$ odd, and $1$ elsewhere, and far from the boundaries of the strips
$K_\phi(z,z)e^{-2\phi(z)}$ is close to $8/\pi$ and $2/\pi$, respectively. By Theorem \ref{sharp} there is a sampling set
$\Lambda$ with $D^+_\phi(\Lambda)<4$. Let $a>1$. In the strips $4^{k+1}<\mathrm{Re}\,z<a4^{k+1}$, $k$ even, whose width
tends to $\infty$, the set $a\Lambda$ is the image of a part of $\Lambda$ where the weight has density $1$, and the
weight there has density $4$. Hence $D^-_\phi(a\Lambda)\leq D^+_\phi(\Lambda)/(4a^2)<1$, and $a\Lambda$ is not a sampling set for
any $a>1$. In the same way, with $k$ odd, if $\Lambda$ is interpolating and $D^-_\phi(\Lambda)>1/2$, then
$D^+_\phi(a\Lambda)\geq4D^-_\phi(\Lambda)/a^2>1$ for $1<a^2<2$, and $a\Lambda$ is not interpolating.}
```

**F8 (l. 1624-1630, introduction to the three lemmas).** Theorem 5.3, Propositions 4.1 and 5.2 and Lemma 5.4 also assume (13), and "Recall the notation" refers to (60), which comes later. Replace "In all of them `φ` satisfies (1). Recall the notation" by
```tex
In all of them $\phi$ satisfies \eqref{eq:subharm_bounds}; by Proposition \ref{prop_a1} we may also assume
\eqref{eq_a1} (if $\tilde\phi=\phi+\mathrm{Re}\,G$, then $t\tilde\phi=t\phi+\mathrm{Re}\,tG$, so the statements for
$\phi$ and $\tilde\phi$ are equivalent). We write
```

**F9 (l. 1677-1680, Lagrange functions in Lemma 6.4).** The fact is true, but the reference is not enough: the form of Wiener's lemma that the paper quotes ([14, Prop. A.1], Theorem 7.1) gives lower bounds for all `q`, not an envelope for the inverse matrix. The statement needed is (47). Also `W` is used for the envelope and in `W(L^∞,L¹)` in the same formula, and `W(Λ,φ)` is in use. Replace the first sentences by
```tex
We use that an interpolating set $\Lambda$ for a weight $\phi$ has Lagrange functions $l_\lambda$,
$l_\lambda(\lambda')=\delta_{\lambda,\lambda'}e^{\phi(\lambda)}$, with
$|l_\lambda(z)|e^{-\phi(z)}\leq\env(z-\lambda)$, $\env\in W(L^\infty,L^1)$. Indeed, $\Lambda$ is separated and
interpolating for $A^2_\phi$, so the functions $\widetilde{K_\phi}(\cdot,\lambda)$, $\lambda\in\Lambda$, are a Riesz
basis of their closed span $V'$. By \eqref{eq:offdiag-bound} $V'$ is a localizable space in the sense of Definition
\ref{loc_subspace}, with this basis as frame. Its canonical dual frame is the biorthogonal system, that is, the
functions $l_\lambda e^{-\phi}$, and it has an envelope by \eqref{eq_loc2}.
```
The rest of the lemma is right (both cases of the claim, `q_p ∉ Λ`, separation of `Λ'`, row sums, solution of the interpolation problem). `T > 2ρ+2` is implicit. A sum of values `U(q_{p'}-q_p)` needs a pointwise envelope: say "we take the envelopes continuous".

**F10 (l. 1149-1160, Proposition 5.1).** The reduction for `p = ∞` is right, and so is `2 rel(Λ)ε`. In (27) (l. 1198), printed text: from `‖h‖² ≥ 1/2` and `‖u_j‖² ≲ ε` one gets `1/2 - Cε^{1/2}`, not `1/2 - Cε`. Replace by `\geq 1/2 -C \chg{\varepsilon^{1/2}}`. Same type of misprint as the one corrected in Proposition 4.1; add to N-10.

**F11 (Section 7.6, l. 2258-2262).** Theorem 7.5 assumes `Λ` relatively separated. Add at the end of the proof:
```tex
\chg{(The hypothesis that $\Lambda$ is relatively separated holds for interpolating sets by Corollary
\ref{cor_int_set}, and for sampling sets with $p<\infty$ by the upper sampling inequality for the functions
$K_{\phi,z}e^{-\phi(z)}$, \eqref{eq_diag} and \eqref{eq:c2}.)}
```

**F12 (red version only, l. 2221-2222).** "It is not a frame, because (15) controls `|f|` and not `f`" is not a reason. Write: `The proof uses \eqref{eq:c2} for $f$, but it holds only for $|f|$; the family is in fact not a frame, see N-04`.

**F13 (l. 1601-1602).** "As a corollary of the method we show": Theorem 1.2 is no longer a corollary. Suggestion: `\chg{With the same compactness method} we show the result announced in the introduction:`.

## Minor findings: errors of the printed text that are neither corrected nor listed
Exact replacements; all harmless.
* **F14**, p. 3, l. 259: `K(w,z) = e^{π w̄ z}` should be `$K(z,w) = e^{\pi z\bar{w}}$` (by p. 2 the kernel is holomorphic in the first variable).
* **F15**, p. 20, l. 1420 and the next display: with `f_{j,w}(z) = K(z,w)...` the number `μ_j(f_{j,w})` is `∑ d_λ K(λ,w)...`, but (33) and (34) contain `K(w,λ)`, the conjugate. Replace `K_{\phi_{-\lambda_j}}(z,w)` by `K_{\phi_{-\lambda_j}}(w,z)` and `K_{\psi}(z,w)` by `K_{\psi}(w,z)` in the two definitions.
* **F16**, p. 21, l. 1462: `f_{w,j}` → `f_{j,w}` (twice).
* **F17**, language: p. 16 "We use of Hörmander's" → "We use Hörmander's"; p. 22 "for all for sufficiently large" → "for all sufficiently large"; p. 27 "expand the same Hilbert space" → "span the same Hilbert space"; p. 31 "producing kernel" → "reproducing kernel"; p. 32 "then assert" → "then asserts"; l. 2049 "the the operators" (arXiv only, not in print) → "the operators".
* **F18**, p. 33, Step 2: Proposition 4.2 assumes (13). Add "By Proposition 2.6 we may assume (13)".

## Minor findings: `NOTEBOOK.md`
* **F19, N-01.** "and then uses Proposition 5.1 for the pair `(Γ, ψ)`": the paper uses **Theorem 5.3** in part (a) (p. 22, printed "Proposition 5.3") and **Proposition 5.2** in part (b) (p. 23). Replace by "and then uses Theorem 5.3 (part (a)) and Proposition 5.2 (part (b)) for the pair `(Γ, ψ)`".
* **F20, N-09.** Title, table and pages point to Lemma 5.4, where, as the entry itself says, the problem does not occur. It occurs in the proof of Proposition 5.1, p. 16: `‖h|_{Λ+ζ_j}‖² ≤ 2ε` should be `≤ 2 rel(Λ) ε`. Table: `| N-09 | 16 | G | Proposition 5.1: points can merge in weak limits |`; title: `## N-09 (G). Proposition 5.1 and the use of rel(Λ)`; add the formula to the text.
* **F21, N-10, pages.** The kernel `K_φ̃` is on p. **9**, not p. 8. The bound of `‖h*_j‖` is on p. **15**, not p. 14. `φ_{λ_j}` is on p. 19 and p. **22** (on p. 20 the misprint is `Λ^j` for `Λ_j`). `W(C₀,L¹)` in Theorem 7.1 is on p. **24**.
* **F22, N-10, (36).** There is one sum in (36), not two, and the exponential is also misprinted: "p. 22: in (36) `∑_{z∈Λ_j}|f_j(z)|^{-φ(z)}` should be `sup_{z∈Λ_j}|f_j(z)|e^{-φ(z)}`".
* **F23, N-10, omissions.** Changed in the TeX but not listed: p. 2 "Beurling upper densities"; p. 5 "in Lipschitz-wise", "Lemma 7.1" for Theorem 7.1; p. 8 `v(z) ≤` for `|v(z)| ≤`; p. 10 "interpolating set `A^p_φ`" without "for"; p. 13 `sup_{z∈ℂ}` for a supremum over a ball of `ℂⁿ` (the global one is infinite in general); p. 14 `u` for `u_j`; p. 18 `f(γ_j) = a_j` for `f(γ) = a_γ`; p. 19 and 21 a bracket `[` for `|`; p. 20 `Λ^j` for `Λ_j`; p. 22 "Proposition 5.3" for Theorem 5.3; p. 28 `S*C̃` for `C̃S*`. To these add F10, F14, F15, F16.
* **F24, N-03, step 2.** Correct, and equal to the TeX. In step 1 one can add that `p = ∞` for sampling and `p = 1` for interpolation are used.

## What I verified
**Section 3.3, remark after Theorem 3.4.** Upper inequality with normalized kernels: relative separation for `p < ∞`. Fine net: `sup_Λ ≤ sup_{Λ₀} + Cδ‖f‖`. Correct.
**Theorem 5.3, new hypothesis.** Correct: for `p = ∞` no separation is needed, since Proposition 5.1 covers this case and every sequence of sets has a weakly convergent subsequence.
**Theorem 1.4.** (a) `φ_{-ζ_j}(·+τ_j(λ_j)-ζ_j)` equals `φ(·+τ_j(λ_j))` up to `Re` of an entire function and converges to `ψ(·+v)`; by compatibility `φ(·+λ_j)` has the same limit; `Λ-λ_j → Γ-v` by (c) (one inclusion) and (d) with (c) (the other). `f(·+v)e^G` is a nonzero function of `A^∞_{ψ_v}` that vanishes on `Γ-v`. (b) the same with `v = 0`. Correct.
**Lemma 6.1.** `#(aΛ∩B_r(z)) = #(Λ∩B_{r/a}(z/a))`, and the pull-back of `(i∂∂̄φ)^n` under `z ↦ az` is `a^{2n}(i∂∂̄φ)^n`. Correct for all `a > 0`, also for densities `0` and `∞`. The constant in (6) is right.
**Lemma 6.2.** Correct; the division by `t_j` is harmless since `t_j → 1`.
**Lemma 6.3.** `Γ''` has at most one point, `Γ ⊆ Γ'∪Γ''`, `F ∈ A^∞_{(1+ε)ψ}` vanishes on `Γ`, `K_{εψ}(ζ,ζ) > 0`. Correct.
**Lemma 6.4 and proof of Theorem 1.2.** Correct, see F9. The passage from densities of `Λ∖Λ'` and `Λ∪Λ'` to strict inequalities uses only the upper bound in (10).
**Proposition 7.7.** `⟨f,F_γ⟩ = f(γ)`; the diameter of `δI` is `δ√d < 1`, so all balls used are in `B_2(γ)`; summation gives `Cδ²‖f‖²`. Correct; (55) still follows from (15) with `r = p = 1`.
**Proposition 4.1.** The reversed (22) gives (23). Correct.
**Lemma 2.4.** `v_{1,0} = conj v_{0,1}`: from `θ_{kj} = -conj θ_{jk}` for a real form. Correct.
**N-01.** Densities `2c/π`, `2(r/a)²` against `8r²`, `D⁻(a_jΛ) ≤ D⁺(Λ)/(4a_j²) < 1`; in (b) `a_j² < 2` exactly for `j ≥ 3`. Both parts correct, and the existence of the two sets follows from (7).
**N-02.** `4D⁻(Λ)/a² > 1 ≥ D⁺(Λ)` for `1 < a² < 2`. Correct.
**N-04.** `f_w` has phase `2w Im z`; one integration by parts in `Im z` gives the factor `1/w`, uniformly in `γ` with Gaussian decay, so the sum of squares is `O(w^{-2})`, while `‖f_w‖` is constant. Correct for every `δ`.
**N-05, N-07, N-08, N-11.** Correct, apart from F2. Pages of N-02 to N-08 correct.
**Section 7.** Theorems 7.1, 7.5, 7.6 and Theorem 1.1 read again with their proofs: no further error.
