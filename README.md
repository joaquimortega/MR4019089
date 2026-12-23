# Formalization of Gröchenig–Haimi–Ortega-Cerdà–Romero, *Strict density inequalities for sampling and interpolation in weighted spaces of holomorphic functions* (2019)

A Lean 4 / Mathlib formalization of

> K. Gröchenig, A. Haimi, J. Ortega-Cerdà, J. L. Romero, *Strict density inequalities for sampling and interpolation in weighted spaces of holomorphic functions*, J. Funct. Anal. **277** (2019), 108282. MR4019089.

Page and theorem numbers are those of the journal. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`φ` is a weight on `ℂⁿ` with `m ω ≤ √-1∂∂̄φ ≤ M ω`, `0 < m`, and `A^p_φ` is the space of entire functions with `f e^{-φ} ∈ L^p`, `1 ≤ p ≤ ∞`. A set `Λ` is *sampling* if the norm of `f` is equivalent to the `ℓ^p` norm of `f e^{-φ}` on `Λ`, and
*interpolating* if every `ℓ^p` sequence is attained. `D^±_φ(Λ)` compare the number of points of `Λ` in large balls with the integral of `K_φ(z,z)e^{-2φ(z)}`.

| Paper | Lean (namespace `SD.Paper`) |
|---|---|
| **Theorem 1.1**: nearly critical sets, interpolating for `(1+ε)φ` and sampling for `(1-ε)φ`; formula (7) | `theorem_1_1`, `theorem_1_1_density` |
| **Theorem 1.2**: strict inequalities, `D⁻ > 1` for sampling and `D⁺ < 1` for interpolation | `theorem_1_2_a`, `theorem_1_2_b` |
| Corollary 1.3: no set is both; no Riesz bases of reproducing kernels | `corollary_1_3` |
| **Theorem 1.4**, corrected: stability under Lipschitz deformations | `theorem_1_4_a`, `theorem_1_4_b`, `theorem_1_4_homogeneous` |
| Theorem 1.4 is false as printed | `theorem_1_4_printed_false` |
| Formulas (10), (11); Theorem 2.1, Corollary 2.3 | `kernel_bounds`, `theorem_2_1`, `corollary_2_3` |
| Lemma 2.4, Proposition 2.6 | `lemma_2_4`, `proposition_2_6` |
| Lemma 3.1, Corollaries 3.2 and 3.3, **Theorem 3.4**, Lemma 3.5 | `lemma_3_1`, `corollary_3_2`, `corollary_3_3`, `theorem_3_4`, `lemma_3_5` |
| Propositions 4.1 and 4.2 | `proposition_4_1`, `proposition_4_2` |
| Propositions 5.1 and 5.2, **Theorem 5.3**, Lemma 5.4 | `proposition_5_1_5_2`, `theorem_5_3`, `lemma_5_4` |
| **Theorem 7.1** (Wiener's lemma on subspaces), Lemma 7.4, **Theorems 7.5, 7.6**, Proposition 7.7 | `theorem_7_1`, `lemma_7_4`, `theorem_7_5`, `theorem_7_6`, `proposition_7_7` |

These statements are in [`StrictDensity/Main.lean`](StrictDensity/Main.lean), the definitions in [`StrictDensity/Defs.lean`](StrictDensity/Defs.lean).

The results that the paper quotes are proved too: Sjöstrand's form of Wiener's lemma, the localization of the dual frame, the density theorem for frames and Riesz sequences, the bounds of the reproducing kernel on and off the diagonal, and the
growth estimate for `√-1∂∂̄u = θ`.

## What the formalization found

[`NOTEBOOK.md`](NOTEBOOK.md) has all the entries; the main ones:

- **Theorem 1.4 is false as printed** (N-01). The set is translated by `λ` and the weight by `τ_j(λ)`, and these can be far apart. It holds if the deformation is compatible with the weight (`SD.IsCompatibleDeformation`), in particular for dilations if
  `φ` is 2-homogeneous.
- **Lemma 6.1 is false** (N-02), and with it the proof of **Theorem 1.2**. The theorem is true: the proof here deforms the weight instead of the set, and then removes points from a sampling set or adds points to an interpolating set (N-03).
- **Proposition 7.7** (N-04): the frame used in the proof is not a frame, because of the phase of `f e^{-φ}`. Reproducing kernels at the points of a fine net are one.

A corrected version of the paper, with the same numbering, is [`fixed/strict_density_fixed.pdf`](fixed/strict_density_fixed.pdf).

**Not formalized**: Lemma 6.1 in its corrected form, which the proofs do not need; Lemma 2.4 for closed forms other than `√-1∂∂̄φ`; the remarks on the literature.

## Status

**No `sorry`, and no hypotheses from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The 29 theorems of `StrictDensity/Main.lean` are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`SDChallenge.lean`](SDChallenge.lean), which imports only Mathlib (see [`comparator/README.md`](comparator/README.md)). About 17,800 lines of Lean in 38 files, and 5,000 lines vendored from
the formalization of MR2217685; no linter warnings and `#lint` finds nothing ([`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md)).

## Building

Lean `v4.37.0-rc2`; the only direct dependency is AnalysisToolkit `v0.3.0`, which brings Mathlib `a7bad5ae` and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`.

```sh
lake exe cache get
lake build StrictDensity   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `StrictDensity/Abstract/` | Section 7 and the tools of Sections 2 and 3 that do not use holomorphic functions |
| `StrictDensity/Fock/` | the weighted spaces `A^p_φ` |
| `FockHypersurfaces/` | Hörmander's theorem and weights, from the formalization of MR2217685 ([`VENDORED.md`](VENDORED.md)) |
| `SDChallenge.lean`, `SDSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | module table, proof documents, quality pass |
| `reviews/` | independent reviews: statements and proof documents (rv1, rv2), corrected paper (rv3), final statements (rv4) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

Made with Claude Code: design and independent reviews by Claude Opus 5.6, implementation by Claude Sonnet 5.6. License: Apache-2.0.
