# Blueprint of MR4019089
K. Gröchenig, A. Haimi, J. Ortega-Cerdà, J. L. Romero, *Strict density inequalities …*, J. Funct. Anal. 277 (2019) 108282.

`E` = finite-dimensional real normed space with a Haar measure `volume`; `Cn n` = `EuclideanSpace ℂ (Fin n)`; `d` = real dimension.
The statements are in the Lean files (scaffold); the documents `Mxx` contain the proofs. `K~(z,w) = K(z,w)e^{-φ(z)-φ(w)}` is `normKernel φ z w`.

| Doc | Lean file | Paper | Depends on |
|---|---|---|---|
| M01 | Abstract/Amalgam | 3.2 | Defs |
| M02 | Abstract/Sjostrand | 7.1 (quoted Prop. A.1 of [GOR15], Sjöstrand) | M01 |
| M03 | Abstract/Dual | 7.2, formula (49) (quoted) | M02 |
| M04 | Abstract/Frame | 7.1-7.5 | M03 |
| M05 | Abstract/WeakSets | 3.4, 3.5 | Defs |
| M06 | Abstract/Fekete | 7.6 | M04, M05 |
| M07 | Abstract/Density | 2.1 (quoted) | M01 |
| M08 | Fock/Local | 3.1-3.3 | M01, FH |
| M09 | Fock/Kernel | 2.2, 4.2 | M08 |
| M10 | Fock/KernelDecay | (10), (11) (quoted) | M09, FH.Twisted |
| M11 | Fock/Frame | 7.7, 3.4, 2.1, 2.3 | M04, M05, M07, M10 |
| M12 | Fock/SizeControl | 2.4, 2.6 | M09, FH.Gauge |
| M13 | Fock/Compactness | 4.1, 4.2 | M10, M12 |
| M14 | Fock/WeakLimits | 5.1-5.4 | M05, M11, M13 |
| M15 | Fock/Deformation | 1.4 | M14 |
| M16 | Fock/Strict | 1.2, 1.3 | M14 |
| M17 | Fock/Sharp | 1.1 | M06, M14 |
| M18 | Main | all | all |
| M19 | Fock/Counterexample | the printed 1.4 is false (NOTEBOOK N-01) | M13, M15, M17 |

No result of the literature is taken as a hypothesis.
