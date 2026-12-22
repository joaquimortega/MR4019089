# Vendored code

`FockHypersurfaces/` is copied from the formalization of J. Ortega-Cerdà, A. Schuster, D. Varolin, *Interpolation and sampling
hypersurfaces for the Bargmann–Fock space in higher dimensions* (MR2217685), repository `joaquimortega/MR2217685`, commit
`1f17597be45140ba002a6b6b1c46ef739830ff51` (Apache 2.0, same author). Only the files needed for `Kernel` (averages of weights), `Twisted`
(Hörmander's theorem on `ℂⁿ` and the localised canonical solution) and `Gauge` (pluriharmonic approximation of weights) are here.

Only change: the theorems `FH.exists_canonical_solution`, `FH.localized_estimate` (`Twisted.lean`) and `FH.exists_entire_approx`
(`Gauge.lean`) are no longer `private`.
