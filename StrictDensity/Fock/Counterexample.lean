/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Deformation
public import StrictDensity.Fock.Sharp

/-!
# The printed Theorem 1.4 is false

A weight on `ℂ` whose curvature alternates between `1` and `4` on wider and wider strips, a sampling
set none of whose dilates by `1 + 1/(j+1)` is sampling, and an interpolating set whose dilates are not
interpolating for large `j`. So the hypothesis `IsCompatibleDeformation` is needed in Theorem 1.4.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

/-- **Theorem 1.4 as printed is false**, in both parts, for dilations of the plane. -/
theorem exists_weight_not_stable :
    ∃ φ : Cn 1 → ℝ, IsWeight 1 4 φ ∧
      (∃ Λ : Set (Cn 1), IsSamplingSeq φ 2 Λ ∧
        IsLipschitzDeformation (fun (j : ℕ) z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) Λ ∧
        ∀ j : ℕ, ¬ IsSamplingSeq φ 2 ((fun z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) '' Λ)) ∧
      ∃ Λ : Set (Cn 1), IsInterpolatingSeq φ 2 Λ ∧
        IsLipschitzDeformation (fun (j : ℕ) z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) Λ ∧
        ∀ᶠ j : ℕ in atTop,
          ¬ IsInterpolatingSeq φ 2 ((fun z ↦ ((1 + 1 / (j + 1 : ℝ) : ℝ) : ℂ) • z) '' Λ) := by
  sorry

end SD
