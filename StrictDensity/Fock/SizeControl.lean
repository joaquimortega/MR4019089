/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Kernel

/-!
# Size control of the weights

Lemma 2.4 and Proposition 2.6: after a change of gauge a weight grows at most like
`|z|² log |z|`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-- **Lemma 2.4**, for `θ = √-1 ∂∂̄φ`: the equation `√-1 ∂∂̄u = θ` has a solution
`u = φ - Re H` with
`|u(z)| ≤ C M (1 + |z|)² log (2 + |z|)`; the constant `C` depends only on `n`. -/
theorem exists_gauge_growth (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m M : ℝ) (φ : Cn n → ℝ), 0 ≤ M → IsWeight m M φ →
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
        ∀ z, |φ z - (H z).re| ≤ C * M * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖) := by
  sorry

/-- The densities do not depend on the gauge. -/
theorem density_gauge {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) (Λ : Set (Cn n)) :
    upperDensity (fun z ↦ φ z + (H z).re) Λ = upperDensity φ Λ ∧
      lowerDensity (fun z ↦ φ z + (H z).re) Λ = lowerDensity φ Λ := by
  sorry

end SD
