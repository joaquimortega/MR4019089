/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Frame
public import StrictDensity.Abstract.WeakSets

/-!
# Weak limits of Fekete points

Theorem 7.6: in a uniformly localizable space there is a set which is interpolating from `ℓ¹` to
`V^∞` and sampling from `V¹` to `ℓ^∞` with constant `1`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Fekete points of a finite-dimensional space of continuous functions that vanish at infinity:
Lagrange functions bounded by `1`. -/
theorem exists_fekete {P : Submodule ℂ (E → ℂ)} [FiniteDimensional ℂ P]
    (hc : ∀ f ∈ P, Continuous f) (h0 : ∀ f ∈ P, Tendsto f (cocompact E) (𝓝 0)) :
    ∃ (s : Finset E) (l : E → E → ℂ), (∀ a ∈ s, l a ∈ P) ∧ (∀ a ∈ s, ∀ x, ‖l a x‖ ≤ 1) ∧
      (open scoped Classical in ∀ a ∈ s, ∀ b ∈ s, l a b = if a = b then 1 else 0) ∧
      ∀ f ∈ P, ∀ x, f x = ∑ a ∈ s, f a * l a x := by
  sorry

/-- **Theorem 7.6.** -/
theorem IsLocFrame.exists_fekete_set {Γ : Set E} {Θ : E → ℝ≥0∞} {F G : Γ → E → ℂ}
    {K : E → E → ℂ} (h : IsLocFrame Γ Θ F G K) (hu : IsUniformlyLocalized F) :
    ∃ (Λ : Set E) (l : Λ → E → ℂ), IsSeparated Λ ∧ (∀ a, l a ∈ rangeSpace F ∞) ∧
      (∀ a, eLpNorm (l a) ∞ volume = 1) ∧
      (open scoped Classical in ∀ a b : Λ, l a b = if a = b then 1 else 0) ∧
      ∀ f ∈ rangeSpace F 1, eLpNorm f ∞ volume ≤ ∑' a : Λ, ‖f a‖ₑ := by
  sorry

end SD
