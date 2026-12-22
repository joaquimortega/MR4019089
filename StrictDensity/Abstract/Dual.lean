/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Sjostrand

/-!
# Localized dual systems

The pseudo-inverse of the Gram matrix of a localized frame is localized, and so is the inverse of
the Gram matrix of a localized Riesz sequence.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

universe u v

/-- A localized frame `k` of a Hilbert space has a localized pseudo-inverse `B` of its Gram matrix:
`⟪h, f⟫ = ∑_i ∑_j ⟪h, k_i⟫ B_ij ⟪k_j, f⟫`. The product of `B` with the Gram matrix is an orthogonal
projection, so its diagonal is bounded by `1`. The envelope of `B` depends only on the data. -/
theorem exists_localized_pseudoinverse {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {J : Type u} (y : J → E), IsRelSep N y →
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (k : J → H),
      (∀ i j, ‖inner ℂ (k i) (k j)‖ₑ ≤ Θ (y i - y j)) →
      (∀ f : H, ENNReal.ofReal (a * ‖f‖ ^ 2) ≤ ∑' j, ‖inner ℂ (k j) f‖ₑ ^ 2) →
      ∃ B : J → J → ℂ, (∀ i j, ‖B i j‖ₑ ≤ W (y i - y j)) ∧ (∀ i j, B j i = conj (B i j)) ∧
        (∀ i, ‖∑' l, B i l * inner ℂ (k l) (k i)‖ ≤ 1) ∧
        (∀ h f : H, Summable (fun q : J × J ↦ inner ℂ h (k q.1) * B q.1 q.2 * inner ℂ (k q.2) f)) ∧
        ∀ h f : H, inner ℂ h f =
          ∑' q : J × J, inner ℂ h (k q.1) * B q.1 q.2 * inner ℂ (k q.2) f := by
  sorry

/-- A localized Riesz sequence has a Gram matrix with a localized inverse. -/
theorem exists_localized_inverse {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {J : Type u} (y : J → E), IsRelSep N y →
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (k : J → H),
      (∀ i j, ‖inner ℂ (k i) (k j)‖ₑ ≤ Θ (y i - y j)) →
      (∀ c : J →₀ ℂ, a * ∑ j ∈ c.support, ‖c j‖ ^ 2 ≤ ‖∑ j ∈ c.support, c j • k j‖ ^ 2) →
      ∃ B : J → J → ℂ, (∀ i j, ‖B i j‖ₑ ≤ W (y i - y j)) ∧ (∀ i j, B j i = conj (B i j)) ∧
        open scoped Classical in
        ∀ i j, ∑' l, inner ℂ (k i) (k l) * B l j = if i = j then 1 else 0 := by
  sorry

end SD
