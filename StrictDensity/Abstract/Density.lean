/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Amalgam

/-!
# Comparison of a trace with a number of points

The abstract form of the density theorem of Section 2.3 (Theorem 2.1, quoted in the paper from
Führ, Gröchenig, Haimi, Klotz and Romero). It replaces spectral estimates of concentration
operators by the localization of the dual system.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

universe u

/-- For a localized reproducing kernel `K` and a localized matrix `B`, the sum over the points of a
ball of the diagonal of the matrix `B K` and the integral over the ball of the diagonal of the
kernel `∑ K(z, y_i) B_ij K(y_j, z)` differ by `o(r^d)`, uniformly in the centre of the ball. -/
theorem exists_trace_sub_le {Θ W : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (hW : amalgamNorm W < ∞)
    (N : ℕ) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ K : E → E → ℂ, (Continuous fun q : E × E ↦ K q.1 q.2) →
      (∀ x z, ‖K x z‖ₑ ≤ Θ (x - z)) → (∀ x y, ∫ z, K x z * K z y = K x y) →
      ∀ {J : Type u} (y : J → E), IsRelSep N y → ∀ B : J → J → ℂ,
      (∀ i j, ‖B i j‖ₑ ≤ W (y i - y j)) → ∀ (a : E) (r : ℝ), 1 ≤ r →
        ‖(∑' i : y ⁻¹' ball a r, ∑' j, B i j * K (y j) (y i)) -
            ∫ z in ball a r, ∑' q : J × J, K z (y q.1) * B q.1 q.2 * K (y q.2) z‖ ≤
          ε r * r ^ Module.finrank ℝ E := by
  sorry

end SD
