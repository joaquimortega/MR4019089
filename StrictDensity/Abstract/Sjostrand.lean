/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Amalgam

/-!
# Sjöstrand's form of Wiener's lemma

A localized matrix which is bounded below on `ℓ^p` for one `p` satisfies a pointwise estimate with
an envelope that depends only on the data; hence it is bounded below on `ℓ^q` for all `q`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

universe u v

/-- **Sjöstrand's Wiener lemma**, pointwise form. If the matrix `A` has the envelope `Θ` and is
bounded below by `1 / K` on the finitely supported sequences of `ℓ^p`, then every bounded sequence
`c` satisfies `|c_j| ≤ ∑_i W(x_i - y_j) |(A c)_i|`. The envelope `W` depends only on `Θ`, on the
bound `N` of the relative separation and on `K`. -/
theorem exists_envelope_of_boundedBelow {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ)
    (K : ℝ≥0) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {I : Type u} {J : Type v} (x : I → E) (y : J → E),
      IsRelSep N x → IsRelSep N y → ∀ A : I → J → ℂ, (∀ i j, ‖A i j‖ₑ ≤ Θ (x i - y j)) →
      ∀ p : ℝ≥0∞, 1 ≤ p →
      (∀ c : J → ℂ, (Function.support c).Finite →
        lpNorm p c ≤ K * lpNorm p fun i ↦ ∑' j, A i j * c j) →
      ∀ c : J → ℂ, lpNorm ∞ c < ∞ →
        ∀ j, ‖c j‖ₑ ≤ ∑' i, W (x i - y j) * ‖∑' j', A i j' * c j'‖ₑ := by
  sorry

end SD
