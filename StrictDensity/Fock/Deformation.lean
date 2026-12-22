/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits

/-!
# Stability under Lipschitz deformations

Theorem 1.4, with the compatibility hypothesis between the weight and the deformation that is
missing in the paper, and two cases in which it holds.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)} {τ : ℕ → Cn n → Cn n}

/-- **Theorem 1.4 (a)**, corrected. -/
theorem eventually_isSamplingSeq_deformation (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hτ : IsLipschitzDeformation τ Λ) (hc : IsCompatibleDeformation φ τ Λ)
    (hΛ : p = ∞ → IsRelativelySeparated Λ) (h : IsSamplingSeq φ p Λ) :
    ∀ᶠ j in atTop, IsSamplingSeq φ p (τ j '' Λ) := by
  sorry

/-- **Theorem 1.4 (b)**, corrected. -/
theorem eventually_isInterpolatingSeq_deformation (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hτ : IsLipschitzDeformation τ Λ) (hc : IsCompatibleDeformation φ τ Λ)
    (h : IsInterpolatingSeq φ p Λ) : ∀ᶠ j in atTop, IsInterpolatingSeq φ p (τ j '' Λ) := by
  sorry

/-- A deformation with uniformly small displacements is compatible with every weight. -/
theorem isCompatibleDeformation_of_displacement (hφ : IsWeight m M φ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ a ∈ Λ, ‖τ j a - a‖ ≤ ε) :
    IsCompatibleDeformation φ τ Λ := by
  sorry

/-- Dilations are Lipschitz deformations. -/
theorem isLipschitzDeformation_dilation {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1))
    (Λ : Set (Cn n)) : IsLipschitzDeformation (fun j z ↦ (t j : ℂ) • z) Λ := by
  sorry

/-- Dilations are compatible with the `2`-homogeneous weights. -/
theorem isCompatibleDeformation_dilation (hφ : IsWeight m M φ)
    (hom : ∀ (s : ℝ) (z : Cn n), 0 < s → φ ((s : ℂ) • z) = s ^ 2 * φ z) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 1)) (Λ : Set (Cn n)) :
    IsCompatibleDeformation φ (fun j z ↦ (t j : ℂ) • z) Λ := by
  sorry

end SD
