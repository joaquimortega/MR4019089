/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Kernel
public import FockHypersurfaces.Twisted

/-!
# Size of the reproducing kernel

The bounds (10) of the diagonal and the off-diagonal decay (11), with constants that depend only on
`n`, `m` and `M`, and an approximate reproducing formula for functions of moderate growth.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-- Formulas (10) and (11). -/
theorem exists_kernel_bounds (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ →
      (∀ z, c ≤ (fockKernel φ z z).re * Real.exp (-2 * φ z)) ∧
      ∀ z w, ‖fockKernel φ z w‖ * Real.exp (-φ z - φ w) ≤ C * Real.exp (-c * ‖z - w‖) := by
  sorry

/-- The reproducing formula on a ball of radius `R` has an error `O(e^{-cR})`. -/
theorem exists_approx_reproducing (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ (w : Cn n) (R S : ℝ), 2 ≤ R →
      (∀ z ∈ ball w R, ‖f z‖ * Real.exp (-φ z) ≤ S) →
        ‖f w - ∫ z in ball w R, f z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ)‖ *
          Real.exp (-φ w) ≤ C * S * Real.exp (-c * R) := by
  sorry

/-- The kernel reproduces the functions of `A^p_φ` for all `p`. -/
theorem MemFock.reproduces {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : Cn n → ℂ} (hf : MemFock φ p f) (w : Cn n) :
    f w = ∫ z, f z * conj (fockKernel φ z w) * (Real.exp (-2 * φ z) : ℂ) := by
  sorry

/-- `A^p_φ ⊆ A^q_φ` for `p ≤ q`. -/
theorem MemFock.mono {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) {f : Cn n → ℂ} (hf : MemFock φ p f) : MemFock φ q f := by
  sorry

end SD
