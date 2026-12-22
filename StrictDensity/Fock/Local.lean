/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Amalgam
public import FockHypersurfaces.Gauge
public import FockHypersurfaces.Kernel

/-!
# Local estimates of weighted holomorphic functions

The sub-mean value property (Lemma 3.1), the pluriharmonic gauge of a weight on all balls around a
point, equicontinuity of `|f| e^{-φ}`, and the Bessel bounds of Corollary 3.2.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-- A weight is a uniform limit of smooth weights with the same bounds. -/
theorem exists_smooth_weight {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ψ : Cn n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ IsWeight m M ψ ∧
      (∀ z v, levi ψ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)) ∧ ∀ z, |ψ z - φ z| ≤ δ := by
  sorry

/-- **Lemma 3.1**, formula (14): the weighted sub-mean value property. -/
theorem exists_submean (n : ℕ) (M : ℝ) {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ (f : Cn n → ℂ) (z : Cn n),
      DifferentiableOn ℂ f (ball z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          C * ∫⁻ w in ball z r, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p := by
  sorry

/-- Up to the real part of an entire function, a weight is bounded on each ball around `z₀` by a
constant that depends only on the radius and on the upper bound of `√-1 ∂∂̄φ`. -/
theorem exists_global_gauge (n : ℕ) (M : ℝ) :
    ∃ C : ℝ → ℝ, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ z₀ : Cn n,
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
        ∀ R : ℝ, ∀ z ∈ ball (0 : Cn n) R, |φ (z₀ + z) - (H z).re| ≤ C R := by
  sorry

/-- A weight minus a pluriharmonic function has, where it is bounded, a modulus of continuity that
depends only on the bounds. -/
theorem exists_modulus (n : ℕ) (M C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ H : Cn n → ℂ,
      Differentiable ℂ H → ∀ z₀ : Cn n, (∀ z ∈ ball z₀ 2, |φ z - (H z).re| ≤ C) →
        ∀ z ∈ ball z₀ 1, ∀ w ∈ ball z₀ 1, dist z w ≤ δ →
          |(φ z - (H z).re) - (φ w - (H w).re)| ≤ ε := by
  sorry

/-- Equicontinuity of `|f| e^{-φ}`. It takes the place of the gradient estimate (15). -/
theorem exists_abs_sub_le (n : ℕ) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ z w : Cn n, dist z w ≤ δ →
        ENNReal.ofReal |‖f z‖ * Real.exp (-φ z) - ‖f w‖ * Real.exp (-φ w)| ≤
          ENNReal.ofReal ε * ∫⁻ x in ball z 1, ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) := by
  sorry

/-- Near a zero, `|f| e^{-φ}` is at most a constant times the distance to the zero. -/
theorem exists_le_mul_dist (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ f : Cn n → ℂ,
      Differentiable ℂ f → ∀ S : ℝ, (∀ z, ‖f z‖ * Real.exp (-φ z) ≤ S) → ∀ z w : Cn n,
        f w = 0 → ‖f z‖ * Real.exp (-φ z) ≤ C * dist z w * S := by
  sorry

/-- The norm of `A^p_φ` is the `L^p` norm of `f e^{-φ}`, also for `p = ∞`. -/
theorem fockNorm_eq_eLpNorm {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ} (hf : Continuous f)
    (p : ℝ≥0∞) :
    fockNorm φ p f = eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  sorry

theorem seqNorm_eq_lpNorm (φ : Cn n → ℝ) (p : ℝ≥0∞) (Λ : Set (Cn n)) (a : Cn n → ℂ) :
    seqNorm φ p Λ a = lpNorm p fun x : Λ ↦ a x * (Real.exp (-φ x) : ℂ) := by
  sorry

/-- **Corollary 3.2**: the local Bessel bound. -/
theorem exists_bessel (n : ℕ) (M : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (m : ℝ) (φ : Cn n → ℝ), IsWeight m M φ → ∀ (Λ : Set (Cn n)) (N : ℕ),
      (∀ x, (Λ ∩ ball x 1).encard ≤ N) → ∀ f : Cn n → ℂ, DifferentiableOn ℂ f (thickening 1 Λ) →
        (∑' a : Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p) ^ (1 / p) ≤
          C * N * (∫⁻ w in thickening 1 Λ,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p) ^ (1 / p) := by
  sorry

/-- The constant of interpolation: the interpolating function can be chosen with a norm controlled
by the norm of the data (p. 2 of the paper). -/
theorem exists_interpolation_constant {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set (Cn n)} (h : IsInterpolatingSeq φ p Λ) :
    ∃ C : ℝ≥0, ∀ a : Cn n → ℂ, seqNorm φ p Λ a < ∞ →
      ∃ f, MemFock φ p f ∧ fockNorm φ p f ≤ C * seqNorm φ p Λ a ∧ ∀ x ∈ Λ, f x = a x := by
  sorry

/-- **Corollary 3.3**: interpolating sets are separated. -/
theorem isSeparated_of_isInterpolatingSeq {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set (Cn n)} (h : IsInterpolatingSeq φ p Λ) :
    IsSeparated Λ := by
  sorry

end SD
