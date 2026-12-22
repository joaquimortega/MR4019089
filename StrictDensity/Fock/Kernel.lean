/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Local

/-!
# The reproducing kernel of `A²_φ`

Existence, uniqueness, symmetry, holomorphy, the extremal property of the diagonal, and the
behaviour under translations and multiplication by `e^H` (formula (20) of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

theorem exists_isReproducingKernel {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    ∃ K, IsReproducingKernel φ K := by
  sorry

theorem IsReproducingKernel.eq {φ : Cn n → ℝ} (hφ : Continuous φ) {K K' : Cn n → Cn n → ℂ}
    (h : IsReproducingKernel φ K) (h' : IsReproducingKernel φ K') : K = K' := by
  sorry

theorem isReproducingKernel_fockKernel {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    IsReproducingKernel φ (fockKernel φ) := by
  sorry

section

variable {m M : ℝ} {φ : Cn n → ℝ}

theorem fockKernel_conj (hφ : IsWeight m M φ) (z w : Cn n) :
    fockKernel φ w z = conj (fockKernel φ z w) := by
  sorry

theorem differentiable_fockKernel (hφ : IsWeight m M φ) (w : Cn n) :
    Differentiable ℂ fun z ↦ fockKernel φ z w := by
  sorry

theorem continuous_fockKernel (hφ : IsWeight m M φ) :
    Continuous fun q : Cn n × Cn n ↦ fockKernel φ q.1 q.2 := by
  sorry

/-- `K(z, z) = ‖K_z‖²`. -/
theorem fockKernel_self (hφ : IsWeight m M φ) (z : Cn n) :
    fockKernel φ z z = ((∫ w, ‖fockKernel φ w z‖ ^ 2 * Real.exp (-2 * φ w) : ℝ) : ℂ) := by
  sorry

/-- The extremal property of the diagonal. -/
theorem sq_norm_le_fockKernel (hφ : IsWeight m M φ) {f : Cn n → ℂ} (hf : MemFock φ 2 f)
    (z : Cn n) :
    ‖f z‖ ^ 2 ≤ (fockKernel φ z z).re * ∫ w, ‖f w‖ ^ 2 * Real.exp (-2 * φ w) := by
  sorry

/-- Translation and change of gauge of a weight. -/
theorem IsWeight_translate (hφ : IsWeight m M φ) (ζ : Cn n) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) : IsWeight m M fun z ↦ φ (z - ζ) + (H z).re := by
  sorry

/-- Formula (20): the kernel of a translated weight. -/
theorem fockKernel_translate (hφ : IsWeight m M φ) (ζ : Cn n) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) (z w : Cn n) :
    fockKernel (fun x ↦ φ (x - ζ) + (H x).re) z w =
      cexp (H z) * conj (cexp (H w)) * fockKernel φ (z - ζ) (w - ζ) := by
  sorry

theorem norm_normKernel_translate (hφ : IsWeight m M φ) (ζ : Cn n) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) (z w : Cn n) :
    ‖normKernel (fun x ↦ φ (x - ζ) + (H x).re) z w‖ = ‖normKernel φ (z - ζ) (w - ζ)‖ := by
  sorry

/-- A multiple of a weight is a weight. -/
theorem IsWeight_const_mul (hφ : IsWeight m M φ) {t : ℝ} (ht : 0 < t) :
    IsWeight (t * m) (t * M) fun z ↦ t * φ z := by
  sorry

theorem IsWeight_mono (hφ : IsWeight m M φ) {m' M' : ℝ} (hm' : 0 < m') (hm : m' ≤ m)
    (hM : M ≤ M') : IsWeight m' M' φ := by
  sorry

/-- Multiplication by `e^H` and translation preserve sampling sets. -/
theorem isSamplingSeq_translate_iff (ζ : Cn n) {H : Cn n → ℂ} (hH : Differentiable ℂ H)
    (φ : Cn n → ℝ) (p : ℝ≥0∞) (Λ : Set (Cn n)) :
    IsSamplingSeq (fun x ↦ φ (x - ζ) + (H x).re) p ((fun a ↦ a + ζ) '' Λ) ↔
      IsSamplingSeq φ p Λ := by
  sorry

/-- Multiplication by `e^H` and translation preserve interpolating sets. -/
theorem isInterpolatingSeq_translate_iff (ζ : Cn n) {H : Cn n → ℂ} (hH : Differentiable ℂ H)
    (φ : Cn n → ℝ) (p : ℝ≥0∞) (Λ : Set (Cn n)) :
    IsInterpolatingSeq (fun x ↦ φ (x - ζ) + (H x).re) p ((fun a ↦ a + ζ) '' Λ) ↔
      IsInterpolatingSeq φ p Λ := by
  sorry

end

end SD
