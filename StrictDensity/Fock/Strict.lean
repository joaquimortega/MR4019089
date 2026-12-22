/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits

/-!
# Strict density inequalities

Theorem 1.2 and Corollary 1.3. The proof in the paper dilates the set, which is not justified for
weights that are not homogeneous. Here the set does not move: sampling and interpolation are
stable under dilations of the *weight*, which allows one to remove a relatively dense set of points
from a sampling set, and to add one to an interpolating set.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-- Sampling is stable under small dilations of the weight. -/
theorem eventually_isSamplingSeq_const_mul (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ)
    (h : IsSamplingSeq φ ∞ Λ) : ∀ᶠ t : ℝ in 𝓝 1, IsSamplingSeq (fun z ↦ t * φ z) ∞ Λ := by
  sorry

/-- Interpolation is stable under small dilations of the weight. -/
theorem eventually_isInterpolatingSeq_const_mul (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ ∞ Λ) :
    ∀ᶠ t : ℝ in 𝓝 1, IsInterpolatingSeq (fun z ↦ t * φ z) ∞ Λ := by
  sorry

/-- A sampling set remains sampling after removing a sufficiently sparse set of points. -/
theorem exists_isSamplingSeq_diff [NeZero n] (hφ : IsWeight m M φ)
    (hΛ : IsRelativelySeparated Λ) (h : IsSamplingSeq φ ∞ Λ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Λ' ⊆ Λ, (∀ a ∈ Λ', ∀ b ∈ Λ', a ≠ b → R ≤ dist a b) →
      IsSamplingSeq φ ∞ (Λ \ Λ') := by
  sorry

/-- An interpolating set remains interpolating after adding a suitable relatively dense set. -/
theorem exists_isInterpolatingSeq_union [NeZero n] (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ ∞ Λ) :
    ∃ Λ' : Set (Cn n), Disjoint Λ Λ' ∧ IsRelativelyDense Λ' ∧ IsInterpolatingSeq φ ∞ (Λ ∪ Λ') := by
  sorry

/-- A relatively dense set of new points increases both densities. -/
theorem exists_add_le_density [NeZero n] (hφ : IsWeight m M φ) {Λ' : Set (Cn n)}
    (hd : Disjoint Λ Λ') (hΛ' : IsRelativelyDense Λ') :
    ∃ c : ℝ≥0, 0 < c ∧ lowerDensity φ Λ + c ≤ lowerDensity φ (Λ ∪ Λ') ∧
      upperDensity φ Λ + c ≤ upperDensity φ (Λ ∪ Λ') := by
  sorry

/-- **Theorem 1.2 (a).** -/
theorem one_lt_lowerDensity [NeZero n] (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsSamplingSeq φ p Λ) : 1 < lowerDensity φ Λ := by
  sorry

/-- **Theorem 1.2 (b).** -/
theorem upperDensity_lt_one [NeZero n] (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsInterpolatingSeq φ p Λ) : upperDensity φ Λ < 1 := by
  sorry

/-- **Corollary 1.3**, first part. -/
theorem not_isSamplingSeq_and_isInterpolatingSeq [NeZero n] (hφ : IsWeight m M φ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) : ¬ (IsSamplingSeq φ p Λ ∧ IsInterpolatingSeq φ q Λ) := by
  sorry

/-- **Corollary 1.3**, second part. -/
theorem not_isRieszBasisOfKernels [NeZero n] (hφ : IsWeight m M φ) (a : Λ → ℂ) :
    ¬ IsRieszBasisOfKernels φ Λ a := by
  sorry

end SD
