/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.KernelDecay
public import StrictDensity.Abstract.Frame
public import StrictDensity.Abstract.Density
public import StrictDensity.Abstract.WeakSets

/-!
# Weighted Fock spaces are localizable

Proposition 7.7, the universality of sampling and interpolating sets (Theorem 3.4), the non-strict
density conditions (Theorem 2.1) and Corollary 2.3.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-- **Proposition 7.7.** `V²_φ` is a uniformly localizable reproducing kernel Hilbert space, and its
range spaces are the spaces `V^p_φ = {g e^{-φ} : g ∈ A^p_φ}`. -/
theorem exists_isLocalizedFrame (hφ : IsWeight m M φ) :
    ∃ (Γ : Set (Cn n)) (Θ : Cn n → ℝ≥0∞) (F : Γ → Cn n → ℂ),
      IsLocalizedFrame (fockSubmodule φ) Γ Θ F ∧ IsUniformlyLocalized F ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        rangeSpace F p = {f | ∃ g, MemFock φ p g ∧ f = fun z ↦ g z * (Real.exp (-φ z) : ℂ)} := by
  sorry

/-- A sampling set for `A^p_φ`, `p < ∞`, is relatively separated. -/
theorem isRelativelySeparated_of_isSamplingSeq (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (h : IsSamplingSeq φ p Λ) : IsRelativelySeparated Λ := by
  sorry

/-- **Theorem 3.4 (a).** For `p = ∞` the set has to be relatively separated: `Λ = ℂⁿ` is a sampling
set for `A^∞_φ` only. -/
theorem isSamplingSeq_of_isSamplingSeq (hφ : IsWeight m M φ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hΛ : p = ∞ → IsRelativelySeparated Λ) (h : IsSamplingSeq φ p Λ) :
    IsSamplingSeq φ q Λ := by
  sorry

/-- **Theorem 3.4 (b).** -/
theorem isInterpolatingSeq_of_isInterpolatingSeq (hφ : IsWeight m M φ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (h : IsInterpolatingSeq φ p Λ) : IsInterpolatingSeq φ q Λ := by
  sorry

/-- For `p = ∞` a set that contains a sampling set is a sampling set. -/
theorem isSamplingSeq_top_of_subset (hφ : IsWeight m M φ) {Λ' : Set (Cn n)}
    (h : IsSamplingSeq φ ∞ Λ') (hΛ : Λ' ⊆ Λ) : IsSamplingSeq φ ∞ Λ := by
  sorry

/-- For `p = ∞` a sampling set contains a separated sampling set. -/
theorem exists_separated_isSamplingSeq_subset (hφ : IsWeight m M φ) (h : IsSamplingSeq φ ∞ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ IsSamplingSeq φ ∞ Λ' := by
  sorry

/-- Sampling sets satisfy a pointwise inequality with an envelope. -/
theorem exists_envelope_of_isSamplingSeq (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ)
    (h : IsSamplingSeq φ ∞ Λ) :
    ∃ W : Cn n → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ f, MemFock φ ∞ f → ∀ z,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
        ∑' a : Λ, W (a - z) * ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) := by
  sorry

/-- The pointwise inequality implies sampling for all exponents. -/
theorem isSamplingSeq_of_envelope (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ)
    {W : Cn n → ℝ≥0∞} (hW : amalgamNorm W < ∞)
    (h : ∀ f, MemFock φ ∞ f → ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
      ∑' a : Λ, W (a - z) * ENNReal.ofReal (‖f a‖ * Real.exp (-φ a))) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSamplingSeq φ p Λ := by
  sorry

/-- The Gram matrix of an interpolating set has a localized inverse. -/
theorem exists_gram_inverse_of_isInterpolatingSeq (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ ∞ Λ) :
    ∃ (W : Cn n → ℝ≥0∞) (B : Λ → Λ → ℂ), amalgamNorm W < ∞ ∧ (∀ a b, ‖B a b‖ₑ ≤ W (a - b)) ∧
      open scoped Classical in
        (∀ a b : Λ, ∑' x : Λ, B a x * normKernel φ x b = if a = b then 1 else 0) ∧
          ∀ a b : Λ, ∑' x : Λ, normKernel φ a x * B x b = if a = b then 1 else 0 := by
  sorry

/-- If the finitely supported sequences satisfy `a ‖c‖² ≤ ⟨G c, c⟩` for the Gram matrix `G` of a
relatively separated set, the set is interpolating. -/
theorem isInterpolatingSeq_of_gram (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ) {a : ℝ}
    (ha : 0 < a)
    (h : ∀ c : Λ →₀ ℂ, a * ∑ x ∈ c.support, ‖c x‖ ^ 2 ≤
      (∑ x ∈ c.support, ∑ y ∈ c.support, conj (c x) * normKernel φ x y * c y).re)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsInterpolatingSeq φ p Λ := by
  sorry

/-- Interpolating sets have localized Lagrange functions. -/
theorem exists_lagrange_of_isInterpolatingSeq (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ ∞ Λ) :
    ∃ (W : Cn n → ℝ≥0∞) (l : Λ → Cn n → ℂ), amalgamNorm W < ∞ ∧ (∀ a, MemFock φ 1 (l a)) ∧
      (∀ a z, ENNReal.ofReal (‖l a z‖ * Real.exp (-φ z)) ≤ W (z - a)) ∧
      open scoped Classical in
        ∀ a b : Λ, l a b = if a = b then (Real.exp (φ a) : ℂ) else 0 := by
  sorry

/-- Localized Lagrange functions solve the interpolation problem. -/
theorem isInterpolatingSeq_of_lagrange (hφ : IsWeight m M φ) (hΛ : IsRelativelySeparated Λ)
    {W : Cn n → ℝ≥0∞} (hW : amalgamNorm W < ∞) {l : Λ → Cn n → ℂ}
    (hl : ∀ a, Differentiable ℂ (l a))
    (hlW : ∀ a z, ENNReal.ofReal (‖l a z‖ * Real.exp (-φ z)) ≤ W (z - a))
    (hl1 : open scoped Classical in
      ∀ a b : Λ, l a b = if a = b then (Real.exp (φ a) : ℂ) else 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsInterpolatingSeq φ p Λ := by
  sorry

/-- The mass of a ball is comparable with its volume. -/
theorem exists_bergmanMass_bounds (n : ℕ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ (z : Cn n) (r : ℝ),
      c * volume (ball z r) ≤ bergmanMass φ z r ∧ bergmanMass φ z r ≤ C * volume (ball z r) := by
  sorry

/-- **Theorem 2.1 (a).** -/
theorem one_le_lowerDensity [NeZero n] (hφ : IsWeight m M φ) (h : IsSamplingSeq φ 2 Λ) :
    1 ≤ lowerDensity φ Λ := by
  sorry

/-- **Theorem 2.1 (b).** -/
theorem upperDensity_le_one [NeZero n] (hφ : IsWeight m M φ) (h : IsInterpolatingSeq φ 2 Λ) :
    upperDensity φ Λ ≤ 1 := by
  sorry

/-- **Corollary 2.3.** -/
theorem isRelativelyDense_of_isSamplingSeq (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsSamplingSeq φ p Λ) : IsRelativelyDense Λ := by
  sorry

end SD
