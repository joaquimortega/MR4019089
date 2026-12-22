/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Compactness
public import StrictDensity.Fock.Frame
public import StrictDensity.Abstract.WeakSets

/-!
# Sampling and interpolation under weak limits

Propositions 5.1 and 5.2, the characterization of sampling sets (Theorem 5.3) and Lemma 5.4. The
compactness arguments of Sections 5 and 6 are stated for sequences of weights and of sets, which
covers deformations of the set and of the weight.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ}

/-- **Proposition 5.1.** -/
theorem IsWeakLimit.isSamplingSeq {φ ψ : Cn n → ℝ} (hφ : IsWeight m M φ) {Λ Γ : Set (Cn n)}
    (hlim : IsWeakLimit φ Λ ψ Γ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsSamplingSeq φ p Λ) : IsSamplingSeq ψ p Γ := by
  sorry

/-- **Proposition 5.2.** -/
theorem IsWeakLimit.isInterpolatingSeq {φ ψ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {Λ Γ : Set (Cn n)} (hlim : IsWeakLimit φ Λ ψ Γ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsInterpolatingSeq φ p Λ) : IsInterpolatingSeq ψ p Γ := by
  sorry

/-- The compactness argument for sampling (proofs of Theorems 5.3 and 1.4 (a)): if no `Λ_j` is a
sampling set for `A^∞_{φ_j}`, some joint limit of translates is not a uniqueness set. -/
theorem exists_limit_not_uniqueness {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {Λ : ℕ → Set (Cn n)} (h : ∀ j, ¬ IsSamplingSeq (φ j) ∞ (Λ j)) :
    ∃ (k : ℕ → ℕ) (ζ : ℕ → Cn n) (H : ℕ → Cn n → ℂ) (ψ : Cn n → ℝ) (Γ : Set (Cn n)),
      StrictMono k ∧ (∀ j, Differentiable ℂ (H j)) ∧ IsWeight m M ψ ∧
      TendstoLocallyUniformly (fun j z ↦ φ (k j) (z - ζ j) + (H j z).re) ψ atTop ∧
      WeakConv (fun j ↦ (fun a ↦ a + ζ j) '' Λ (k j)) Γ ∧ ¬ IsUniquenessSet ψ Γ := by
  sorry

/-- **Theorem 5.3.** For `p < ∞` the set has to be relatively separated: `Λ = ℂⁿ`. -/
theorem isSamplingSeq_iff_forall_isWeakLimit {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {Λ : Set (Cn n)} {p : ℝ≥0∞} (hp : 1 ≤ p) (hΛ : p ≠ ∞ → IsRelativelySeparated Λ) :
    IsSamplingSeq φ p Λ ↔ ∀ ψ Γ, IsWeakLimit φ Λ ψ Γ → IsUniquenessSet ψ Γ := by
  sorry

/-- The compactness argument for interpolation (**Lemma 5.4**), for a sequence of weights. If the
sums `∑ c_λ e^{-φ_j(λ)} K_{φ_j,λ}`, `‖c‖_∞ = 1`, tend to `0` on `Λ_j`, then a joint limit `(Γ, ψ)`
of translates has a bounded sequence `c ≠ 0` such that `∑ c_γ e^{-ψ(γ)} K_{ψ,γ}` vanishes on `Γ`;
if they tend to `0` everywhere, the limit sum vanishes everywhere. -/
theorem exists_limit_dependent {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {Λ : ℕ → Set (Cn n)} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ j, ∀ a ∈ Λ j, ∀ b ∈ Λ j, a ≠ b → δ ≤ dist a b) {c : ∀ j, Λ j → ℂ}
    (hc : ∀ j, lpNorm ∞ (c j) = 1) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ j, ∀ z ∈ Λ j, ‖∑' a : Λ j, c j a * normKernel (φ j) z a‖ ≤ ε j) :
    ∃ (k : ℕ → ℕ) (a : ℕ → Cn n) (H : ℕ → Cn n → ℂ) (ψ : Cn n → ℝ) (Γ : Set (Cn n))
      (c' : Γ → ℂ), StrictMono k ∧ (∀ j, a j ∈ Λ (k j)) ∧ (∀ j, Differentiable ℂ (H j)) ∧
      IsWeight m M ψ ∧
      TendstoLocallyUniformly (fun j z ↦ φ (k j) (z + a j) + (H j z).re) ψ atTop ∧
      WeakConv (fun j ↦ (fun b ↦ b - a j) '' Λ (k j)) Γ ∧ IsSeparated Γ ∧
      lpNorm ∞ c' < ∞ ∧ c' ≠ 0 ∧ (∀ z ∈ Γ, ∑' b : Γ, c' b * normKernel ψ z b = 0) ∧
      ((∀ j z, ‖∑' b : Λ j, c j b * normKernel (φ j) z b‖ ≤ ε j) →
        ∀ z, ∑' b : Γ, c' b * normKernel ψ z b = 0) := by
  sorry

/-- For an interpolating set the kernels are independent over the bounded sequences, already on the
set itself. -/
theorem eq_zero_of_isInterpolatingSeq {ψ : Cn n → ℝ} (hψ : IsWeight m M ψ) {Γ : Set (Cn n)}
    (h : IsInterpolatingSeq ψ ∞ Γ) {c : Γ → ℂ} (hc : lpNorm ∞ c < ∞)
    (h0 : ∀ z ∈ Γ, ∑' b : Γ, c b * normKernel ψ z b = 0) : c = 0 := by
  sorry

/-- If the Gram matrix of a separated set is bounded below on the finitely supported bounded
sequences, the set is interpolating. -/
theorem isInterpolatingSeq_of_boundedBelow {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {Λ : Set (Cn n)} (hΛ : IsSeparated Λ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ c : Λ → ℂ, lpNorm ∞ c = 1 → ∃ z ∈ Λ, ε ≤ ‖∑' a : Λ, c a * normKernel φ z a‖) :
    IsInterpolatingSeq φ ∞ Λ := by
  sorry

end SD
