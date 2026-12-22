/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Defs

/-!
# Weak convergence of sets

Compactness of weak convergence, and the comparison of Lipschitz deformations with weak limits of
translates (Sections 3.4 and 3.5, Lemma 3.5).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every sequence of sets has a weakly convergent subsequence, with a closed limit. -/
theorem exists_subseq_weakConv (Λ : ℕ → Set E) :
    ∃ (k : ℕ → ℕ) (Γ : Set E), StrictMono k ∧ IsClosed Γ ∧ WeakConv (fun j ↦ Λ (k j)) Γ := by
  sorry

theorem WeakConv.subseq {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {k : ℕ → ℕ}
    (hk : StrictMono k) : WeakConv (fun j ↦ Λ (k j)) Γ := by
  sorry

/-- A point of the limit is a limit of points of the sets. -/
theorem WeakConv.exists_tendsto {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {a : E}
    (ha : a ∈ Γ) : ∃ x : ℕ → E, (∀ᶠ j in atTop, x j ∈ Λ j) ∧ Tendsto x atTop (𝓝 a) := by
  sorry

/-- A limit of points of the sets is in the closure of the limit. -/
theorem WeakConv.mem_closure {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {x : ℕ → E}
    (hx : ∃ᶠ j in atTop, x j ∈ Λ j) {a : E} (ha : Tendsto x atTop (𝓝 a)) : a ∈ closure Γ := by
  sorry

/-- Weak convergence is preserved by convergent translations. -/
theorem WeakConv.add_tendsto {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {v : ℕ → E} {v₀ : E}
    (hv : Tendsto v atTop (𝓝 v₀)) :
    WeakConv (fun j ↦ (fun a ↦ a + v j) '' Λ j) ((fun a ↦ a + v₀) '' Γ) := by
  sorry

/-- The bound of the relative separation passes to weak limits. -/
theorem WeakConv.encard_le {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {N : ℕ}
    (hN : ∀ j x, (Λ j ∩ ball x 1).encard ≤ N) (x : E) : (Γ ∩ ball x 1).encard ≤ N := by
  sorry

/-- The separation passes to weak limits. -/
theorem WeakConv.le_dist {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {δ : ℝ}
    (hδ : ∀ j, ∀ a ∈ Λ j, ∀ b ∈ Λ j, a ≠ b → δ ≤ dist a b) :
    ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b := by
  sorry

theorem IsRelativelySeparated.isClosed {Λ : Set E} (h : IsRelativelySeparated Λ) : IsClosed Λ := by
  sorry

theorem IsSeparated.isRelativelySeparated {Λ : Set E} (h : IsSeparated Λ) :
    IsRelativelySeparated Λ := by
  sorry

/-- Every set contains a separated subset which is a net of it. -/
theorem exists_separated_net (Λ : Set E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Λ' ⊆ Λ, (∀ a ∈ Λ', ∀ b ∈ Λ', a ≠ b → δ ≤ dist a b) ∧ ∀ a ∈ Λ, ∃ b ∈ Λ', dist a b < δ := by
  sorry

namespace IsLipschitzDeformation

variable {τ : ℕ → E → E} {Λ : Set E}

/-- A deformation of a separated set is uniformly separated. -/
theorem exists_le_dist (h : IsLipschitzDeformation τ Λ) (hΛ : IsSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist (τ j a) (τ j b) := by
  sorry

/-- A deformation of a relatively separated set is uniformly relatively separated. -/
theorem exists_encard_le (h : IsLipschitzDeformation τ Λ) (hΛ : IsRelativelySeparated Λ) :
    ∃ N : ℕ, ∀ᶠ j in atTop, ∀ x, ((fun a ↦ τ j a) '' Λ ∩ ball x 1).encard ≤ N := by
  sorry

/-- A deformation of a relatively dense set is uniformly relatively dense. -/
theorem exists_dist_lt (h : IsLipschitzDeformation τ Λ) (hΛ : IsRelativelyDense Λ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ x, ∃ a ∈ Λ, dist x (τ j a) < R := by
  sorry

/-- The main step of **Lemma 3.5**: the translates of `τ_j(Λ)` by `τ_j(a_j)` and of `Λ` by `a_j`
have the same weak limits. -/
theorem weakConv_iff (h : IsLipschitzDeformation τ Λ) {k : ℕ → ℕ} (hk : StrictMono k) {a : ℕ → E}
    (ha : ∀ j, a j ∈ Λ) {Γ : Set E} :
    WeakConv (fun j ↦ (fun b ↦ τ (k j) b - τ (k j) (a j)) '' Λ) Γ ↔
      WeakConv (fun j ↦ (fun b ↦ b - a j) '' Λ) Γ := by
  sorry

/-- **Lemma 3.5 (i).** -/
theorem isWeakLimitSet (h : IsLipschitzDeformation τ Λ) {a : ℕ → E} (ha : ∀ j, a j ∈ Λ)
    {Γ : Set E} (hΓ : WeakConv (fun j ↦ (fun b ↦ τ j b - τ j (a j)) '' Λ) Γ) :
    IsWeakLimitSet Λ Γ := by
  sorry

/-- **Lemma 3.5 (ii).** -/
theorem isWeakLimitSet_of_isRelativelyDense (h : IsLipschitzDeformation τ Λ)
    (hΛ : IsRelativelyDense Λ) {x : ℕ → E} {Γ : Set E}
    (hΓ : WeakConv (fun j ↦ (fun b ↦ τ j b - x j) '' Λ) Γ) : IsWeakLimitSet Λ Γ := by
  sorry

end IsLipschitzDeformation

end SD
