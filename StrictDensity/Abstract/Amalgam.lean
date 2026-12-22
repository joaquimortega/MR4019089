/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Defs

/-!
# Envelopes in the amalgam space `W(L^∞, L¹)`

Local suprema, sums over relatively separated families of points, convolutions of envelopes and
Schur's test (Section 3.2 of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

universe u v

/-- The local supremum `sup_{B₁(x)} Θ`. -/
def sup1 (Θ : E → ℝ≥0∞) (x : E) : ℝ≥0∞ := ⨆ y ∈ ball x 1, Θ y

/-- The points `y j` are relatively separated: at most `N` indices have their point in a given
ball of radius `1`. -/
def IsRelSep {J : Type*} (N : ℕ) (y : J → E) : Prop :=
  ∀ z : E, (y ⁻¹' ball z 1).encard ≤ N

/-- The norm of `ℓ^p` for sequences with values in `[0, ∞]`. -/
def lpE {ι : Type*} (p : ℝ≥0∞) (g : ι → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then ⨆ i, g i else (∑' i, g i ^ p.toReal) ^ (1 / p.toReal)

theorem lpNorm_eq_lpE {ι : Type*} (p : ℝ≥0∞) (c : ι → ℂ) :
    lpNorm p c = lpE p fun i ↦ ‖c i‖ₑ := by
  sorry

/-- The local supremum is Borel measurable, for any function `Θ`. -/
theorem measurable_sup1 (Θ : E → ℝ≥0∞) : Measurable (sup1 Θ) := by
  sorry

theorem le_sup1 (Θ : E → ℝ≥0∞) (x : E) : Θ x ≤ sup1 Θ x := by
  sorry

theorem amalgamNorm_eq (Θ : E → ℝ≥0∞) : amalgamNorm Θ = ∫⁻ x, sup1 Θ x := by
  sorry

theorem amalgamNorm_mono {Θ Θ' : E → ℝ≥0∞} (h : ∀ x, Θ x ≤ Θ' x) :
    amalgamNorm Θ ≤ amalgamNorm Θ' := by
  sorry

theorem amalgamNorm_add_le (Θ Θ' : E → ℝ≥0∞) :
    amalgamNorm (fun x ↦ Θ x + Θ' x) ≤ amalgamNorm Θ + amalgamNorm Θ' := by
  sorry

theorem amalgamNorm_const_mul (a : ℝ≥0∞) (Θ : E → ℝ≥0∞) :
    amalgamNorm (fun x ↦ a * Θ x) = a * amalgamNorm Θ := by
  sorry

theorem amalgamNorm_comp_neg (Θ : E → ℝ≥0∞) : amalgamNorm (fun x ↦ Θ (-x)) = amalgamNorm Θ := by
  sorry

variable (E) in
/-- Taking local suprema again changes the amalgam norm by a constant factor. -/
theorem exists_amalgamNorm_sup1_le :
    ∃ C : ℝ≥0, ∀ Θ : E → ℝ≥0∞, amalgamNorm (sup1 Θ) ≤ C * amalgamNorm Θ := by
  sorry

/-- Exponentials are envelopes. -/
theorem amalgamNorm_exp_lt_top (C : ℝ) {c : ℝ} (hc : 0 < c) :
    amalgamNorm (fun x : E ↦ ENNReal.ofReal (C * Real.exp (-c * ‖x‖))) < ∞ := by
  sorry

/-- An envelope is a bounded function. -/
theorem exists_forall_le_of_amalgamNorm_lt_top {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) :
    ∃ C : ℝ≥0, ∀ x, Θ x ≤ C := by
  sorry

/-- An envelope has finite integral. -/
theorem lintegral_le_amalgamNorm (Θ : E → ℝ≥0∞) : ∫⁻ x, Θ x ≤ amalgamNorm Θ := by
  sorry

/-- The balls of radius `R` contain a bounded number of points. -/
theorem IsRelSep.exists_encard_le (N : ℕ) (R : ℝ) :
    ∃ N' : ℕ, ∀ {J : Type u} {y : J → E}, IsRelSep N y → ∀ z, (y ⁻¹' ball z R).encard ≤ N' := by
  sorry

theorem IsRelSep.countable {J : Type*} {N : ℕ} {y : J → E} (hy : IsRelSep N y) : Countable J := by
  sorry

theorem isRelativelySeparated_iff {Λ : Set E} :
    IsRelativelySeparated Λ ↔ ∃ N : ℕ, IsRelSep N ((↑) : Λ → E) := by
  sorry

variable (E) in
/-- Sums of an envelope over a relatively separated family. -/
theorem exists_tsum_le :
    ∃ C : ℝ≥0, ∀ (Θ : E → ℝ≥0∞) (N : ℕ) {J : Type u} (y : J → E), IsRelSep N y →
      ∀ z, ∑' j, Θ (y j - z) ≤ C * N * amalgamNorm Θ := by
  sorry

variable (E) in
/-- Sums over the points in a set, with the integral of the local supremum on a neighbourhood. -/
theorem exists_tsum_indicator_le :
    ∃ C : ℝ≥0, ∀ (Θ : E → ℝ≥0∞) (N : ℕ) {J : Type u} (y : J → E), IsRelSep N y →
      ∀ (S : Set E) (z : E), ∑' j, S.indicator Θ (y j - z) ≤
        C * N * ∫⁻ u in thickening 1 S, sup1 Θ u := by
  sorry

/-- Composition of two localized matrices. -/
theorem exists_tsum_mul_le {Θ Θ' : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (hΘ' : amalgamNorm Θ' < ∞)
    (N : ℕ) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {J : Type u} (y : J → E), IsRelSep N y →
      ∀ x z, ∑' j, Θ (x - y j) * Θ' (y j - z) ≤ W (x - z) := by
  sorry

/-- Composition of two localized integral kernels. -/
theorem exists_lintegral_mul_le {Θ Θ' : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞)
    (hΘ' : amalgamNorm Θ' < ∞) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧
      ∀ x z, ∫⁻ u, sup1 Θ (x - u) * sup1 Θ' (u - z) ≤ W (x - z) := by
  sorry

/-- Schur's test for matrices. -/
theorem lpE_tsum_mul_le {I J : Type*} [Countable I] [Countable J] {k : I → J → ℝ≥0∞} {C : ℝ≥0∞}
    (hrow : ∀ i, ∑' j, k i j ≤ C) (hcol : ∀ j, ∑' i, k i j ≤ C) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (g : J → ℝ≥0∞) : lpE p (fun i ↦ ∑' j, k i j * g j) ≤ C * lpE p g := by
  sorry

/-- Schur's test for the synthesis operator from sequences to functions. -/
theorem eLpNorm_tsum_mul_le {J : Type*} [Countable J] {k : E → J → ℝ≥0∞}
    (hk : ∀ j, Measurable fun x ↦ k x j) {C : ℝ≥0∞} (hrow : ∀ x, ∑' j, k x j ≤ C)
    (hcol : ∀ j, ∫⁻ x, k x j ≤ C) {p : ℝ≥0∞} (hp : 1 ≤ p) (g : J → ℝ≥0∞) :
    eLpNorm (fun x ↦ ∑' j, k x j * g j) p volume ≤ C * lpE p g := by
  sorry

/-- Schur's test for the analysis operator from functions to sequences. -/
theorem lpE_lintegral_mul_le {J : Type*} [Countable J] {k : E → J → ℝ≥0∞}
    (hk : ∀ j, Measurable fun x ↦ k x j) {C : ℝ≥0∞} (hrow : ∀ x, ∑' j, k x j ≤ C)
    (hcol : ∀ j, ∫⁻ x, k x j ≤ C) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    lpE p (fun j ↦ ∫⁻ x, k x j * f x) ≤ C * eLpNorm f p volume := by
  sorry

end SD
