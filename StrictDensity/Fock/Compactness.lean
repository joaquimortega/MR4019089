/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.KernelDecay
public import StrictDensity.Fock.SizeControl

/-!
# Compactness of weights and continuity of the kernel

Proposition 4.3 (limits of translated weights and of their kernels) and Proposition 4.4 (uniform
continuity of the diagonal under dilations of the weight).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-- Weights with the same bounds are precompact, up to translations and pluriharmonic functions. -/
theorem exists_subseq_weight {m M : ℝ} {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {H : ℕ → Cn n → ℂ} (hH : ∀ j, Differentiable ℂ (H j)) {C : ℝ → ℝ}
    (hC : ∀ j R, ∀ z ∈ ball (0 : Cn n) R, |φ j z - (H j z).re| ≤ C R) :
    ∃ (k : ℕ → ℕ) (ψ : Cn n → ℝ), StrictMono k ∧ IsWeight m M ψ ∧
      TendstoLocallyUniformly (fun j z ↦ φ (k j) z - (H (k j) z).re) ψ atTop := by
  sorry

/-- A locally uniform limit of weights is a weight. -/
theorem isWeight_of_tendsto {m M : ℝ} {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {ψ : Cn n → ℝ} (h : TendstoLocallyUniformly φ ψ atTop) : IsWeight m M ψ := by
  sorry

/-- The second part of **Proposition 4.3**: the kernel depends continuously on the weight. -/
theorem tendsto_fockKernel {m M : ℝ} {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {ψ : Cn n → ℝ} (h : TendstoLocallyUniformly φ ψ atTop) :
    TendstoLocallyUniformly (fun j (q : Cn n × Cn n) ↦ fockKernel (φ j) q.1 q.2)
      (fun q ↦ fockKernel ψ q.1 q.2) atTop := by
  sorry

/-- Normal families: functions bounded by the weights have a convergent subsequence. -/
theorem exists_subseq_memFock {m M : ℝ} {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {ψ : Cn n → ℝ} (h : TendstoLocallyUniformly φ ψ atTop) {f : ℕ → Cn n → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) {S : ℝ} (hS : ∀ j z, ‖f j z‖ * Real.exp (-φ j z) ≤ S) :
    ∃ (k : ℕ → ℕ) (g : Cn n → ℂ), StrictMono k ∧ Differentiable ℂ g ∧
      (∀ z, ‖g z‖ * Real.exp (-ψ z) ≤ S) ∧
      TendstoLocallyUniformly (fun j ↦ f (k j)) g atTop := by
  sorry

/-- **Proposition 4.3.** -/
theorem exists_subseq_translate (n : ℕ) (m M : ℝ) :
    ∃ C : ℝ, ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ ζ : ℕ → Cn n,
      ∃ (k : ℕ → ℕ) (H : ℕ → Cn n → ℂ) (ψ : Cn n → ℝ), StrictMono k ∧
        (∀ j, Differentiable ℂ (H j)) ∧ IsWeight m M ψ ∧
        (∀ j z, |φ (z - ζ (k j)) + (H j z).re| ≤ C * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖)) ∧
        (∀ z, |ψ z| ≤ C * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖)) ∧
        TendstoLocallyUniformly (fun j z ↦ φ (z - ζ (k j)) + (H j z).re) ψ atTop ∧
        TendstoLocallyUniformly
          (fun j (q : Cn n × Cn n) ↦
            fockKernel (fun z ↦ φ (z - ζ (k j)) + (H j z).re) q.1 q.2)
          (fun q ↦ fockKernel ψ q.1 q.2) atTop := by
  sorry

/-- **Proposition 4.4.** -/
theorem tendstoUniformly_diagonal {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    TendstoUniformly
        (fun (δ : ℝ) z ↦ (fockKernel (fun x ↦ (1 + δ) * φ x) z z).re *
          Real.exp (-2 * ((1 + δ) * φ z)))
        (fun z ↦ (fockKernel φ z z).re * Real.exp (-2 * φ z)) (𝓝 0) ∧
      TendstoUniformly
        (fun (δ : ℝ) z ↦ (fockKernel (fun x ↦ (1 + δ) * φ x) z z).re *
          Real.exp (-2 * ((1 + δ) * φ z)) / ((fockKernel φ z z).re * Real.exp (-2 * φ z)))
        (fun _ ↦ 1) (𝓝 0) := by
  sorry

end SD
