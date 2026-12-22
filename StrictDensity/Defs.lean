/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import FockHypersurfaces.Defs

/-!
# Statement-level definitions

K. Gröchenig, A. Haimi, J. Ortega-Cerdà, J. L. Romero, *Strict density inequalities for sampling
and interpolation in weighted spaces of holomorphic functions*, J. Funct. Anal. **277** (2019),
108282 (MR4019089).

The weights, the spaces `A^p_φ`, sampling and interpolating sets are those of
`FockHypersurfaces.Defs`: `FH.IsWeight m M φ` is condition (1) of the paper, `FH.fockNorm φ p` is
the norm of `A^p_φ`, `FH.IsSamplingSeq φ p Λ` and `FH.IsInterpolatingSeq φ p Λ` say that `Λ` is a
sampling and an interpolating set for `A^p_φ`. This file contains the other definitions used in the
statements of the main theorems.

## Conventions

* Norms and densities take values in `[0, ∞]`.
* The abstract results of Section 7 are stated for a finite-dimensional real normed space `E`
  instead of `ℝ^d`.
* The amalgam norm uses suprema, not essential suprema: an envelope is a function defined at every
  point.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

/-! ## Sets of points (Section 2.1, Sections 3.4 and 3.5) -/

section Sets

variable {E : Type*} [NormedAddCommGroup E]

/-- `Λ` is relatively separated: `rel(Λ) = sup_x #(Λ ∩ B₁(x)) < ∞`. -/
def IsRelativelySeparated (Λ : Set E) : Prop :=
  ∃ N : ℕ, ∀ x : E, (Λ ∩ ball x 1).encard ≤ N

/-- `Λ` is separated: the distances between different points have a positive lower bound. -/
def IsSeparated (Λ : Set E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b

/-- `Λ` is relatively dense: the balls of some radius `R` centred at `Λ` cover the space. -/
def IsRelativelyDense (Λ : Set E) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : E, ∃ a ∈ Λ, dist x a < R

/-- Weak convergence `Λ_j → Γ` of sets (Section 3.4). -/
def WeakConv (Λ : ℕ → Set E) (Γ : Set E) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ j in atTop,
    Γ ∩ ball 0 R ⊆ thickening ε (Λ j) ∧ Λ j ∩ ball 0 R ⊆ thickening ε Γ

/-- `Γ ∈ W(Λ)`: `Γ` is a weak limit of translates of `Λ`. -/
def IsWeakLimitSet (Λ Γ : Set E) : Prop :=
  ∃ x : ℕ → E, WeakConv (fun j ↦ (fun a ↦ a + x j) '' Λ) Γ

/-- The maps `τ_j` define a Lipschitz deformation `Λ_j = τ_j(Λ)` of `Λ` (Section 3.5). -/
structure IsLipschitzDeformation (τ : ℕ → E → E) (Λ : Set E) : Prop where
  tendsto : ∀ a ∈ Λ, Tendsto (fun j ↦ τ j a) atTop (𝓝 a)
  local_isometry : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ j in atTop, ∀ a ∈ Λ, ∀ b ∈ Λ,
    ‖a - b‖ ≤ R → ‖(τ j a - τ j b) - (a - b)‖ ≤ ε
  proper : ∀ R : ℝ, 0 < R → ∃ R' : ℝ, 0 < R' ∧ ∀ᶠ j in atTop, ∀ a ∈ Λ, ∀ b ∈ Λ,
    ‖τ j a - τ j b‖ ≤ R → ‖a - b‖ ≤ R'

end Sets

/-! ## The reproducing kernel and the densities -/

variable {n : ℕ}

/-- `K` is the reproducing kernel of `A²_φ`: `K_w = K(·, w) ∈ A²_φ` and `f(w) = ⟨f, K_w⟩`. -/
structure IsReproducingKernel (φ : Cn n → ℝ) (K : Cn n → Cn n → ℂ) : Prop where
  memFock : ∀ w, MemFock φ 2 fun z ↦ K z w
  reproduces : ∀ f : Cn n → ℂ, MemFock φ 2 f → ∀ w,
    f w = ∫ z, f z * conj (K z w) * (Real.exp (-2 * φ z) : ℂ)

/-- The reproducing kernel `K_φ(z, w)` of `A²_φ`. (It exists and is unique for the weights of the
paper: `SD.isReproducingKernel_fockKernel` and `SD.IsReproducingKernel.eq`.) -/
def fockKernel (φ : Cn n → ℝ) : Cn n → Cn n → ℂ :=
  open scoped Classical in if h : ∃ K, IsReproducingKernel φ K then h.choose else 0

/-- The mass `∫_{B_r(z)} K_φ(w, w) e^{-2φ(w)} dm(w)`. -/
def bergmanMass (φ : Cn n → ℝ) (z : Cn n) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ w in ball z r, ENNReal.ofReal ((fockKernel φ w w).re * Real.exp (-2 * φ w))

/-- The upper weighted Beurling density `D⁺_φ(Λ)`, formula (2). -/
def upperDensity (φ : Cn n → ℝ) (Λ : Set (Cn n)) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r) atTop

/-- The lower weighted Beurling density `D⁻_φ(Λ)`, formula (3). -/
def lowerDensity (φ : Cn n → ℝ) (Λ : Set (Cn n)) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r) atTop

/-- The multiples `a_λ K_{φ,λ}`, `λ ∈ Λ`, of the reproducing kernels form a Riesz basis of `A²_φ`:
the synthesis map is bounded above and below on finite sums, and the system is complete. -/
structure IsRieszBasisOfKernels (φ : Cn n → ℝ) (Λ : Set (Cn n)) (a : Λ → ℂ) : Prop where
  bounds : ∃ A B : ℝ, 0 < A ∧ ∀ c : Λ →₀ ℂ,
    A * ∑ i ∈ c.support, ‖c i‖ ^ 2 ≤
        ∫ z, ‖∑ i ∈ c.support, c i * (a i * fockKernel φ z i)‖ ^ 2 * Real.exp (-2 * φ z) ∧
      ∫ z, ‖∑ i ∈ c.support, c i * (a i * fockKernel φ z i)‖ ^ 2 * Real.exp (-2 * φ z) ≤
        B * ∑ i ∈ c.support, ‖c i‖ ^ 2
  complete : ∀ f : Cn n → ℂ, MemFock φ 2 f →
    (∀ i : Λ, ∫ z, f z * conj (a i * fockKernel φ z i) * (Real.exp (-2 * φ z) : ℂ) = 0) → f = 0

/-- The normalized kernel `K_φ(z, w) e^{-φ(z) - φ(w)}`. -/
def normKernel (φ : Cn n → ℝ) (z w : Cn n) : ℂ :=
  fockKernel φ z w * (Real.exp (-φ z - φ w) : ℂ)

/-- The space `V²_φ = {g e^{-φ} : g ∈ A²_φ}` as a subspace of `L²` (Proposition 7.7). -/
def fockSubmodule (φ : Cn n → ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure (Cn n))) where
  carrier := {h | ∃ g : Cn n → ℂ, Differentiable ℂ g ∧
    h =ᵐ[volume] fun z ↦ g z * (Real.exp (-φ z) : ℂ)}
  add_mem' := by
    rintro a b ⟨g, hg, hga⟩ ⟨g', hg', hgb⟩
    refine ⟨g + g', hg.add hg', ?_⟩
    filter_upwards [Lp.coeFn_add a b, hga, hgb] with z h h₁ h₂
    exact h.trans (by rw [Pi.add_apply, h₁, h₂, Pi.add_apply, add_mul])
  zero_mem' := ⟨0, differentiable_const 0, by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Cn n))] with z h
    exact h.trans (by simp)⟩
  smul_mem' := by
    rintro c a ⟨g, hg, hga⟩
    refine ⟨c • g, hg.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c a, hga] with z h h₁
    exact h.trans (by rw [Pi.smul_apply, h₁, Pi.smul_apply, smul_mul_assoc])

/-! ## Weak limits of sets and weights (Section 5) -/

/-- `(Γ, ψ) ∈ W(Λ, φ)`: along a sequence `ζ_j`, the sets `Λ + ζ_j` converge weakly to `Γ` and the
translated weights converge to `ψ` uniformly on compact sets. A translated weight is
`φ(· - ζ_j) + Re H_j` with `H_j` entire; the paper fixes one choice of `H_j` (Section 4.1), here any
choice is allowed. -/
def IsWeakLimit (φ : Cn n → ℝ) (Λ : Set (Cn n)) (ψ : Cn n → ℝ) (Γ : Set (Cn n)) : Prop :=
  ∃ (ζ : ℕ → Cn n) (H : ℕ → Cn n → ℂ), (∀ j, Differentiable ℂ (H j)) ∧
    TendstoLocallyUniformly (fun j z ↦ φ (z - ζ j) + (H j z).re) ψ atTop ∧
    WeakConv (fun j ↦ (fun a ↦ a + ζ j) '' Λ) Γ

/-- `Γ` is a uniqueness set for `A^∞_ψ`. -/
def IsUniquenessSet (ψ : Cn n → ℝ) (Γ : Set (Cn n)) : Prop :=
  ∀ f : Cn n → ℂ, MemFock ψ ∞ f → (∀ z ∈ Γ, f z = 0) → f = 0

/-- The deformation `τ_j` of `Λ` is compatible with the weight `φ`: near `τ_j(λ)` and near `λ` the
weight is the same up to pluriharmonic functions and an error that tends to `0`, uniformly in `λ`.
This hypothesis is missing in the printed Theorem 1.4, which is false without it. -/
def IsCompatibleDeformation (φ : Cn n → ℝ) (τ : ℕ → Cn n → Cn n) (Λ : Set (Cn n)) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ j in atTop, ∀ a ∈ Λ, ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
    ∀ z ∈ ball (0 : Cn n) R, |φ (z + τ j a) - φ (z + a) - (H z).re| ≤ ε

/-! ## Localizable reproducing kernel Hilbert spaces (Section 7) -/

/-- The norm of `ℓ^p(ι)`. -/
def lpNorm {ι : Type*} (p : ℝ≥0∞) (c : ι → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ i, ‖c i‖ₑ else (∑' i, ‖c i‖ₑ ^ p.toReal) ^ (1 / p.toReal)

section Localizable

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- The norm `∫ sup_{B₁(x)} Θ dx` of the amalgam space `W(L^∞, L¹)`. -/
def amalgamNorm (Θ : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ⨆ y ∈ ball x 1, Θ y

/-- Definition 7.3: `F_γ`, `γ ∈ Γ`, is a frame of `V ⊆ L²(E)` that consists of continuous functions
localized at the nodes `Γ` with envelope `Θ`. A closed subspace with such a frame is a localizable
reproducing kernel Hilbert space. -/
structure IsLocalizedFrame (V : Submodule ℂ (Lp ℂ 2 (volume : Measure E))) (Γ : Set E)
    (Θ : E → ℝ≥0∞) (F : Γ → E → ℂ) : Prop where
  isClosed : IsClosed (V : Set (Lp ℂ 2 (volume : Measure E)))
  relativelySeparated : IsRelativelySeparated Γ
  amalgamNorm_lt_top : amalgamNorm Θ < ∞
  continuous : ∀ γ, Continuous (F γ)
  norm_le : ∀ γ x, ‖F γ x‖ₑ ≤ Θ (x - γ)
  mem : ∀ γ, ∃ h : MemLp (F γ) 2 volume, h.toLp (F γ) ∈ V
  frame : ∃ A B : ℝ, 0 < A ∧ ∀ f ∈ V,
    ENNReal.ofReal (A * ‖f‖ ^ 2) ≤ ∑' γ, ‖∫ x, f x * conj (F γ x)‖ₑ ^ 2 ∧
      ∑' γ, ‖∫ x, f x * conj (F γ x)‖ₑ ^ 2 ≤ ENNReal.ofReal (B * ‖f‖ ^ 2)

/-- The range space `V^p = {∑ c_γ F_γ : c ∈ ℓ^p(Γ)}` (Section 7.2). -/
def rangeSpace {Γ : Set E} (F : Γ → E → ℂ) (p : ℝ≥0∞) : Set (E → ℂ) :=
  {f | ∃ c : Γ → ℂ, lpNorm p c < ∞ ∧ ∀ x, f x = ∑' γ, c γ * F γ x}

/-- `Λ` is a sampling set for the space `X` of functions with the norm of `L^p`. -/
def IsSamplingFor (X : Set (E → ℂ)) (p : ℝ≥0∞) (Λ : Set E) : Prop :=
  ∃ C : ℝ≥0, ∀ f ∈ X, eLpNorm f p volume ≤ C * lpNorm p (fun a : Λ ↦ f a) ∧
    lpNorm p (fun a : Λ ↦ f a) ≤ C * eLpNorm f p volume

/-- `Λ` is an interpolating set for the space `X` of functions, with data in `ℓ^p(Λ)`. -/
def IsInterpolatingFor (X : Set (E → ℂ)) (p : ℝ≥0∞) (Λ : Set E) : Prop :=
  ∀ a : Λ → ℂ, lpNorm p a < ∞ → ∃ f ∈ X, ∀ x : Λ, f x = a x

/-- The uniformity property (47) of the absolute values of the functions of `V^∞`. -/
def IsUniformlyLocalized {Γ : Set E} (F : Γ → E → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ rangeSpace F ∞, eLpNorm f ∞ volume ≤ 1 →
    ∀ x y : E, dist x y ≤ δ → |‖f x‖ - ‖f y‖| ≤ ε

end Localizable

end SD
