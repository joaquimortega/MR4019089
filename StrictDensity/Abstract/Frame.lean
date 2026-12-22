/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Dual

/-!
# Localizable reproducing kernel Hilbert spaces

Wiener's lemma for the range of an idempotent (Theorem 7.1), the localized dual frame and the
reproducing kernel of a localizable space, the spaces `V^p` (Section 7.2), and the universality of
sampling and interpolating sets (Theorem 7.5).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Theorem 7.1.** An idempotent `P` and a matrix `A` with an envelope in the amalgam space: if
`A` is bounded below on the range of `P` in `ℓ^p` for one `p`, the same holds in `ℓ^q` for all `q`,
with a constant that depends only on the envelope, on the separation and on the lower bound. -/
theorem exists_boundedBelow_range {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ Λ Γ : Set E, (∀ x, (Λ ∩ ball x 1).encard ≤ N) → (∀ x, (Γ ∩ ball x 1).encard ≤ N) →
      ∀ (A : Λ → Γ → ℂ) (P : Γ → Γ → ℂ), (∀ i j, ‖A i j‖ₑ ≤ Θ (i - j)) →
      (∀ i j, ‖P i j‖ₑ ≤ Θ (i - j)) → (∀ i j, ∑' l, P i l * P l j = P i j) →
      ∀ p : ℝ≥0∞, 1 ≤ p →
      (∀ c : Γ → ℂ, lpNorm p c < ∞ → lpNorm p (fun i ↦ ∑' j, P i j * c j) ≤
        K * lpNorm p fun l ↦ ∑' i, A l i * ∑' j, P i j * c j) →
      ∀ q : ℝ≥0∞, 1 ≤ q → ∀ c : Γ → ℂ, lpNorm q c < ∞ →
        lpNorm q (fun i ↦ ∑' j, P i j * c j) ≤
          C * lpNorm q fun l ↦ ∑' i, A l i * ∑' j, P i j * c j := by
  sorry

/-- A localized frame `F`, a localized dual frame `G` and the reproducing kernel `K` of the space
that they span, all with the same envelope. -/
structure IsLocFrame (Γ : Set E) (Θ : E → ℝ≥0∞) (F G : Γ → E → ℂ) (K : E → E → ℂ) : Prop where
  relativelySeparated : IsRelativelySeparated Γ
  amalgamNorm_lt_top : amalgamNorm Θ < ∞
  continuous_left : ∀ γ, Continuous (F γ)
  continuous_right : ∀ γ, Continuous (G γ)
  norm_left_le : ∀ γ x, ‖F γ x‖ₑ ≤ Θ (x - γ)
  norm_right_le : ∀ γ x, ‖G γ x‖ₑ ≤ Θ (x - γ)
  norm_kernel_le : ∀ x z, ‖K x z‖ₑ ≤ Θ (x - z)
  kernel_eq : ∀ x z, K x z = ∑' γ, F γ x * conj (G γ z)
  kernel_eq' : ∀ x z, K x z = ∑' γ, G γ x * conj (F γ z)
  reproduces_left : ∀ γ x, F γ x = ∫ z, K x z * F γ z
  reproduces_right : ∀ γ x, G γ x = ∫ z, K x z * G γ z

/-- The canonical dual frame of a localized frame is localized. -/
theorem IsLocalizedFrame.exists_isLocFrame {V : Submodule ℂ (Lp ℂ 2 (volume : Measure E))}
    {Γ : Set E} {Θ : E → ℝ≥0∞} {F : Γ → E → ℂ} (h : IsLocalizedFrame V Γ Θ F) :
    ∃ (Θ' : E → ℝ≥0∞) (G : Γ → E → ℂ) (K : E → E → ℂ), IsLocFrame Γ Θ' F G K ∧
      ∀ f ∈ V, ∀ᵐ x, f x = ∫ z, K x z * f z := by
  sorry

namespace IsLocFrame

variable {Γ : Set E} {Θ : E → ℝ≥0∞} {F G : Γ → E → ℂ} {K : E → E → ℂ}

theorem kernel_conj (h : IsLocFrame Γ Θ F G K) (x z : E) : K z x = conj (K x z) := by
  sorry

theorem continuous_kernel (h : IsLocFrame Γ Θ F G K) : Continuous fun q : E × E ↦ K q.1 q.2 := by
  sorry

/-- `K` is the kernel of an idempotent operator. -/
theorem integral_kernel_mul_kernel (h : IsLocFrame Γ Θ F G K) (x y : E) :
    ∫ z, K x z * K z y = K x y := by
  sorry

/-- `V^p` consists of the continuous functions of `L^p` that `K` reproduces. -/
theorem mem_rangeSpace_iff (h : IsLocFrame Γ Θ F G K) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ} :
    f ∈ rangeSpace F p ↔
      Continuous f ∧ eLpNorm f p volume < ∞ ∧ ∀ x, f x = ∫ z, K x z * f z := by
  sorry

/-- `V^p ⊆ V^q` for `p ≤ q`. -/
theorem rangeSpace_mono (h : IsLocFrame Γ Θ F G K) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    rangeSpace F p ⊆ rangeSpace F q := by
  sorry

/-- The sampling operator is bounded, formula (52). -/
theorem exists_lpNorm_restrict_le (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) :
    ∃ C : ℝ≥0, ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f ∈ rangeSpace F p,
      lpNorm p (fun a : Λ ↦ f a) ≤ C * eLpNorm f p volume := by
  sorry

/-- The key estimate for sampling sets: a pointwise inequality with an envelope. -/
theorem exists_envelope_of_isSamplingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsSamplingFor (rangeSpace F p) p Λ) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ f ∈ rangeSpace F ∞, ∀ x,
      ‖f x‖ₑ ≤ ∑' a : Λ, W (a - x) * ‖f a‖ₑ := by
  sorry

/-- The pointwise inequality implies sampling for all exponents. -/
theorem isSamplingFor_of_envelope (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {W : E → ℝ≥0∞} (hW : amalgamNorm W < ∞)
    (hs : ∀ f ∈ rangeSpace F ∞, ∀ x, ‖f x‖ₑ ≤ ∑' a : Λ, W (a - x) * ‖f a‖ₑ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) : IsSamplingFor (rangeSpace F q) q Λ := by
  sorry

/-- The key property of interpolating sets: the Gram matrix `K(a, b)` has a localized inverse. -/
theorem exists_gram_inverse_of_isInterpolatingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    ∃ (W : E → ℝ≥0∞) (B : Λ → Λ → ℂ), amalgamNorm W < ∞ ∧ (∀ a b, ‖B a b‖ₑ ≤ W (a - b)) ∧
      open scoped Classical in
        (∀ a b : Λ, ∑' x : Λ, B a x * K x b = if a = b then 1 else 0) ∧
          ∀ a b : Λ, ∑' x : Λ, K a x * B x b = if a = b then 1 else 0 := by
  sorry

/-- Interpolating sets have localized Lagrange functions. -/
theorem exists_lagrange_of_isInterpolatingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    ∃ (W : E → ℝ≥0∞) (l : Λ → E → ℂ), amalgamNorm W < ∞ ∧ (∀ a, l a ∈ rangeSpace F 1) ∧
      (∀ a x, ‖l a x‖ₑ ≤ W (x - a)) ∧
      open scoped Classical in ∀ a b : Λ, l a b = if a = b then 1 else 0 := by
  sorry

/-- Localized Lagrange functions solve the interpolation problem for all exponents. -/
theorem isInterpolatingFor_of_lagrange (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {W : E → ℝ≥0∞} (hW : amalgamNorm W < ∞) {l : Λ → E → ℂ}
    (hl : ∀ a, l a ∈ rangeSpace F ∞) (hlW : ∀ a x, ‖l a x‖ₑ ≤ W (x - a))
    (hl1 : open scoped Classical in ∀ a b : Λ, l a b = if a = b then 1 else 0) {q : ℝ≥0∞}
    (hq : 1 ≤ q) : IsInterpolatingFor (rangeSpace F q) q Λ := by
  sorry

/-- A bounded sequence of `V^∞` has a subsequence that converges locally uniformly to a function of
`V^∞`. -/
theorem exists_subseq_tendstoLocallyUniformly (h : IsLocFrame Γ Θ F G K) {f : ℕ → E → ℂ}
    (hf : ∀ j, f j ∈ rangeSpace F ∞) {C : ℝ} (hC : ∀ j x, ‖f j x‖ ≤ C) :
    ∃ (k : ℕ → ℕ) (g : E → ℂ), StrictMono k ∧ g ∈ rangeSpace F ∞ ∧ (∀ x, ‖g x‖ ≤ C) ∧
      TendstoLocallyUniformly (fun j ↦ f (k j)) g atTop := by
  sorry

/-- **Lemma 7.4.** Weak convergence of `f_j` in `σ(V^∞, V¹)` and `x_j → x` imply
`f_j(x_j) → f(x)`. -/
theorem tendsto_apply_of_weak (h : IsLocFrame Γ Θ F G K) {f : ℕ → E → ℂ} {f₀ : E → ℂ}
    (hf : ∀ j, f j ∈ rangeSpace F ∞) (hf₀ : f₀ ∈ rangeSpace F ∞)
    (hw : ∀ g ∈ rangeSpace F 1,
      Tendsto (fun j ↦ ∫ x, f j x * conj (g x)) atTop (𝓝 (∫ x, f₀ x * conj (g x))))
    {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun j ↦ f j (x j)) atTop (𝓝 (f₀ x₀)) := by
  sorry

/-- **Theorem 7.5 (i).** -/
theorem isSamplingFor_of_isSamplingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : IsSamplingFor (rangeSpace F p) p Λ) : IsSamplingFor (rangeSpace F q) q Λ := by
  obtain ⟨W, hW, hWs⟩ := h.exists_envelope_of_isSamplingFor hΛ hp hs
  exact h.isSamplingFor_of_envelope hΛ hW hWs hq

/-- **Theorem 7.5 (ii).** -/
theorem isInterpolatingFor_of_isInterpolatingFor (h : IsLocFrame Γ Θ F G K) {Λ : Set E}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : IsInterpolatingFor (rangeSpace F p) p Λ) :
    IsInterpolatingFor (rangeSpace F q) q Λ := by
  obtain ⟨W, l, hW, hl, hlW, hl1⟩ := h.exists_lagrange_of_isInterpolatingFor hΛ hp hs
  exact h.isInterpolatingFor_of_lagrange hΛ hW (fun a ↦ h.rangeSpace_mono le_rfl le_top (hl a))
    hlW hl1 hq

end IsLocFrame

end SD
