/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.KernelDecay
public import StrictDensity.Fock.SizeControl
public import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of weights and continuity of the kernel

Proposition 4.1 (limits of translated weights and of their kernels) and Proposition 4.2 (uniform
continuity of the diagonal under dilations of the weight).

## Implementation notes

* The continuity of the kernel in the weight does not use the extremal argument of the paper. The
  approximate reproducing formula on balls, applied once for each of the two weights, writes both
  kernels as integrals of the same product over two balls, which differ by an exponentially small
  term plus a term that tends to `0` with the distance of the weights.
* Proposition 4.2 is proved by contradiction, with translated and regauged weights, all with the
  bounds `m / 2` and `2 * max M 0`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

/-- A locally uniform limit of continuous weights is bounded on compact sets, uniformly. -/
private lemma exists_bound_of_tendsto {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, Continuous (φ j))
    {ψ : Cn n → ℝ} (h : TendstoLocallyUniformly φ ψ atTop) {Q : Set (Cn n)} (hQ : IsCompact Q) :
    ∃ B : ℝ, ∀ j, ∀ z ∈ Q, |φ j z| ≤ B := by
  have hψ : Continuous ψ := h.continuous (Frequently.of_forall hφ)
  obtain ⟨B₀, hB₀⟩ := hQ.exists_bound_of_continuousOn hψ.continuousOn
  have hu := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 h Q hQ) 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  choose b hb using fun j ↦ hQ.exists_bound_of_continuousOn (hφ j).continuousOn
  refine ⟨max (B₀ + 1) (∑ j ∈ Finset.range N, |b j|), fun j z hz ↦ ?_⟩
  rcases lt_or_ge j N with hj | hj
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : |φ j z| ≤ |b j| := (hb j z hz).trans (le_abs_self _)
    exact h1.trans (Finset.single_le_sum (f := fun j ↦ |b j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 hj))
  · refine le_trans ?_ (le_max_left _ _)
    have h1 := hN j hj z hz
    rw [Real.dist_eq, abs_sub_comm] at h1
    have h2 : |ψ z| ≤ B₀ := hB₀ z hz
    have h3 := abs_sub_abs_le_abs_sub (φ j z) (ψ z)
    linarith

/-- The integrals of locally uniformly convergent functions against the Levi form of a test
function converge. -/
private lemma tendsto_integral_mul_levi {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, Continuous (φ j))
    {ψ : Cn n → ℝ} (h : TendstoLocallyUniformly φ ψ atTop) {χ : Cn n → ℝ} (hχ : IsTest univ χ)
    (v : Cn n) :
    Tendsto (fun j ↦ ∫ z, φ j z * levi χ z v) atTop (𝓝 (∫ z, ψ z * levi χ z v)) := by
  have hψ : Continuous ψ := h.continuous (Frequently.of_forall hφ)
  have hl : Continuous fun z ↦ levi χ z v :=
    continuous_levi (hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) v
  have h0 : ∀ z ∉ tsupport χ, levi χ z v = 0 := fun z hz ↦ levi_eq_zero_of_notMem_tsupport hz
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (|ψ z| + 1) * |levi χ z v|)
    (Eventually.of_forall fun j ↦ ((hφ j).mul hl).aestronglyMeasurable) ?_ ?_
    (Eventually.of_forall fun z ↦ (h.tendsto_at z).mul_const _)
  · have hu := Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 h _ hχ.hasCompactSupport) 1 one_pos
    filter_upwards [hu] with j hj
    refine Eventually.of_forall fun z ↦ ?_
    by_cases hz : z ∈ tsupport χ
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 := hj z hz
      rw [Real.dist_eq, abs_sub_comm] at h1
      have h3 := abs_sub_abs_le_abs_sub (φ j z) (ψ z)
      linarith
    · simp [h0 z hz]
  · refine ((hψ.abs.add continuous_const).mul hl.abs).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hχ.hasCompactSupport fun z hz ↦ by simp [h0 z hz]

/-- A locally uniform limit of weights is a weight. -/
theorem isWeight_of_tendsto {m M : ℝ} {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {ψ : Cn n → ℝ} (h : TendstoLocallyUniformly φ ψ atTop) : IsWeight m M ψ := by
  have hc : ∀ j, Continuous (φ j) := fun j ↦ (hφ j).continuous
  refine ⟨h.continuous (Frequently.of_forall hc), (hφ 0).pos, fun χ hχ h0 v ↦ ?_,
    fun χ hχ h0 v ↦ ?_⟩
  · exact ge_of_tendsto' (tendsto_integral_mul_levi hc h hχ v) fun j ↦
      (hφ j).le_integral χ hχ h0 v
  · exact le_of_tendsto' (tendsto_integral_mul_levi hc h hχ v) fun j ↦
      (hφ j).integral_le χ hχ h0 v

/-- Weights with the same bounds are precompact, up to translations and pluriharmonic functions. -/
theorem exists_subseq_weight {m M : ℝ} {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {H : ℕ → Cn n → ℂ} (hH : ∀ j, Differentiable ℂ (H j)) {C : ℝ → ℝ}
    (hC : ∀ j R, ∀ z ∈ ball (0 : Cn n) R, |φ j z - (H j z).re| ≤ C R) :
    ∃ (k : ℕ → ℕ) (ψ : Cn n → ℝ), StrictMono k ∧ IsWeight m M ψ ∧
      TendstoLocallyUniformly (fun j z ↦ φ (k j) z - (H (k j) z).re) ψ atTop := by
  have hu : ∀ j, IsWeight m M fun z ↦ φ j z - (H j z).re := fun j ↦ (hφ j).sub_re (hH j)
  have heq : Equicontinuous fun j z ↦ φ j z - (H j z).re := by
    intro z₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := exists_modulus n M (C (‖z₀‖ + 2)) (half_pos hε)
    refine ⟨min δ 1, lt_min hδ one_pos, fun z hz j ↦ ?_⟩
    have hsub : ∀ x ∈ ball z₀ 2, |φ j x - (H j x).re| ≤ C (‖z₀‖ + 2) := fun x hx ↦ by
      refine hC j _ x (ball_subset_ball' ?_ hx)
      rw [dist_zero_right, add_comm]
    have hz1 : z ∈ ball z₀ 1 := mem_ball.2 (hz.trans_le (min_le_right _ _))
    have h1 := hmod m (φ j) (hφ j) (H j) (hH j) z₀ hsub z₀ (mem_ball_self one_pos) z hz1
      (by rw [dist_comm]; exact hz.le.trans (min_le_left _ _))
    rw [Real.dist_eq]
    exact h1.trans_lt (half_lt_self hε)
  obtain ⟨k, hk, ψ, hψ⟩ := EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn
    (u := fun j z ↦ φ j z - (H j z).re) (U := univ) (heq.equicontinuousOn _) isOpen_univ
    (fun x _ ↦ ⟨closedBall 0 (C (‖x‖ + 1)), isCompact_closedBall _ _, fun j ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hC j _ x (by rw [mem_ball_zero_iff]; linarith)⟩)
  rw [tendstoLocallyUniformlyOn_univ] at hψ
  exact ⟨k, ψ, hk, isWeight_of_tendsto (fun j ↦ hu (k j)) hψ, hψ⟩

/-- The difference of the integrals over two balls of a function that decays exponentially away
from both centres. -/
private lemma norm_setIntegral_ball_sub_le {g : Cn n → ℂ} (hg : Continuous g) {z w : Cn n}
    {R c A : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (h : ∀ ζ ∈ ball z R ∪ ball w R, ‖g ζ‖ ≤ A * Real.exp (-c * (‖ζ - z‖ + ‖ζ - w‖))) :
    ‖(∫ ζ in ball z R, g ζ) - ∫ ζ in ball w R, g ζ‖ ≤
      2 * A * Real.exp (-c * R) *
        (R ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1)) := by
  have hint : ∀ x : Cn n, IntegrableOn g (ball x R) := fun x ↦
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
      ball_subset_closedBall
  have key : ∀ x y : Cn n, ball x R ⊆ ball z R ∪ ball w R →
      (∀ ζ : Cn n, ζ ∉ ball y R → R ≤ ‖ζ - z‖ + ‖ζ - w‖) →
      ‖∫ ζ in ball x R \ ball y R, g ζ‖ ≤
        A * Real.exp (-c * R) *
          (R ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1)) := by
    intro x y hsub hfar
    have h1 : ‖∫ ζ in ball x R \ ball y R, g ζ‖ ≤
        A * Real.exp (-c * R) * volume.real (ball x R \ ball y R) := by
      refine norm_setIntegral_le_of_norm_le_const
        ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top) fun ζ hζ ↦ ?_
      refine (h ζ (hsub hζ.1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
      exact mul_le_mul_of_nonpos_left (hfar ζ hζ.2) (neg_nonpos.2 hc)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA (Real.exp_nonneg _)))
    rw [← Measure.addHaar_real_ball_of_pos volume x hR]
    exact measureReal_mono sdiff_subset measure_ball_lt_top.ne
  have h1 := key z w subset_union_left fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm, not_lt] at hζ
    exact hζ.trans (le_add_of_nonneg_left (norm_nonneg _))
  have h2 := key w z subset_union_right fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm, not_lt] at hζ
    exact hζ.trans (le_add_of_nonneg_right (norm_nonneg _))
  have e1 := integral_inter_add_sdiff (measurableSet_ball (x := w) (ε := R)) (hint z)
  have e2 := integral_inter_add_sdiff (measurableSet_ball (x := z) (ε := R)) (hint w)
  rw [inter_comm] at e2
  rw [← e1, ← e2, add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- The reproducing formula on a ball for the weight `χ`, applied to a kernel of the weight
`θ`. -/
private lemma norm_fockKernel_sub_setIntegral_le {m M : ℝ} {χ θ : Cn n → ℝ}
    (hθ : IsWeight m M θ) {c₁ C₁ c₂ C₂ B R : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {a b : Cn n}
    (hK : ∀ x, ‖fockKernel θ x b‖ ≤ C₁ * Real.exp (-c₁ * ‖x - b‖) * Real.exp (θ x + θ b))
    (hc₁ : 0 ≤ c₁)
    (hrep : ∀ f : Cn n → ℂ, Differentiable ℂ f → ∀ (w : Cn n) (R S : ℝ), 2 ≤ R →
      (∀ z ∈ ball w R, ‖f z‖ * Real.exp (-χ z) ≤ S) →
        ‖f w - ∫ z in ball w R, f z * conj (fockKernel χ z w) * (Real.exp (-2 * χ z) : ℂ)‖ *
          Real.exp (-χ w) ≤ C₂ * S * Real.exp (-c₂ * R))
    (hR : 2 ≤ R) (hθχ : ∀ x ∈ ball a R, θ x + θ b - χ x ≤ B + 2) (ha : χ a ≤ B + 1) :
    ‖fockKernel θ a b - ∫ x in ball a R,
        fockKernel θ x b * conj (fockKernel χ x a) * (Real.exp (-2 * χ x) : ℂ)‖ ≤
      C₂ * (C₁ * Real.exp (B + 2)) * Real.exp (B + 1) * Real.exp (-c₂ * R) := by
  have h2 := hrep (fun x ↦ fockKernel θ x b) (differentiable_fockKernel hθ b) a R
    (C₁ * Real.exp (B + 2)) hR fun x hx ↦ by
      refine (mul_le_mul_of_nonneg_right (hK x) (Real.exp_nonneg _)).trans ?_
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁
      have h4 : 0 ≤ c₁ * ‖x - b‖ := mul_nonneg hc₁ (norm_nonneg _)
      linarith [hθχ x hx]
  have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (χ a))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h5
  refine h5.trans ?_
  rw [mul_right_comm _ (Real.exp (-c₂ * R))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ha) (by positivity)) (Real.exp_nonneg _)

/-- The product of two kernels with exponential decay, weighted by the second weight. -/
private lemma norm_mul_conj_mul_exp_le {k₁ k₂ : ℂ} {C d₁ d₂ px pw qx qz B : ℝ} (hC : 0 ≤ C)
    (h₁ : ‖k₁‖ ≤ C * Real.exp (-d₁) * Real.exp (px + pw))
    (h₂ : ‖k₂‖ ≤ C * Real.exp (-d₂) * Real.exp (qx + qz))
    (hx : px - qx ≤ 1) (hw : pw ≤ B + 1) (hz : qz ≤ B) :
    ‖k₁ * conj k₂ * (Real.exp (-2 * qx) : ℂ)‖ ≤
      C ^ 2 * Real.exp (2 * B + 2) * Real.exp (-(d₂ + d₁)) := by
  rw [norm_mul_ofReal_exp, norm_mul, RCLike.norm_conj]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
    (Real.exp_nonneg _)).trans ?_
  have he : C * Real.exp (-d₁) * Real.exp (px + pw) * (C * Real.exp (-d₂) * Real.exp (qx + qz)) *
        Real.exp (-2 * qx) =
      C ^ 2 * Real.exp ((px - qx) + pw + qz) * Real.exp (-(d₂ + d₁)) := by
    have : Real.exp (-d₁) * Real.exp (px + pw) * Real.exp (-d₂) * Real.exp (qx + qz) *
          Real.exp (-2 * qx) =
        Real.exp ((px - qx) + pw + qz) * Real.exp (-(d₂ + d₁)) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    linear_combination C ^ 2 * this
  rw [he]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (sq_nonneg _)) (Real.exp_nonneg _)
  linarith

/-- The integrals over a ball of `F e^{-2ψ}` and `F e^{-2φ}` are close if `φ` and `ψ` are. -/
private lemma norm_setIntegral_mul_exp_sub_le {F : Cn n → ℂ} (hF : Continuous F)
    {φ ψ : Cn n → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) {w : Cn n} {R A η : ℝ} (hR : 0 < R)
    (hA : 0 ≤ A) (hb : ∀ x ∈ ball w R, ‖F x * (Real.exp (-2 * ψ x) : ℂ)‖ ≤ A)
    (hη : ∀ x ∈ ball w R, |φ x - ψ x| ≤ η) :
    ‖(∫ x in ball w R, F x * (Real.exp (-2 * ψ x) : ℂ)) -
        ∫ x in ball w R, F x * (Real.exp (-2 * φ x) : ℂ)‖ ≤
      A * (Real.exp (2 * η) - 1) *
        (R ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1)) := by
  have hint : ∀ χ : Cn n → ℝ, Continuous χ →
      IntegrableOn (fun x ↦ F x * (Real.exp (-2 * χ x) : ℂ)) (ball w R) := fun χ hχ ↦
    ((hF.mul (continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul hχ)))).continuousOn.integrableOn_compact
        (isCompact_closedBall w R)).mono_set ball_subset_closedBall
  rw [← integral_sub (hint ψ hψ) (hint φ hφ), ← Measure.addHaar_real_ball_of_pos volume w hR]
  refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun x hx ↦ ?_
  have he : F x * (Real.exp (-2 * ψ x) : ℂ) - F x * (Real.exp (-2 * φ x) : ℂ) =
      F x * (Real.exp (-2 * ψ x) : ℂ) * ((1 - Real.exp (2 * (ψ x - φ x)) : ℝ) : ℂ) := by
    have : Real.exp (-2 * φ x) = Real.exp (-2 * ψ x) * Real.exp (2 * (ψ x - φ x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul (hb x hx) ?_ (abs_nonneg _) hA
  have h5 := abs_le.1 (hη x hx)
  have h6 : Real.exp (2 * (ψ x - φ x)) ≤ Real.exp (2 * η) :=
    Real.exp_le_exp.2 (by linarith [h5.1])
  have h7 : Real.exp (-(2 * η)) ≤ Real.exp (2 * (ψ x - φ x)) :=
    Real.exp_le_exp.2 (by linarith [h5.2])
  have h8 : 2 ≤ Real.exp (2 * η) + Real.exp (-(2 * η)) := by
    have := Real.one_le_cosh (2 * η)
    rw [Real.cosh_eq] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The kernels of two weights that are `η`-close on a large ball are close: both are integrals
of the same product over balls of radius `R`, by the approximate reproducing formula. -/
private lemma norm_fockKernel_sub_le_of_close {m M : ℝ} {χ θ : Cn n → ℝ} (hχ : IsWeight m M χ)
    (hθ : IsWeight m M θ) {c₁ C₁ c₂ C₂ B η ρ R : ℝ} (hc₁ : 0 ≤ c₁) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂)
    (hKχ : ∀ a b, ‖fockKernel χ a b‖ ≤ C₁ * Real.exp (-c₁ * ‖a - b‖) * Real.exp (χ a + χ b))
    (hKθ : ∀ a b, ‖fockKernel θ a b‖ ≤ C₁ * Real.exp (-c₁ * ‖a - b‖) * Real.exp (θ a + θ b))
    (hrepχ : ∀ f : Cn n → ℂ, Differentiable ℂ f → ∀ (w : Cn n) (R S : ℝ), 2 ≤ R →
      (∀ z ∈ ball w R, ‖f z‖ * Real.exp (-χ z) ≤ S) →
        ‖f w - ∫ z in ball w R, f z * conj (fockKernel χ z w) * (Real.exp (-2 * χ z) : ℂ)‖ *
          Real.exp (-χ w) ≤ C₂ * S * Real.exp (-c₂ * R))
    (hrepθ : ∀ f : Cn n → ℂ, Differentiable ℂ f → ∀ (w : Cn n) (R S : ℝ), 2 ≤ R →
      (∀ z ∈ ball w R, ‖f z‖ * Real.exp (-θ z) ≤ S) →
        ‖f w - ∫ z in ball w R, f z * conj (fockKernel θ z w) * (Real.exp (-2 * θ z) : ℂ)‖ *
          Real.exp (-θ w) ≤ C₂ * S * Real.exp (-c₂ * R))
    (hR2 : 2 ≤ R) (hη : η ∈ Ioc (0 : ℝ) 1)
    (hclose : ∀ x : Cn n, ‖x‖ ≤ ρ + R → |θ x - χ x| ≤ η) {z w : Cn n} (hz : ‖z‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) (hχz : |χ z| ≤ B) (hχw : |χ w| ≤ B) :
    ‖fockKernel θ z w - fockKernel χ z w‖ ≤
      2 * (C₂ * (C₁ * Real.exp (B + 2)) * Real.exp (B + 1)) * Real.exp (-c₂ * R) +
        2 * (C₁ ^ 2 * Real.exp (2 * B + 2)) * volume.real (ball (0 : Cn n) 1) *
          (R ^ Module.finrank ℝ (Cn n) * Real.exp (-c₁ * R)) +
        C₁ ^ 2 * Real.exp (2 * B + 2) * (Real.exp (2 * η) - 1) *
          (R ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1)) := by
  set V := volume.real (ball (0 : Cn n) 1)
  set d := Module.finrank ℝ (Cn n)
  set A := C₂ * (C₁ * Real.exp (B + 2)) * Real.exp (B + 1)
  set M₀ := C₁ ^ 2 * Real.exp (2 * B + 2)
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hR0 : 0 < R := by linarith
  have hnear : ∀ a : Cn n, ‖a‖ ≤ ρ → ∀ x ∈ ball a R, |θ x - χ x| ≤ η := fun a ha x hx ↦ by
    refine hclose x ((norm_le_norm_add_norm_sub' x a).trans (add_le_add ha ?_))
    rw [← dist_eq_norm]
    exact (mem_ball.1 hx).le
  have hφw : θ w ≤ B + 1 := by
    have h1 := (abs_le.1 (hclose w (by linarith))).2
    have h2 := (abs_le.1 hχw).2
    linarith [hη.2]
  set F : Cn n → ℂ := fun ζ ↦ fockKernel (θ) ζ w * conj (fockKernel χ ζ z) with hF
  have hFc : Continuous F :=
    (differentiable_fockKernel hθ w).continuous.mul
      (continuous_conj.comp (differentiable_fockKernel hχ z).continuous)
  have hec : ∀ χ : Cn n → ℝ, Continuous χ → Continuous fun ζ ↦ F ζ * (Real.exp (-2 * χ ζ) : ℂ) :=
    fun χ hχ ↦ hFc.mul (continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul hχ)))
  -- the reproducing formula of `χ` applied to the kernel of `θ`
  have h1 : ‖fockKernel (θ) z w - ∫ ζ in ball z R, F ζ * (Real.exp (-2 * χ ζ) : ℂ)‖ ≤
      A * Real.exp (-c₂ * R) :=
    norm_fockKernel_sub_setIntegral_le hθ hC₁.le hC₂.le (fun x ↦ hKθ x w) hc₁
      hrepχ hR2 (fun x hx ↦ by
        linarith [(abs_le.1 (hnear z hz x hx)).2, hη.2]) (by linarith [(abs_le.1 hχz).2])
  -- the reproducing formula of `θ` applied to the kernel of `χ`
  have h2 : ‖fockKernel χ z w - ∫ ζ in ball w R, F ζ * (Real.exp (-2 * θ ζ) : ℂ)‖ ≤
      A * Real.exp (-c₂ * R) := by
    have h3 : ‖fockKernel χ w z - ∫ ζ in ball w R, fockKernel χ ζ z *
          conj (fockKernel (θ) ζ w) * (Real.exp (-2 * θ ζ) : ℂ)‖ ≤
        A * Real.exp (-c₂ * R) :=
      norm_fockKernel_sub_setIntegral_le hχ hC₁.le hC₂.le (fun x ↦ hKχ x z) hc₁
        hrepθ hR2 (fun x hx ↦ by
          linarith [(abs_le.1 (hnear w hw x hx)).1, hη.2, (abs_le.1 hχz).2]) hφw
    have h7 : conj (fockKernel χ w z - ∫ ζ in ball w R, fockKernel χ ζ z *
          conj (fockKernel (θ) ζ w) * (Real.exp (-2 * θ ζ) : ℂ)) =
        fockKernel χ z w - ∫ ζ in ball w R, F ζ * (Real.exp (-2 * θ ζ) : ℂ) := by
      rw [map_sub, ← integral_conj, ← fockKernel_conj hχ w z]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp only [hF, map_mul, conj_conj, conj_ofReal]
      ring
    rwa [← h7, RCLike.norm_conj]
  -- the two integrals are close
  have hbound : ∀ x ∈ closedBall (0 : Cn n) (ρ + R),
      ‖F x * (Real.exp (-2 * χ x) : ℂ)‖ ≤ M₀ * Real.exp (-c₁ * (‖x - z‖ + ‖x - w‖)) := by
    intro x hx
    have hx' := (abs_le.1 (hclose x (mem_closedBall_zero_iff.1 hx))).2
    refine (norm_mul_conj_mul_exp_le (B := B) (d₁ := c₁ * ‖x - w‖) (d₂ := c₁ * ‖x - z‖) hC₁.le
      (by simpa only [neg_mul] using hKθ x w)
      (by simpa only [neg_mul] using hKχ x z) (by linarith [hη.2]) hφw
      (le_of_abs_le hχz)).trans_eq ?_
    rw [← mul_add, neg_mul]
  have hsub : ∀ a : Cn n, ‖a‖ ≤ ρ → ball a R ⊆ closedBall (0 : Cn n) (ρ + R) := fun a ha ↦
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by
      rw [dist_zero_right]; linarith))
  have h3 := norm_setIntegral_ball_sub_le (hec χ hχ.continuous) (z := z) (w := w) hR0 hc₁ hM₀0
    fun x hx ↦ hbound x (hx.elim (fun hx ↦ hsub z hz hx) fun hx ↦ hsub w hw hx)
  have h4 : ‖(∫ ζ in ball w R, F ζ * (Real.exp (-2 * χ ζ) : ℂ)) -
      ∫ ζ in ball w R, F ζ * (Real.exp (-2 * θ ζ) : ℂ)‖ ≤
        M₀ * (Real.exp (2 * η) - 1) * (R ^ d * V) :=
    norm_setIntegral_mul_exp_sub_le hFc hθ.continuous hχ.continuous hR0 hM₀0
      (fun x hx ↦ (hbound x (hsub w hw hx)).trans (mul_le_of_le_one_right hM₀0
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc₁)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))))))
      (hnear w hw)
  have h5 := norm_sub_le_norm_sub_add_norm_sub (fockKernel (θ) z w)
    (∫ ζ in ball z R, F ζ * (Real.exp (-2 * χ ζ) : ℂ)) (fockKernel χ z w)
  have h6 := norm_sub_le_norm_sub_add_norm_sub
    (∫ ζ in ball z R, F ζ * (Real.exp (-2 * χ ζ) : ℂ))
    (∫ ζ in ball w R, F ζ * (Real.exp (-2 * χ ζ) : ℂ)) (fockKernel χ z w)
  have h7 := norm_sub_le_norm_sub_add_norm_sub
    (∫ ζ in ball w R, F ζ * (Real.exp (-2 * χ ζ) : ℂ))
    (∫ ζ in ball w R, F ζ * (Real.exp (-2 * θ ζ) : ℂ)) (fockKernel χ z w)
  rw [norm_sub_rev (∫ ζ in ball w R, F ζ * (Real.exp (-2 * θ ζ) : ℂ))] at h7
  linarith [show 2 * M₀ * Real.exp (-c₁ * R) * (R ^ d * V) =
    2 * M₀ * V * (R ^ d * Real.exp (-c₁ * R)) by ring]

/-- The second part of **Proposition 4.1**: the kernel depends continuously on the weight. -/
theorem tendsto_fockKernel {m M : ℝ} {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {ψ : Cn n → ℝ} (h : TendstoLocallyUniformly φ ψ atTop) :
    TendstoLocallyUniformly (fun j (q : Cn n × Cn n) ↦ fockKernel (φ j) q.1 q.2)
      (fun q ↦ fockKernel ψ q.1 q.2) atTop := by
  have hψ : IsWeight m M ψ := isWeight_of_tendsto hφ h
  obtain ⟨c₁, C₁, hc₁, hC₁, hK⟩ := exists_kernel_bounds n (hφ 0).pos M
  obtain ⟨c₂, C₂, hc₂, hC₂, hrep⟩ := exists_approx_reproducing n (hφ 0).pos M
  have hK' : ∀ χ : Cn n → ℝ, IsWeight m M χ → ∀ a b,
      ‖fockKernel χ a b‖ ≤ C₁ * Real.exp (-c₁ * ‖a - b‖) * Real.exp (χ a + χ b) := by
    intro χ hχ a b
    have h1 := (hK χ hχ).2 a b
    rwa [show -χ a - χ b = -(χ a + χ b) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)] at h1
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro Q hQ
  obtain ⟨ρ, hρ⟩ := hQ.isBounded.subset_closedBall (0 : Cn n × Cn n)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cn n) ρ).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set V := volume.real (ball (0 : Cn n) 1)
  set d := Module.finrank ℝ (Cn n)
  set A := C₂ * (C₁ * Real.exp (B + 2)) * Real.exp (B + 1)
  set M₀ := C₁ ^ 2 * Real.exp (2 * B + 2)
  -- first the radius
  have hlim : Tendsto (fun R : ℝ ↦ 2 * A * Real.exp (-c₂ * R) +
      2 * M₀ * V * (R ^ (d : ℝ) * Real.exp (-c₁ * R))) atTop (𝓝 (2 * A * 0 + 2 * M₀ * V * 0)) := by
    refine (Tendsto.const_mul _ ?_).add (Tendsto.const_mul _ ?_)
    · exact Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc₂))
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hc₁
  rw [mul_zero, mul_zero, add_zero] at hlim
  obtain ⟨R, hRlt, hR2⟩ := ((hlim.eventually_lt_const (half_pos hε)).and
    (eventually_ge_atTop (2 : ℝ))).exists
  rw [Real.rpow_natCast] at hRlt
  have : 0 < R := by linarith
  -- then the closeness of the weights
  have hlim2 : Tendsto (fun η : ℝ ↦ M₀ * (Real.exp (2 * η) - 1) * (R ^ d * V)) (𝓝 0)
      (𝓝 (M₀ * (Real.exp (2 * 0) - 1) * (R ^ d * V))) :=
    Continuous.tendsto (by fun_prop) 0
  rw [mul_zero, Real.exp_zero, sub_self, mul_zero, zero_mul] at hlim2
  obtain ⟨η, hη, hηlt⟩ : ∃ η : ℝ, η ∈ Ioc (0 : ℝ) 1 ∧
      M₀ * (Real.exp (2 * η) - 1) * (R ^ d * V) < ε / 2 := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    exact (h1.and ((hlim2.mono_left nhdsWithin_le_nhds).eventually_lt_const (half_pos hε))).exists
  have hu := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 h _ (isCompact_closedBall (0 : Cn n) (ρ + R)))
    η hη.1
  filter_upwards [hu] with j hj
  rintro ⟨z, w⟩ hq
  have hq' := mem_closedBall_zero_iff.1 (hρ hq)
  have hz : ‖z‖ ≤ ρ := (norm_fst_le (z, w)).trans hq'
  have hw : ‖w‖ ≤ ρ := (norm_snd_le (z, w)).trans hq'
  have hu' : ∀ x : Cn n, ‖x‖ ≤ ρ + R → |φ j x - ψ x| ≤ η := fun x hx ↦ by
    have h1 := hj x (mem_closedBall_zero_iff.2 hx)
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact h1.le
  have h := norm_fockKernel_sub_le_of_close (B := B) hψ (hφ j) hc₁.le hC₁ hC₂ (hK' _ hψ)
    (hK' _ (hφ j)) (hrep ψ hψ) (hrep (φ j) (hφ j)) hR2 hη hu' hz hw
    (hB z (mem_closedBall_zero_iff.2 hz)) (hB w (mem_closedBall_zero_iff.2 hw))
  rw [dist_comm, dist_eq_norm]
  linarith

/-- Normal families: functions bounded by the weights have a convergent subsequence. -/
theorem exists_subseq_memFock {m M : ℝ} {φ : ℕ → Cn n → ℝ} (hφ : ∀ j, IsWeight m M (φ j))
    {ψ : Cn n → ℝ} (h : TendstoLocallyUniformly φ ψ atTop) {f : ℕ → Cn n → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) {S : ℝ} (hS : ∀ j z, ‖f j z‖ * Real.exp (-φ j z) ≤ S) :
    ∃ (k : ℕ → ℕ) (g : Cn n → ℂ), StrictMono k ∧ Differentiable ℂ g ∧
      (∀ z, ‖g z‖ * Real.exp (-ψ z) ≤ S) ∧
      TendstoLocallyUniformly (fun j ↦ f (k j)) g atTop := by
  have hS0 : 0 ≤ S := (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hS 0 0)
  have hb : TauCeti.IsLocallyBoundedOn f (univ : Set (Cn n)) := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun Q _ hQ ↦ ?_
    obtain ⟨B, hB⟩ := exists_bound_of_tendsto (fun j ↦ (hφ j).continuous) h hQ
    refine ⟨S * Real.exp B, fun j z hz ↦ ?_⟩
    have h1 := hS j z
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ((le_abs_self _).trans (hB j z hz))) hS0)
  obtain ⟨k, g, hk, hg, hlim⟩ := TauCeti.montel isOpen_univ (fun j ↦ (hf j).differentiableOn) hb
  rw [tendstoLocallyUniformlyOn_univ] at hlim
  refine ⟨k, g, hk, differentiableOn_univ.1 hg, fun z ↦ ?_, hlim⟩
  exact le_of_tendsto' ((hlim.tendsto_at z).norm.mul
    (((h.tendsto_at z).comp hk.tendsto_atTop).neg.rexp)) fun j ↦ hS (k j) z

/-- **Proposition 4.1.** -/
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
  obtain ⟨C₀, hC₀, hgauge⟩ := exists_gauge_growth n
  refine ⟨C₀ * max M 0, fun φ hφ ζ ↦ ?_⟩
  have htr : ∀ j, IsWeight m M fun z ↦ φ (z - ζ j) := fun j ↦ by
    simpa using IsWeight_translate hφ (ζ j) (H := fun _ ↦ 0) (differentiable_const 0)
  choose G hG hGb using fun j ↦
    hgauge m (max M 0) (fun z ↦ φ (z - ζ j)) (le_max_right _ _) (htr j).max_zero
  have hmono : ∀ j R, ∀ z ∈ ball (0 : Cn n) R, |φ (z - ζ j) - (G j z).re| ≤
      C₀ * max M 0 * (1 + R) ^ 2 * Real.log (2 + R) := by
    intro j R z hz
    rw [mem_ball_zero_iff] at hz
    have h0 := norm_nonneg z
    have h1 : 0 ≤ C₀ * max M 0 := mul_nonneg hC₀.le (le_max_right _ _)
    refine (hGb j z).trans (mul_le_mul ?_ ?_ (Real.log_nonneg (by linarith))
      (mul_nonneg h1 (sq_nonneg _)))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) h1
    · exact Real.log_le_log (by linarith) (by linarith)
  obtain ⟨k, ψ, hk, hψ, hlim⟩ := exists_subseq_weight htr hG hmono
  have hH : ∀ j, Differentiable ℂ fun z ↦ -G (k j) z := fun j ↦ (hG (k j)).neg
  have hlim' : TendstoLocallyUniformly (fun j z ↦ φ (z - ζ (k j)) + (-G (k j) z).re) ψ atTop := by
    simpa only [neg_re, ← sub_eq_add_neg] using hlim
  have hb : ∀ j z, |φ (z - ζ (k j)) + (-G (k j) z).re| ≤
      C₀ * max M 0 * (1 + ‖z‖) ^ 2 * Real.log (2 + ‖z‖) := fun j z ↦ by
    simpa only [neg_re, ← sub_eq_add_neg] using hGb (k j) z
  exact ⟨k, fun j z ↦ -G (k j) z, ψ, hk, hH, hψ, hb,
    fun z ↦ le_of_tendsto' (hlim'.tendsto_at z).abs fun j ↦ hb j z, hlim',
    tendsto_fockKernel (fun j ↦ IsWeight_translate hφ (ζ (k j)) (hH j)) hlim'⟩

/-- The weighted diagonal of the kernel does not change under translations and changes of gauge. -/
private lemma diagonal_translate {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (ζ : Cn n)
    {H : Cn n → ℂ} (hH : Differentiable ℂ H) (z : Cn n) :
    (fockKernel (fun x ↦ φ (x - ζ) + (H x).re) z z).re *
        Real.exp (-2 * (φ (z - ζ) + (H z).re)) =
      (fockKernel φ (z - ζ) (z - ζ)).re * Real.exp (-2 * φ (z - ζ)) := by
  have h1 : cexp (H z) * conj (cexp (H z)) = (Real.exp (2 * (H z).re) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq, norm_exp, ← Real.exp_natCast_mul]
    norm_num
  have h2 : Real.exp (2 * (H z).re) * Real.exp (-2 * (φ (z - ζ) + (H z).re)) =
      Real.exp (-2 * φ (z - ζ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [fockKernel_translate hφ ζ hH, h1, re_ofReal_mul, ← h2]
  ring

/-- The first part of **Proposition 4.2**: the weighted diagonal is continuous under dilations
of the weight, uniformly in the point. -/
private theorem tendstoUniformly_diagonal_mul {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    TendstoUniformly
      (fun (δ : ℝ) z ↦ (fockKernel (fun x ↦ (1 + δ) * φ x) z z).re *
        Real.exp (-2 * ((1 + δ) * φ z)))
      (fun z ↦ (fockKernel φ z z).re * Real.exp (-2 * φ z)) (𝓝 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hcon
  have hbad : ∀ j : ℕ, ∃ δ : ℝ, |δ| < 1 / (j + 2) ∧ ∃ z : Cn n,
      ε ≤ dist ((fockKernel φ z z).re * Real.exp (-2 * φ z))
        ((fockKernel (fun x ↦ (1 + δ) * φ x) z z).re * Real.exp (-2 * ((1 + δ) * φ z))) := by
    intro j
    by_contra hj
    push Not at hj
    refine hcon (Metric.eventually_nhds_iff.2 ⟨1 / (j + 2), by positivity, fun δ hδ z ↦ ?_⟩)
    rw [Real.dist_eq, sub_zero] at hδ
    exact hj δ hδ z
  choose δ hδ z hz using hbad
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    refine (hδ j).le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hδh : ∀ j, |δ j| ≤ 1 / 2 := fun j ↦ (hδ j).le.trans
    (one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
  have hpos : ∀ j, 0 < 1 + δ j := fun j ↦ by linarith [(abs_le.1 (hδh j)).1]
  obtain ⟨C, hC⟩ := exists_global_gauge n M
  choose H hH hHb using fun j ↦ hC m φ hφ (z j)
  have htr : ∀ j, IsWeight m M fun x ↦ φ (z j + x) := fun j ↦ by
    simpa [add_comm] using IsWeight_translate hφ (-z j) (H := fun _ ↦ 0) (differentiable_const 0)
  obtain ⟨k, ψ, hk, -, hlim⟩ := exists_subseq_weight htr hH fun j R x hx ↦ hHb j R x hx
  have hm2 : 0 < m / 2 := half_pos hφ.pos
  set u : ℕ → Cn n → ℝ := fun j x ↦ φ (z (k j) + x) - (H (k j) x).re with hu
  set v : ℕ → Cn n → ℝ := fun j x ↦ (1 + δ (k j)) * u j x with hv
  have huw : ∀ j, IsWeight (m / 2) (2 * max M 0) (u j) := fun j ↦
    IsWeight_mono ((htr (k j)).sub_re (hH (k j))) hm2 (half_le_self hφ.pos.le)
      ((le_max_left M 0).trans (by linarith [le_max_right M 0]))
  have hvw : ∀ j, IsWeight (m / 2) (2 * max M 0) (v j) := fun j ↦ by
    have h2 := abs_le.1 (hδh (k j))
    refine IsWeight_mono (IsWeight_const_mul ((htr (k j)).sub_re (hH (k j))).max_zero
      (hpos (k j))) hm2 ?_ ?_
    · nlinarith [hφ.pos]
    · exact mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
  have hδk : Tendsto (fun j ↦ δ (k j)) atTop (𝓝 0) := hδ0.comp hk.tendsto_atTop
  have hvlim : TendstoLocallyUniformly v ψ atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro Q hQ
    obtain ⟨R, hR⟩ := hQ.isBounded.subset_ball (0 : Cn n)
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have h2 := Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hlim Q hQ) (η / 2) (half_pos hη)
    have h3 : Tendsto (fun j ↦ |δ (k j)| * C R) atTop (𝓝 0) := by
      simpa using hδk.abs.mul_const (C R)
    filter_upwards [h2, h3.eventually_lt_const (half_pos hη)] with j hj hj' x hx
    have h4 : |u j x| ≤ C R := hHb (k j) R x (hR hx)
    have h5 : dist (u j x) (v j x) ≤ |δ (k j)| * C R := by
      rw [dist_comm, Real.dist_eq, show v j x - u j x = δ (k j) * u j x by simp only [hv]; ring,
        abs_mul]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    have h6 : dist (ψ x) (u j x) < η / 2 := hj x hx
    linarith [dist_triangle (ψ x) (u j x) (v j x)]
  have hdiag : ∀ w : ℕ → Cn n → ℝ, (∀ j, IsWeight (m / 2) (2 * max M 0) (w j)) →
      TendstoLocallyUniformly w ψ atTop →
      Tendsto (fun j ↦ (fockKernel (w j) 0 0).re * Real.exp (-2 * w j 0)) atTop
        (𝓝 ((fockKernel ψ 0 0).re * Real.exp (-2 * ψ 0))) := fun w hw hwlim ↦
    ((continuous_re.tendsto _).comp
      ((tendsto_fockKernel hw hwlim).tendsto_at (0, 0))).mul
      (((hwlim.tendsto_at 0).const_mul (-2)).rexp)
  have hD : ∀ j, (fockKernel (u j) 0 0).re * Real.exp (-2 * u j 0) =
      (fockKernel φ (z (k j)) (z (k j))).re * Real.exp (-2 * φ (z (k j))) := fun j ↦ by
    have h2 := diagonal_translate hφ (-z (k j)) (H := fun x ↦ -H (k j) x) (hH (k j)).neg 0
    simp only [neg_re, sub_neg_eq_add, ← sub_eq_add_neg] at h2
    rw [zero_add] at h2
    simp only [hu, add_zero]
    simp only [add_comm (z (k j))]
    exact h2
  have hD' : ∀ j, (fockKernel (v j) 0 0).re * Real.exp (-2 * v j 0) =
      (fockKernel (fun x ↦ (1 + δ (k j)) * φ x) (z (k j)) (z (k j))).re *
        Real.exp (-2 * ((1 + δ (k j)) * φ (z (k j)))) := fun j ↦ by
    have h2 := diagonal_translate (IsWeight_const_mul hφ (hpos (k j))) (-z (k j))
      (H := fun x ↦ -(((1 + δ (k j) : ℝ) : ℂ) * H (k j) x)) ((hH (k j)).const_mul _).neg 0
    simp only [neg_re, re_ofReal_mul, sub_neg_eq_add, ← sub_eq_add_neg,
      ← mul_sub] at h2
    rw [zero_add] at h2
    simp only [hv, hu, add_zero]
    simp only [add_comm (z (k j))]
    exact h2
  have h2 := (hdiag u huw hlim).dist (hdiag v hvw hvlim)
  rw [dist_self] at h2
  obtain ⟨j, hj⟩ := (h2.eventually_lt_const hε).exists
  rw [hD, hD'] at hj
  exact (hz (k j)).not_gt hj

/-- **Proposition 4.2.** -/
theorem tendstoUniformly_diagonal {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    TendstoUniformly
        (fun (δ : ℝ) z ↦ (fockKernel (fun x ↦ (1 + δ) * φ x) z z).re *
          Real.exp (-2 * ((1 + δ) * φ z)))
        (fun z ↦ (fockKernel φ z z).re * Real.exp (-2 * φ z)) (𝓝 0) ∧
      TendstoUniformly
        (fun (δ : ℝ) z ↦ (fockKernel (fun x ↦ (1 + δ) * φ x) z z).re *
          Real.exp (-2 * ((1 + δ) * φ z)) / ((fockKernel φ z z).re * Real.exp (-2 * φ z)))
        (fun _ ↦ 1) (𝓝 0) := by
  have h1 := tendstoUniformly_diagonal_mul hφ
  refine ⟨h1, ?_⟩
  obtain ⟨c, _, hc, -, hK⟩ := exists_kernel_bounds n hφ.pos M
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 (c * ε) (mul_pos hc hε)] with δ hδ z
  have h2 := (hK φ hφ).1 z
  have h3 := hc.trans_le h2
  have h4 := hδ z
  rw [Real.dist_eq] at h4 ⊢
  rw [one_sub_div h3.ne', abs_div, abs_of_pos h3, div_lt_iff₀ h3, mul_comm ε]
  exact h4.trans_le (mul_le_mul_of_nonneg_right h2 hε.le)

end SD
