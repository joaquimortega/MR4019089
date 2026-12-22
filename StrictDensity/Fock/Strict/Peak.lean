/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Strict.Envelope

/-!
# Peak functions that vanish on an interpolating set

The two constructions used to add points to an interpolating set: near a point of the set and far
from the set.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-- **Peak functions near a point of `Λ`.** If `Λ` is interpolating for a slightly smaller weight,
then near every point `p` which is close to `Λ` there are a point `q` and a function that vanishes
on `Λ`, equals `e^{φ(q)}` at `q` and has an envelope centred at `q`. -/
theorem exists_peak_near [NeZero n] (hφ : IsWeight m M φ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (h₁ : IsInterpolatingSeq (fun z ↦ (1 - ε) * φ z) ∞ Λ) (ρ : ℝ) :
    ∃ U : Cn n → ℝ≥0∞, amalgamNorm U < ∞ ∧
      ∀ p : Cn n, (∃ a ∈ Λ, ‖a - p‖ ≤ ρ) →
        ∃ (q : Cn n) (f : Cn n → ℂ), ‖q - p‖ ≤ ρ + 1 ∧ Differentiable ℂ f ∧
          (∀ a ∈ Λ, f a = 0) ∧ f q * (Real.exp (-φ q) : ℂ) = 1 ∧
          ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ U (z - q) := by
  classical
  have w1 := IsWeight_const_mul hφ (sub_pos.2 hε1)
  have w2 := IsWeight_const_mul hφ hε
  obtain ⟨W₁, l₁, hW₁, hl₁m, hl₁W, hl₁v⟩ := exists_lagrange_of_isInterpolatingSeq w1 h₁
  obtain ⟨B₁, hB₁⟩ := exists_forall_le_of_amalgamNorm_lt_top hW₁
  obtain ⟨c₂, C₂, hc₂, hC₂, hker₂⟩ := exists_kernel_bounds n (mul_pos hε hφ.pos) (ε * M)
  have hb₂ := hker₂ _ w2
  set V : ℝ := (volume (ball (0 : Cn n) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set A : ℝ := B₁ * C₂ with hA
  have hA0 : 0 ≤ A := mul_nonneg B₁.coe_nonneg hC₂.le
  set η : ℝ := c₂ / (2 * (A * V + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hmod⟩ := exists_abs_sub_le n M hη0
  set t₀ : ℝ := min δ 1 
  have ht₀0 : 0 < t₀ := lt_min hδ one_pos
  set κ : ℝ := t₀ * c₂ / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  set A' : ℝ := A * (2 / c₂) * Real.exp (c₂ * t₀ / 4) with hA'
  set U₁ : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (A' * Real.exp (-(c₂ / 2) * ‖x‖))
  have hU₁ : amalgamNorm U₁ < ∞ := amalgamNorm_exp_lt_top A' (half_pos hc₂)
  refine ⟨fun x ↦ ENNReal.ofReal κ⁻¹ * U₁ x, ?_, fun p hcase ↦ ?_⟩
  · rw [amalgamNorm_const_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU₁
  obtain ⟨a, ha, hap⟩ := hcase
  let e₀ : Cn n := EuclideanSpace.single (0 : Fin n) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set q : Cn n := a + ((t₀ / 2 : ℝ) : ℂ) • e₀ with hqdef
  have hqa : ‖q - a‖ = t₀ / 2 := by
    rw [hqdef, add_sub_cancel_left, norm_smul, he₀, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  set g : Cn n → ℂ := fun z ↦ l₁ ⟨a, ha⟩ z * fockKernel (fun x ↦ ε * φ x) z a *
    (Real.exp (-(ε * φ a)) : ℂ) with hg
  have hgd : Differentiable ℂ g :=
    ((hl₁m _).1.mul (differentiable_fockKernel w2 a)).mul_const _
  have hgn : ∀ z, ‖g z‖ * Real.exp (-φ z) = (‖l₁ ⟨a, ha⟩ z‖ * Real.exp (-((1 - ε) * φ z))) *
      (‖fockKernel (fun x ↦ ε * φ x) z a‖ * Real.exp (-(ε * φ z) - ε * φ a)) := by
    intro z
    have hexp : Real.exp (-(ε * φ a)) * Real.exp (-φ z) =
        Real.exp (-((1 - ε) * φ z)) * Real.exp (-(ε * φ z) - ε * φ a) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    simp only [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    linear_combination ‖l₁ ⟨a, ha⟩ z‖ * ‖fockKernel (fun x ↦ ε * φ x) z a‖ * hexp
  have hgA : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ A * Real.exp (-c₂ * ‖z - a‖) := by
    intro z
    have h1 : ‖l₁ ⟨a, ha⟩ z‖ * Real.exp (-((1 - ε) * φ z)) ≤ B₁ := by
      have := (hl₁W ⟨a, ha⟩ z).trans (hB₁ _)
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff B₁.coe_nonneg] at this
    rw [hgn, hA, mul_assoc (B₁ : ℝ)]
    exact mul_le_mul h1 (hb₂.2 z a) (by positivity) B₁.coe_nonneg
  have hga : c₂ ≤ ‖g a‖ * Real.exp (-φ a) := by
    have h1 : ‖l₁ ⟨a, ha⟩ a‖ * Real.exp (-((1 - ε) * φ a)) = 1 := by
      rw [hl₁v ⟨a, ha⟩ ⟨a, ha⟩, ite_eq_left rfl, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hgn, h1, one_mul]
    refine (hb₂.1 a).trans ?_
    have e : -(ε * φ a) - ε * φ a = -2 * (ε * φ a) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (Real.exp_pos _).le
  have hgq : c₂ / 2 ≤ ‖g q‖ * Real.exp (-φ q) := by
    have hdist : dist a q ≤ δ := by
      rw [dist_comm, dist_eq_norm, hqa]
      exact (half_le_self ht₀0.le).trans (min_le_left _ _)
    have hint : ∫⁻ x in ball a 1, ENNReal.ofReal (‖g x‖ * Real.exp (-φ x)) ≤
        ENNReal.ofReal (A * V) := by
      refine (setLIntegral_mono measurable_const fun x _ ↦ ENNReal.ofReal_le_ofReal
        ((hgA x).trans (mul_le_of_le_one_right hA0 (Real.exp_le_one_iff.2
          (by nlinarith [norm_nonneg (x - a)]))))).trans ?_
      rw [setLIntegral_const, Measure.addHaar_ball_center, ENNReal.ofReal_mul hA0, hV,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have h1 := (hmod m φ hφ g hgd a q hdist).trans (mul_le_mul' le_rfl hint)
    rw [← ENNReal.ofReal_mul hη0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : η * (A * V) ≤ c₂ / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hA0 hV0, hc₂.le]
    linarith [(le_abs_self _).trans (h1.trans h2)]
  set F : Cn n → ℂ := fun z ↦ (z 0 - a 0) * g z with hF
  have hFd : Differentiable ℂ F :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin n)).differentiable.sub_const _).mul hgd
  have hF0 : ∀ b ∈ Λ, F b = 0 := by
    intro b hbΛ
    by_cases hab : b = a
    · simp [hF, hab]
    · have : l₁ ⟨a, ha⟩ b = 0 := by
        have := hl₁v ⟨a, ha⟩ ⟨b, hbΛ⟩
        rwa [ite_eq_right (fun e ↦ hab (Subtype.ext_iff.1 e).symm)] at this
      simp [hF, hg, this]
  have hFq : κ ≤ ‖F q‖ * Real.exp (-φ q) := by
    have h1 : ‖q 0 - a 0‖ = t₀ / 2 := by
      have : q 0 - a 0 = ((t₀ / 2 : ℝ) : ℂ) := by simp [hqdef, e₀]
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hF, norm_mul, h1, mul_assoc]
    calc κ = t₀ / 2 * (c₂ / 2) := by rw [hκ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgq (by positivity)
  have hFU : ∀ z, ENNReal.ofReal (‖F z‖ * Real.exp (-φ z)) ≤ U₁ (z - q) := by
    intro z
    refine ENNReal.ofReal_le_ofReal ?_
    set r : ℝ := ‖z - a‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have h1 : ‖z 0 - a 0‖ ≤ r := PiLp.norm_apply_le (z - a) 0
    have h2 : r * Real.exp (-c₂ * r) ≤ 2 / c₂ * Real.exp (-(c₂ / 2) * r) := by
      have e : Real.exp (-c₂ * r) = Real.exp (-(c₂ / 2) * r) * Real.exp (-(c₂ / 2) * r) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : r * Real.exp (-(c₂ / 2) * r) ≤ 2 / c₂ := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
          div_mul_eq_mul_div, le_div_iff₀ hc₂]
        have := Real.add_one_le_exp (c₂ / 2 * r)
        linarith
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have h4 : Real.exp (-(c₂ / 2) * r) ≤
        Real.exp (c₂ * t₀ / 4) * Real.exp (-(c₂ / 2) * ‖z - q‖) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := norm_sub_le_norm_sub_add_norm_sub z a q
      rw [norm_sub_rev a q, hqa, ← hr] at this
      nlinarith [mul_le_mul_of_nonneg_left this (half_pos hc₂).le]
    calc ‖F z‖ * Real.exp (-φ z) = ‖z 0 - a 0‖ * (‖g z‖ * Real.exp (-φ z)) := by
          rw [hF, norm_mul, mul_assoc]
      _ ≤ r * (A * Real.exp (-c₂ * r)) := mul_le_mul h1 (hgA z) (by positivity) hr0
      _ = A * (r * Real.exp (-c₂ * r)) := by ring
      _ ≤ A * (2 / c₂ * (Real.exp (c₂ * t₀ / 4) * Real.exp (-(c₂ / 2) * ‖z - q‖))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hA0
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = A' * Real.exp (-(c₂ / 2) * ‖z - q‖) := by rw [hA']; ring
  obtain ⟨f, hfd, hf0, hfq, hfU⟩ := exists_peak_of_le hFd hF0 hκ0 hFq hFU
  refine ⟨q, f, ?_, hfd, hf0, hfq, hfU⟩
  have h1 := norm_sub_le_norm_sub_add_norm_sub q a p
  have h2 : t₀ ≤ 1 := min_le_right _ _
  linarith

/-- **Peak functions far from `Λ`.** At a point `p` far from the interpolating set `Λ` there is a
function that vanishes on `Λ`, equals `e^{φ(p)}` at `p` and has an envelope centred at `p`. -/
theorem exists_peak_far (hφ : IsWeight m M φ) (h : IsInterpolatingSeq φ ∞ Λ) :
    ∃ (ρ : ℝ) (U : Cn n → ℝ≥0∞), 0 ≤ ρ ∧ amalgamNorm U < ∞ ∧
      ∀ p : Cn n, (∀ a ∈ Λ, ρ < ‖a - p‖) →
        ∃ f : Cn n → ℂ, Differentiable ℂ f ∧ (∀ a ∈ Λ, f a = 0) ∧
          f p * (Real.exp (-φ p) : ℂ) = 1 ∧
          ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ U (z - p) := by
  classical
  obtain ⟨W₀, l₀, hW₀, hl₀m, hl₀W, hl₀v⟩ := exists_lagrange_of_isInterpolatingSeq hφ h
  obtain ⟨B₀, hB₀⟩ := exists_forall_le_of_amalgamNorm_lt_top hW₀
  obtain ⟨c, C, hc, hC, hker⟩ := exists_kernel_bounds n hφ.pos M
  have hb := hker φ hφ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, IsRelSep N ((↑) : Λ → Cn n) :=
    isRelativelySeparated_iff.1
      (isSeparated_of_isInterpolatingSeq hφ le_top h).isRelativelySeparated
  set Θ : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 * Real.exp (-(c / 2) * ‖x‖))
  have hΘ : amalgamNorm Θ < ∞ := amalgamNorm_exp_lt_top 1 (half_pos hc)
  obtain ⟨Ct, hCt⟩ := exists_tsum_le (Cn n)
  set S : ℝ≥0∞ := Ct * N * amalgamNorm Θ 
  have hStop : S ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top N)) hΘ).ne
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧
      B₀ * C * Real.exp (-(c / 2) * ρ) * S.toReal ≤ c / 2 := by
    have h1 : Tendsto (fun ρ : ℝ ↦ B₀ * C * Real.exp (-(c / 2) * ρ) * S.toReal) atTop
        (𝓝 (B₀ * C * 0 * S.toReal)) := by
      refine (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)).mul tendsto_const_nhds
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    rw [mul_zero, zero_mul] at h1
    obtain ⟨ρ, h2, h3⟩ := ((h1.eventually_le_const (half_pos hc)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨ρ, h3, h2⟩
  set Θ' : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C * Real.exp (-c * ‖x‖))
  have hΘ' : amalgamNorm Θ' < ∞ := amalgamNorm_exp_lt_top C hc
  obtain ⟨W₂, hW₂, hconv⟩ := exists_tsum_mul_le hW₀ hΘ' N
  set U₂ : Cn n → ℝ≥0∞ := fun x ↦ Θ' x + W₂ x
  have hU₂ : amalgamNorm U₂ < ∞ :=
    (amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hΘ', hW₂⟩)
  refine ⟨ρ, fun x ↦ ENNReal.ofReal (c / 2)⁻¹ * U₂ x, hρ0, ?_, fun p hcase ↦ ?_⟩
  · rw [amalgamNorm_const_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU₂
  set β : Λ → ℂ := fun a ↦ normKernel φ a p with hβ
  have hβn : ∀ a : Λ, ‖β a‖ ≤ C * Real.exp (-c * ‖(a : Cn n) - p‖) := by
    intro a
    simp only [hβ, normKernel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hb.2 _ _
  have hβC : ∀ a : Λ, ‖β a‖ ≤ (C.toNNReal : ℝ) := by
    intro a
    rw [Real.coe_toNNReal C hC.le]
    exact (hβn a).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2
      (by nlinarith [norm_nonneg ((a : Cn n) - p)])))
  have hβe : ∀ a : Λ, ‖β a‖ₑ ≤ Θ' ((a : Cn n) - p) := by
    intro a
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hβn a)
  obtain ⟨_, hsd, hsb⟩ := exists_tsum_envelope hN hφ.continuous hβC
    (fun a ↦ (hl₀m a).1) hW₀ hl₀W
  set G : Cn n → ℂ := fun z ↦ fockKernel φ z p * (Real.exp (-φ p) : ℂ) - ∑' a, β a * l₀ a z
    with hG
  have hGd : Differentiable ℂ G := ((differentiable_fockKernel hφ p).mul_const _).sub hsd
  have hG0 : ∀ b ∈ Λ, G b = 0 := by
    intro b hbΛ
    have h1 : ∑' a, β a * l₀ a b = β ⟨b, hbΛ⟩ * (Real.exp (φ b) : ℂ) := by
      rw [tsum_eq_single ⟨b, hbΛ⟩]
      · rw [hl₀v ⟨b, hbΛ⟩ ⟨b, hbΛ⟩, ite_eq_left rfl]
      · intro a ha
        rw [hl₀v a ⟨b, hbΛ⟩, ite_eq_right ha, mul_zero]
    have h2 : (Real.exp (-φ b - φ p) : ℂ) * (Real.exp (φ b) : ℂ) = (Real.exp (-φ p) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf
    simp only [hG, h1]
    simp only [hβ, normKernel]
    rw [mul_assoc, h2, sub_self]
  have hmain : ∀ z, ‖fockKernel φ z p * (Real.exp (-φ p) : ℂ)‖ * Real.exp (-φ z) =
      ‖fockKernel φ z p‖ * Real.exp (-φ z - φ p) := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
      ← Real.exp_add]
    ring_nf
  have hGU : ∀ z, ENNReal.ofReal (‖G z‖ * Real.exp (-φ z)) ≤ U₂ (z - p) := by
    intro z
    have h1 : ‖G z‖ * Real.exp (-φ z) ≤ ‖fockKernel φ z p‖ * Real.exp (-φ z - φ p) +
        ‖∑' a, β a * l₀ a z‖ * Real.exp (-φ z) := by
      rw [← hmain, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
    refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
    refine add_le_add (ENNReal.ofReal_le_ofReal (hb.2 z p)) ((hsb z).trans ?_)
    refine le_trans (tsum_le_tsum fun a ↦ ?_) (hconv _ hN z p)
    rw [mul_comm]
    exact mul_le_mul' le_rfl (hβe a)
  have hGp : c / 2 ≤ ‖G p‖ * Real.exp (-φ p) := by
    have h1 : c ≤ ‖fockKernel φ p p‖ * Real.exp (-φ p - φ p) := by
      refine (hb.1 p).trans ?_
      have e : -φ p - φ p = -2 * φ p := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (Real.exp_pos _).le
    have h2 : ‖∑' a, β a * l₀ a p‖ * Real.exp (-φ p) ≤ c / 2 := by
      have h3 : ∀ a : Λ, ‖β a‖ₑ * W₀ (p - a) ≤
          ENNReal.ofReal (B₀ * C * Real.exp (-(c / 2) * ρ)) * Θ ((a : Cn n) - p) := by
        intro a
        have h4 : ‖β a‖ ≤ C * Real.exp (-(c / 2) * ρ) *
            Real.exp (-(c / 2) * ‖(a : Cn n) - p‖) := by
          refine (hβn a).trans ?_
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
          nlinarith [mul_le_mul_of_nonneg_left (hcase a a.property).le (half_pos hc).le]
        calc ‖β a‖ₑ * W₀ (p - a) ≤ ENNReal.ofReal (C * Real.exp (-(c / 2) * ρ) *
              Real.exp (-(c / 2) * ‖(a : Cn n) - p‖)) * ENNReal.ofReal B₀ := by
              rw [← ofReal_norm, ENNReal.ofReal_coe_nnreal]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal h4) (hB₀ _)
          _ = _ := by
              simp only [Θ, one_mul]
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              ring_nf
      have h5 : ∑' a : Λ, ‖β a‖ₑ * W₀ (p - a) ≤
          ENNReal.ofReal (B₀ * C * Real.exp (-(c / 2) * ρ)) * S := by
        refine (tsum_le_tsum h3).trans ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (hCt Θ N _ hN p)
      have h6 := (hsb p).trans h5
      rw [← ENNReal.ofReal_toReal hStop, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
      exact h6.trans hρ
    have h7 : ‖fockKernel φ p p‖ * Real.exp (-φ p - φ p) ≤
        ‖G p‖ * Real.exp (-φ p) + ‖∑' a, β a * l₀ a p‖ * Real.exp (-φ p) := by
      rw [← hmain, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact norm_le_norm_sub_add _ _
    linarith
  obtain ⟨f, hfd, hf0, hfq, hfU⟩ := exists_peak_of_le hGd hG0 (half_pos hc) hGp hGU
  exact ⟨f, hfd, hf0, hfq, hfU⟩

end SD
