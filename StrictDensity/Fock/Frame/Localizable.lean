/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Frame.Basic
public import StrictDensity.Abstract.Frame
public import StrictDensity.Abstract.WeakSets

/-!
# The localized frame of a weighted Fock space

The normalized reproducing kernels at the points of a fine net are a localized frame of `V²_φ`
whose reproducing kernel is `K~` and whose range spaces are `V^p_φ` (Proposition 7.7).

## Implementation notes

NOTEBOOK: the frame used in the paper does not work. The frame here consists of the kernels
`K~(·, γ)` at the points of a maximal `δ`-separated set with `δ` small; the lower frame bound
follows from the estimate of the oscillation of `|f| e^{-φ}`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ} {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-! ### The frame of normalized kernels -/

/-- The squares of the integrals over the unit balls are controlled by the square of the
function (Cauchy–Schwarz and Fubini). -/
private lemma lintegral_sq_setLIntegral_ball_le {h : Cn n → ℝ≥0∞} (hhm : Measurable h) :
    ∫⁻ z, (∫⁻ x in ball z 1, h x) ^ 2 ≤
      volume (ball (0 : Cn n) 1) ^ 2 * ∫⁻ x, h x ^ 2 := by
  set V₁ : ℝ≥0∞ := volume (ball (0 : Cn n) 1) with hV₁
  have : V₁ ≠ ∞ := measure_ball_lt_top.ne
  set I : Cn n → ℝ≥0∞ := fun z ↦ ∫⁻ x in ball z 1, h x
  have hcell : ∀ z : Cn n, I z ^ 2 ≤ V₁ * ∫⁻ x in ball z 1, h x ^ 2 := by
    intro z
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball z 1))
      Real.HolderConjugate.two_two hhm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul] at hH
    rw [Measure.addHaar_ball_center, ← hV₁] at hH
    have h2 := pow_le_pow_left hH 2
    rw [mul_pow, ← ENNReal.rpow_natCast ((∫⁻ x in ball z 1, h x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)),
      ← ENNReal.rpow_natCast (V₁ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
    norm_num at h2
    rwa [mul_comm]
  have hfub : ∫⁻ z, ∫⁻ x in ball z 1, h x ^ 2 = V₁ * ∫⁻ x, h x ^ 2 := by
    have h1 (z : Cn n) : ∫⁻ x in ball z 1, h x ^ 2 =
        ∫⁻ x, (ball x 1).indicator (fun _ ↦ h x ^ 2) z := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : dist x z < 1
      · rw [indicator_of_mem (mem_ball.2 hx), indicator_of_mem (mem_ball'.2 hx)]
      · rw [indicator_of_notMem (mt mem_ball.1 hx), indicator_of_notMem (mt mem_ball'.1 hx)]
    have hm2 : Measurable (Function.uncurry
        fun z x : Cn n ↦ (ball x 1).indicator (fun _ ↦ h x ^ 2) z) := by
      have : (Function.uncurry fun z x : Cn n ↦ (ball x 1).indicator (fun _ ↦ h x ^ 2) z) =
          {q : Cn n × Cn n | dist q.1 q.2 < 1}.indicator fun q ↦ h q.2 ^ 2 := by
        funext q
        by_cases hq : dist q.1 q.2 < 1
        · rw [Function.uncurry, indicator_of_mem (mem_ball.2 hq),
            indicator_of_mem (show q ∈ {q : Cn n × Cn n | dist q.1 q.2 < 1} from hq)]
        · rw [Function.uncurry, indicator_of_notMem (mt mem_ball.1 hq),
            indicator_of_notMem (show q ∉ {q : Cn n × Cn n | dist q.1 q.2 < 1} from hq)]
      rw [this]
      exact ((hhm.comp measurable_snd).pow_const 2).indicator
        (measurableSet_lt measurable_dist measurable_const)
    simp only [h1]
    rw [lintegral_lintegral_swap hm2.aemeasurable,
      ← lintegral_const_mul _ (hhm.pow_const 2)]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_indicator_const measurableSet_ball, Measure.addHaar_ball_center, mul_comm]
  refine (lintegral_mono hcell).trans_eq ?_
  rw [lintegral_const_mul' _ _ this, hfub, ← mul_assoc, sq]

/-- A function with small oscillation is controlled by its values on a fine net. -/
theorem lintegral_sq_le_of_oscillation {Γ : Set (Cn n)} [Countable Γ] {δ : ℝ}
    (hnet : ∀ z : Cn n, ∃ b ∈ Γ, dist z b < δ) {h : Cn n → ℝ≥0∞} (hhm : Measurable h)
    (hfin : ∫⁻ z, h z ^ 2 ≠ ∞) {e : ℝ≥0∞} (he : e * volume (ball (0 : Cn n) 1) ≤ 2⁻¹)
    (hosc : ∀ z w : Cn n, dist z w ≤ δ → h z ≤ h w + e * ∫⁻ x in ball z 1, h x) :
    ∫⁻ z, h z ^ 2 ≤ 4 * volume (ball (0 : Cn n) δ) * ∑' γ : Γ, h γ ^ 2 := by
  set V₁ : ℝ≥0∞ := volume (ball (0 : Cn n) 1)
  set V : ℝ≥0∞ := volume (ball (0 : Cn n) δ)
  set S : ℝ≥0∞ := ∑' γ : Γ, h γ ^ 2
  set I : Cn n → ℝ≥0∞ := fun z ↦ ∫⁻ x in ball z 1, h x with hI
  have hI2 : ∫⁻ z, I z ^ 2 ≤ V₁ ^ 2 * ∫⁻ x, h x ^ 2 :=
    lintegral_sq_setLIntegral_ball_le hhm
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat Γ
  set Q : Γ → Set (Cn n) := fun γ ↦
    ball (γ : Cn n) δ \ ⋃ γ' : Γ, ⋃ (_ : enc γ' < enc γ), ball (γ' : Cn n) δ
  have hQm (γ : Γ) : MeasurableSet (Q γ) :=
    measurableSet_ball.diff (.iUnion fun _ ↦ .iUnion fun _ ↦ measurableSet_ball)
  have hQd : Pairwise (Function.onFun Disjoint Q) := by
    intro a b hab
    refine disjoint_left.2 fun z ha hb ↦ ?_
    rcases lt_or_gt_of_ne (henc.ne hab) with hlt | hlt
    · exact hb.2 (mem_iUnion₂.2 ⟨a, hlt, ha.1⟩)
    · exact ha.2 (mem_iUnion₂.2 ⟨b, hlt, hb.1⟩)
  have hQu : ⋃ γ, Q γ = univ := by
    classical
    refine eq_univ_of_forall fun z ↦ ?_
    have hex : ∃ k, ∃ γ : Γ, enc γ = k ∧ z ∈ ball (γ : Cn n) δ := by
      obtain ⟨b, hb, hzb⟩ := hnet z
      exact ⟨_, ⟨b, hb⟩, rfl, hzb⟩
    obtain ⟨γ, hγ, hz⟩ := Nat.find_spec hex
    refine mem_iUnion.2 ⟨γ, hz, fun hc ↦ ?_⟩
    obtain ⟨γ', hlt, hz'⟩ := mem_iUnion₂.1 hc
    exact Nat.find_min hex (hγ ▸ hlt) ⟨γ', rfl, hz'⟩
  have hpt (γ : Γ) (z : Cn n) (hz : z ∈ Q γ) :
      h z ^ 2 ≤ 2 * h γ ^ 2 + 2 * (e ^ 2 * I z ^ 2) := by
    have h1 : h z ≤ h γ + e * I z := hosc z γ (mem_ball.1 hz.1).le
    have h3 := ENNReal.rpow_add_le_mul_rpow_add_rpow (h γ) (e * I z) (one_le_two : (1 : ℝ) ≤ 2)
    norm_num only [ENNReal.rpow_two, ENNReal.rpow_one] at h3
    refine (pow_le_pow_left h1 2).trans (h3.trans_eq ?_)
    ring
  have hmain : ∫⁻ z, h z ^ 2 ≤ 2 * V * S + (∫⁻ z, h z ^ 2) / 2 := by
    have hIm : Measurable I := by
      have h1 : I = fun z ↦ ∫⁻ x, {q : Cn n × Cn n | dist q.2 q.1 < 1}.indicator
          (fun q ↦ h q.2) (z, x) := by
        funext z
        rw [hI]
        simp only
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : dist x z < 1
        · rw [indicator_of_mem (mem_ball.2 hx),
            indicator_of_mem (show (z, x) ∈ {q : Cn n × Cn n | dist q.2 q.1 < 1} from hx)]
        · rw [indicator_of_notMem (mt mem_ball.1 hx),
            indicator_of_notMem (show (z, x) ∉ {q : Cn n × Cn n | dist q.2 q.1 < 1} from hx)]
      rw [h1]
      exact ((hhm.comp measurable_snd).indicator
        (measurableSet_lt (measurable_snd.dist measurable_fst)
          measurable_const)).lintegral_prod_right'
    have h1 : ∫⁻ z, h z ^ 2 = ∑' γ : Γ, ∫⁻ z in Q γ, h z ^ 2 := by
      rw [← lintegral_iUnion hQm hQd, hQu, setLIntegral_univ]
    have h2 (γ : Γ) : ∫⁻ z in Q γ, h z ^ 2 ≤
        2 * V * h γ ^ 2 + 2 * e ^ 2 * ∫⁻ z in Q γ, I z ^ 2 := by
      refine (setLIntegral_mono' (hQm γ) (hpt γ)).trans ?_
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul _ ((hIm.pow_const 2).const_mul _),
        lintegral_const_mul _ (hIm.pow_const 2)]
      refine add_le_add ?_ (le_of_eq (mul_assoc _ _ _).symm)
      have h3 : volume (Q γ) ≤ V :=
        (measure_mono sdiff_le).trans_eq (Measure.addHaar_ball_center _ _ _)
      calc 2 * h γ ^ 2 * volume (Q γ) ≤ 2 * h γ ^ 2 * V := mul_le_mul_right h3 _
        _ = 2 * V * h γ ^ 2 := by ring
    have h4 : 2 * e ^ 2 * V₁ ^ 2 ≤ 2⁻¹ := by
      calc 2 * e ^ 2 * V₁ ^ 2 = 2 * (e * V₁) ^ 2 := by ring
        _ ≤ 2 * (2⁻¹) ^ 2 := mul_le_mul_right (pow_le_pow_left he 2) _
        _ = 2⁻¹ := by
          rw [sq, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    calc ∫⁻ z, h z ^ 2
        ≤ ∑' γ : Γ, (2 * V * h γ ^ 2 + 2 * e ^ 2 * ∫⁻ z in Q γ, I z ^ 2) :=
          h1.le.trans (_root_.tsum_le_tsum h2)
      _ = 2 * V * S + 2 * e ^ 2 * ∫⁻ z, I z ^ 2 := by
          rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ← lintegral_iUnion hQm hQd, hQu, setLIntegral_univ]
      _ ≤ 2 * V * S + 2 * e ^ 2 * (V₁ ^ 2 * ∫⁻ x, h x ^ 2) := by gcongr
      _ ≤ 2 * V * S + (∫⁻ z, h z ^ 2) / 2 := by
          rw [← mul_assoc, ENNReal.div_eq_inv_mul]
          gcongr
  have hhalf : (∫⁻ z, h z ^ 2) / 2 ≤ 2 * V * S := by
    refine (ENNReal.add_le_add_iff_right (a := (∫⁻ z, h z ^ 2) / 2)
      (ENNReal.div_ne_top hfin two_ne_zero)).1 ?_
    rwa [ENNReal.add_halves]
  calc ∫⁻ z, h z ^ 2 = (∫⁻ z, h z ^ 2) / 2 * 2 :=
          (ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * V * S * 2 := mul_le_mul_left hhalf _
      _ = 4 * V * S := by ring

/-- The normalized kernels at the points of a fine net are a frame of `V²_φ`. -/
theorem exists_kernel_frame (hφ : IsWeight m M φ) :
    ∃ Γ : Set (Cn n), IsRelativelySeparated Γ ∧ ∃ A B : ℝ, 0 < A ∧ ∀ f ∈ fockSubmodule φ,
      ENNReal.ofReal (A * ‖f‖ ^ 2) ≤ ∑' γ : Γ, ‖∫ x, f x * conj (normKernel φ x γ)‖ₑ ^ 2 ∧
        ∑' γ : Γ, ‖∫ x, f x * conj (normKernel φ x γ)‖ₑ ^ 2 ≤ ENNReal.ofReal (B * ‖f‖ ^ 2) := by
  set V₁ : ℝ≥0∞ := volume (ball (0 : Cn n) 1) with hV₁
  have hV₁t : V₁ ≠ ∞ := measure_ball_lt_top.ne
  set ε : ℝ := 1 / (2 * (V₁.toReal + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ, hosc⟩ := exists_abs_sub_le n M hε0
  obtain ⟨Γ, -, hsep, hnet⟩ := exists_separated_net (univ : Set (Cn n)) hδ
  obtain ⟨N, hN⟩ := exists_encard_le_of_le_dist (E := Cn n) hδ
  have hrel : IsRelativelySeparated Γ := ⟨N, hN Γ hsep⟩
  have hcount : Γ.Countable := countable_of_encard_inter_ball_le (hN Γ hsep)
  have : Countable Γ := hcount.to_subtype
  set V : ℝ≥0∞ := volume (ball (0 : Cn n) δ)
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ hδ).ne'
  have hVr : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
  obtain ⟨CB, hCB⟩ := exists_bessel n M (p := 2) one_le_two
  refine ⟨Γ, hrel, 1 / (4 * V.toReal), ((CB : ℝ) * N) ^ 2, by positivity, fun f hf ↦ ?_⟩
  obtain ⟨g, hg, hfg⟩ := exists_memFock_of_mem_fockSubmodule hφ.continuous hf
  have hint (γ : Cn n) : ∫ x, f x * conj (normKernel φ x γ) = wt φ g γ := by
    rw [← inner_kHat hφ hg hfg γ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kHat hφ γ] with x hx
    rw [hx, RCLike.inner_apply]
  simp only [hint]
  set h : Cn n → ℝ≥0∞ := fun z ↦ ‖wt φ g z‖ₑ with hh
  have hhm : Measurable h := (continuous_wt hφ.continuous hg.1.continuous).eNorm.measurable
  have hnorm : ∫⁻ z, h z ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := by
    have h1 : ‖f‖ₑ = eLpNorm (wt φ g) 2 volume := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hfg]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, h1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (continuous_wt hφ.continuous hg.1.continuous).aestronglyMeasurable,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [hh]
  set S : ℝ≥0∞ := ∑' γ : Γ, h γ ^ 2
  constructor
  · -- lower bound
    have h4 : ∫⁻ z, h z ^ 2 ≤ 4 * V * S := by
      refine lintegral_sq_le_of_oscillation (Γ := Γ) (fun z ↦ ?_) hhm
        (hnorm ▸ ENNReal.ofReal_ne_top)
        (e := ENNReal.ofReal ε) ?_ fun z w hd ↦ ?_
      · exact hnet z (mem_univ _)
      · rw [← hV₁]
        conv_lhs => rw [← ENNReal.ofReal_toReal hV₁t]
        rw [← ENNReal.ofReal_mul hε0.le, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith [ENNReal.toReal_nonneg (a := V₁)]
      · have h2 := hosc m φ hφ g hg.1 z w hd
        simp only [hh, enorm_wt]
        refine le_trans ?_ (add_le_add le_rfl h2)
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        linarith [le_abs_self (‖g z‖ * Real.exp (-φ z) - ‖g w‖ * Real.exp (-φ w))]
    rw [hnorm] at h4
    have h5 : ENNReal.ofReal (1 / (4 * V.toReal)) = (4 * V)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal hVt, ENNReal.ofReal_ofNat]
    rw [ENNReal.ofReal_mul (by positivity), h5]
    exact (ENNReal.inv_mul_le_iff (mul_ne_zero four_ne_zero hV0)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hVt)).2 h4
  · -- upper bound
    have h1 := hCB m φ hφ Γ N (hN Γ hsep) g hg.1.differentiableOn
    have h2 : ∑' a : Γ, ENNReal.ofReal (‖g a‖ * Real.exp (-φ a)) ^ (2 : ℝ) = S := by
      refine tsum_congr fun a ↦ ?_
      rw [hh, ENNReal.rpow_two]
      simp only [enorm_wt]
    have h3 : ∫⁻ w in thickening 1 Γ, ENNReal.ofReal (‖g w‖ * Real.exp (-φ w)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [← hnorm]
      refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun w ↦ ?_)
      rw [hh, ENNReal.rpow_two]
      simp only [enorm_wt]
    rw [h2] at h1
    have h6 := h1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow h3 (by norm_num)) _)
    have h7 := ENNReal.rpow_le_rpow h6 (zero_le_two (α := ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one, ENNReal.rpow_one,
      ENNReal.rpow_two] at h7
    refine h7.trans_eq ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (p := (CB : ℝ) * N) (by positivity),
      ENNReal.ofReal_mul (p := (CB : ℝ)) CB.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast]

/-- The reproducing kernel of a localized frame of `V²_φ` is the normalized kernel. -/
theorem eq_normKernel_of_isLocFrame (hφ : IsWeight m M φ) {Γ : Set (Cn n)}
    (hrel : IsRelativelySeparated Γ) {Θ' : Cn n → ℝ≥0∞} {F G : Γ → Cn n → ℂ}
    {K : Cn n → Cn n → ℂ} (hK : IsLocFrame Γ Θ' F G K) (hF : ∀ γ x, F γ x = normKernel φ x γ)
    (hKV : ∀ f ∈ fockSubmodule φ, ∀ᵐ x, f x = ∫ z, K x z * f z) : K = normKernel φ := by
  obtain ⟨c, C, hc, hC, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨-, hdec⟩ := hker φ hφ
  -- the kernel of the localized space is the normalized kernel
  obtain ⟨CΘ, hCΘ⟩ := exists_forall_le_of_amalgamNorm_lt_top hK.amalgamNorm_lt_top
  have hKle (x z : Cn n) : ‖K x z‖ ≤ CΘ := by
    have := (hK.norm_kernel_le x z).trans (hCΘ _)
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff CΘ.coe_nonneg] at this
  have hKc := hK.continuous_kernel
  have h1 (w x : Cn n) : normKernel φ x w = ∫ z, K x z * normKernel φ z w := by
    have hcw : Continuous fun z ↦ normKernel φ z w :=
      (continuous_normKernel hφ).comp (continuous_id.prodMk continuous_const)
    have hae : ∀ᵐ y, normKernel φ y w = ∫ z, K y z * normKernel φ z w := by
      filter_upwards [hKV _ (kHat_mem hφ w), coeFn_kHat hφ w] with y hy hy'
      rw [← hy', hy]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_kHat hφ w] with z hz
      rw [hz]
    have hcont : Continuous fun y ↦ ∫ z, K y z * normKernel φ z w := by
      rw [continuous_iff_continuousAt]
      intro x₀
      have hint : Integrable fun z ↦ (sup1 Θ' (x₀ - z)).toReal * C := by
        refine (integrable_toReal_of_lintegral_ne_top
          ((measurable_sup1 Θ').comp (measurable_const.sub measurable_id)).aemeasurable
          ?_).mul_const C
        have h := lintegral_sub_left_eq_self (μ := volume) (sup1 Θ') x₀
        rw [← amalgamNorm_eq] at h
        exact fun h' ↦ hK.amalgamNorm_lt_top.ne (h.symm.trans h')
      refine continuousAt_of_dominated
        (bound := fun z ↦ (sup1 Θ' (x₀ - z)).toReal * C) (.of_forall fun y ↦ ?_) ?_ hint
        (.of_forall fun z ↦ ?_)
      · exact ((hKc.comp (continuous_const.prodMk continuous_id)).mul hcw).aestronglyMeasurable
      · filter_upwards [ball_mem_nhds x₀ one_pos] with y hy
        refine .of_forall fun z ↦ ?_
        rw [norm_mul]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) ENNReal.toReal_nonneg
        · have h2 : ‖K y z‖ₑ ≤ sup1 Θ' (x₀ - z) := by
            refine (hK.norm_kernel_le y z).trans (le_sup1_of_mem_ball Θ' ?_)
            rwa [mem_ball, dist_sub_right]
          have h3 : sup1 Θ' (x₀ - z) ≠ ∞ :=
            ((iSup₂_le fun u _ ↦ hCΘ u).trans_lt ENNReal.coe_lt_top).ne
          have := ENNReal.toReal_mono h3 h2
          rwa [toReal_eNorm] at this
        · refine (hdec z w).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2 ?_))
          have := mul_nonneg hc.le (norm_nonneg (z - w))
          linarith
      · exact ((hKc.comp (continuous_id.prodMk continuous_const)).mul
          continuous_const).continuousAt
    exact congrFun (Measure.eq_of_ae_eq hae hcw hcont) x
  have h2 (x w : Cn n) : K x w = ∫ z, K x z * normKernel φ z w := by
    obtain ⟨g, hg, hgK⟩ : ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ ∀ z, K z x = wt φ g z := by
      have hG (γ : Γ) : ‖conj (G γ x)‖ ≤ CΘ := by
        rw [RCLike.norm_conj]
        have := (hK.norm_right_le γ x).trans (hCΘ _)
        rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff CΘ.coe_nonneg] at this
      obtain ⟨g, hg, h⟩ := exists_differentiable_tsum_normKernel hφ hrel _ hG
      refine ⟨g, hg, fun z ↦ ?_⟩
      rw [← h z, hK.kernel_eq]
      refine tsum_congr fun γ ↦ ?_
      rw [hF, mul_comm]
    have hmem : MemLp (fun z ↦ K z x) 2 volume := by
      have hb : MemLp (fun z ↦ K z x) ∞ volume :=
        memLp_top_of_bound (hKc.comp
          (continuous_id.prodMk continuous_const)).aestronglyMeasurable CΘ
          (.of_forall fun z ↦ hKle z x)
      have h1 : Integrable fun z ↦ K z x := by
        refine ⟨hb.aestronglyMeasurable, ?_⟩
        refine lt_of_le_of_lt (lintegral_mono fun z ↦ hK.norm_kernel_le z x) ?_
        rw [lintegral_sub_right_eq_self Θ' x]
        exact (lintegral_le_amalgamNorm _).trans_lt hK.amalgamNorm_lt_top
      refine (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).2 ?_
      refine (h1.norm.const_mul (CΘ : ℝ)).mono'
        (hb.aestronglyMeasurable.norm.pow 2) (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), sq]
      exact mul_le_mul_of_nonneg_right (hKle z x) (norm_nonneg _)
    have hg2 : MemFock φ 2 g := by
      refine memFock_two_of_memLp hφ.continuous hg ?_
      exact hmem.ae_eq (.of_forall fun z ↦ hgK z)
    have h3 : hmem.toLp _ =ᵐ[volume] wt φ g :=
      hmem.coeFn_toLp.trans (.of_forall hgK)
    have h4 := inner_kHat hφ hg2 h3 w
    rw [← hgK w, L2.inner_def] at h4
    have h5 : K w x = ∫ z, normKernel φ w z * K z x := by
      rw [← h4]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_kHat hφ w, hmem.coeFn_toLp] with z hz hz'
      rw [hz, hz', RCLike.inner_apply, ← normKernel_conj hφ z w, mul_comm]
    rw [hK.kernel_conj w x, h5, ← integral_conj]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [map_mul]
    rw [← normKernel_conj hφ w z, ← hK.kernel_conj z x, mul_comm]
  funext x w
  rw [h2 x w, ← h1 w x]

/-- The normalized kernels at the points of a fine net are a localized frame of `V²_φ`, and the
reproducing kernel of the localized space is `K~`; consequently its range spaces are the spaces
`V^p_φ`. -/
theorem exists_frame_data (hφ : IsWeight m M φ) :
    ∃ (Γ : Set (Cn n)) (Θ : Cn n → ℝ≥0∞) (F : Γ → Cn n → ℂ),
      IsLocalizedFrame (fockSubmodule φ) Γ Θ F ∧
      (∃ (Θ' : Cn n → ℝ≥0∞) (G : Γ → Cn n → ℂ), IsLocFrame Γ Θ' F G (normKernel φ)) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → rangeSpace F p = wtSpace φ p := by
  obtain ⟨c, C, hc, -, hker⟩ := exists_normKernel_bounds n hφ.pos M
  obtain ⟨-, hdec⟩ := hker φ hφ
  obtain ⟨Γ, hrel, hframe⟩ := exists_kernel_frame hφ
  set F : Γ → Cn n → ℂ := fun γ x ↦ normKernel φ x γ
  have hFc (γ : Γ) : Continuous (F γ) :=
    (continuous_normKernel hφ).comp (continuous_id.prodMk continuous_const)
  have hloc : IsLocalizedFrame (fockSubmodule φ) Γ (expEnv C c) F :=
    { isClosed := isClosed_fockSubmodule hφ
      relativelySeparated := hrel
      amalgamNorm_lt_top := amalgamNorm_expEnv_lt_top C hc
      continuous := hFc
      norm_le := fun γ x ↦ enorm_le_expEnv (hdec x γ)
      mem := fun γ ↦ by
        have hmem : MemLp (F γ) 2 volume := (Lp.memLp _).ae_eq (coeFn_kHat hφ γ)
        refine ⟨hmem, kfun φ γ, differentiable_kfun hφ γ, ?_⟩
        filter_upwards [hmem.coeFn_toLp] with x hx
        exact hx.trans (congrFun (wt_kfun (γ : Cn n)) x).symm
      frame := hframe }
  obtain ⟨Θ', G, K, hK, hKV⟩ := hloc.exists_isLocFrame
  have hKK : K = normKernel φ := eq_normKernel_of_isLocFrame hφ hrel hK (fun _ _ ↦ rfl) hKV
  subst hKK
  refine ⟨Γ, expEnv C c, F, hloc, ⟨Θ', G, hK⟩, fun p hp ↦ ?_⟩
  ext f
  constructor
  · intro hf
    obtain ⟨-, hfp, -⟩ := (hK.mem_rangeSpace_iff hp).1 hf
    obtain ⟨a, ha, hfa⟩ := hf
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hb (γ : Γ) : ‖a γ‖ ≤ (lpNorm p a).toReal := by
      have h3 : ‖a γ‖ₑ ≤ lpNorm p a := by
        have := Fact.mk hp
        have h4 := lp.norm_apply_le_norm hp0 (⟨a, memℓp_of_lpNorm_lt_top hp0 ha⟩ :
          lp (fun _ : Γ ↦ ℂ) p) γ
        rw [show lpNorm p a = ‖(⟨a, memℓp_of_lpNorm_lt_top hp0 ha⟩ : lp (fun _ : Γ ↦ ℂ) p)‖ₑ from
          lpNorm_eq_enorm (p := p) ⟨a, memℓp_of_lpNorm_lt_top hp0 ha⟩, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h4
      have := ENNReal.toReal_mono ha.ne h3
      rwa [toReal_eNorm] at this
    obtain ⟨g, hg, h⟩ := exists_differentiable_tsum_normKernel hφ hrel a hb
    have hfg : f = wt φ g := funext fun x ↦ (hfa x).trans (h x)
    refine ⟨g, ⟨hg, ?_⟩, hfg⟩
    rw [fockNorm_eq_eLpNorm_wt hφ.continuous hg.continuous, ← hfg]
    exact hfp
  · rintro ⟨g, hg, rfl⟩
    refine (hK.mem_rangeSpace_iff hp).2
      ⟨continuous_wt hφ.continuous hg.1.continuous, ?_, fun x ↦ ?_⟩
    · rw [← fockNorm_eq_eLpNorm_wt hφ.continuous hg.1.continuous]
      exact hg.2
    · rw [wt, MemFock.reproduces hφ hp hg x, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have h3 : normKernel φ x z =
          conj (fockKernel φ z x) * (Real.exp (-φ x - φ z) : ℂ) := by
        rw [normKernel, fockKernel_conj hφ z x]
      have h4 : (Real.exp (-2 * φ z) : ℂ) * (Real.exp (-φ x) : ℂ) =
          (Real.exp (-φ x - φ z) : ℂ) * (Real.exp (-φ z) : ℂ) := by
        rw [← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add]
        ring_nf
      simp only [h3, wt]
      linear_combination (g z * conj (fockKernel φ z x)) * h4

end SD
