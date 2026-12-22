/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Amalgam
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Tools for Sjöstrand's lemma

The norm `lpE` of sequences with values in `[0, ∞]`, the hat windows, and a Neumann series for the
convolution inequality `a ≤ b + v ⋆ a`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace SD

/-! ## The norm of `ℓ^p` on `[0, ∞]`-valued sequences -/

section Lp

variable {ι : Type*} {p : ℝ≥0∞} {g g' : ι → ℝ≥0∞}

theorem lpE_mono (h : ∀ i, g i ≤ g' i) : lpE p g ≤ lpE p g' := by
  unfold lpE
  split_ifs
  · exact iSup_mono h
  · exact ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦
      ENNReal.rpow_le_rpow (h i) ENNReal.toReal_nonneg) (by positivity)

theorem lpE_add_le [Countable ι] (hp : 1 ≤ p) (g g' : ι → ℝ≥0∞) :
    lpE p (fun i ↦ g i + g' i) ≤ lpE p g + lpE p g' := by
  let : MeasurableSpace ι := ⊤
  simp only [lpE_eq_eLpNorm_count hp]
  exact eLpNorm_add_le hp

/-- A term is bounded by the `ℓ^p` norm. -/
theorem le_lpE (hp : 1 ≤ p) (g : ι → ℝ≥0∞) (i : ι) : g i ≤ lpE p g := by
  unfold lpE
  split_ifs with h
  · exact le_iSup g i
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' h
    rw [one_div, ENNReal.le_rpow_inv_iff hq]
    exact _root_.le_tsum (fun i ↦ g i ^ p.toReal) i

/-- The `ℓ^p` norm is at most the `ℓ^1` norm. -/
theorem lpE_le_tsum (hp : 1 ≤ p) (g : ι → ℝ≥0∞) : lpE p g ≤ ∑' i, g i := by
  unfold lpE
  split_ifs with h
  · exact iSup_le fun i ↦ _root_.le_tsum g i
  · have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono h hp
    have hq0 : 0 ≤ p.toReal - 1 := sub_nonneg.2 hq
    have hpow : ∀ a : ℝ≥0∞, a ^ p.toReal = a * a ^ (p.toReal - 1) := fun a ↦ by
      conv_lhs => rw [show p.toReal = 1 + (p.toReal - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq0, ENNReal.rpow_one]
    rw [one_div, ENNReal.rpow_inv_le_iff (zero_lt_one.trans_le hq), hpow (∑' i, g i),
      ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i ↦ ?_
    rw [hpow (g i)]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (_root_.le_tsum g i) hq0)

/-- Minkowski's integral inequality for `ℓ^p`. -/
theorem lpE_lintegral_le [Countable ι] {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [SFinite ν] (hp : 1 ≤ p) {F : β → ι → ℝ≥0∞} (hF : ∀ i, Measurable fun k ↦ F k i) :
    lpE p (fun i ↦ ∫⁻ k, F k i ∂ν) ≤ ∫⁻ k, lpE p (F k) ∂ν := by
  unfold lpE
  split_ifs with h
  · exact iSup_le fun i ↦ lintegral_mono fun k ↦ le_iSup (F k) i
  · have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono h hp
    let : MeasurableSpace ι := ⊤
    have hm : Measurable (Function.uncurry fun i k ↦ F k i) :=
      measurable_from_prod_countable_right fun i ↦ hF i
    have := TauCeti.lintegral_Lp_lintegral_le (μ := Measure.count) (ν := ν)
      (f := fun i k ↦ F k i) hm.aemeasurable hq
    simpa only [lintegral_count] using this

theorem measurable_lpE [Countable ι] {β : Type*} [MeasurableSpace β] (p : ℝ≥0∞)
    {F : β → ι → ℝ≥0∞} (hF : ∀ i, Measurable fun k ↦ F k i) :
    Measurable fun k ↦ lpE p (F k) := by
  unfold lpE
  split_ifs
  · exact Measurable.iSup hF
  · exact (Measurable.tsum fun i ↦ (hF i).pow_const _).pow_const _

end Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The hat windows -/

/-- The window `t ↦ (1 - ‖t‖/R)₊`. -/
def hat (R : ℝ) (t : E) : ℝ := max 0 (1 - ‖R⁻¹ • t‖)

theorem hat_nonneg (R : ℝ) (t : E) : 0 ≤ hat R t := le_max_left _ _

theorem hat_le_one (R : ℝ) (t : E) : hat R t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (norm_nonneg _))

@[simp]
theorem hat_zero (R : ℝ) : hat R (0 : E) = 1 := by simp [hat]

theorem hat_neg (R : ℝ) (t : E) : hat R (-t) = hat R t := by
  simp [hat, smul_neg]

theorem continuous_hat (R : ℝ) : Continuous (hat R : E → ℝ) :=
  continuous_const.max (continuous_const.sub (continuous_id.const_smul R⁻¹).norm)

theorem norm_inv_smul {R : ℝ} (hR : 0 < R) (t : E) : ‖R⁻¹ • t‖ = ‖t‖ / R := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]

theorem norm_lt_of_hat_ne_zero {R : ℝ} (hR : 0 < R) {t : E} (h : hat R t ≠ 0) : ‖t‖ < R := by
  by_contra h'
  refine h (max_eq_left (sub_nonpos.2 ?_))
  rwa [norm_inv_smul hR, one_le_div₀ hR, ← not_lt]

theorem abs_hat_sub_le_one (R : ℝ) (s t : E) : |hat R s - hat R t| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [hat_le_one R s, hat_nonneg R t],
    by linarith [hat_le_one R t, hat_nonneg R s]⟩

theorem abs_hat_sub_le {R : ℝ} (hR : 0 < R) (s t : E) : |hat R s - hat R t| ≤ ‖s - t‖ / R := by
  unfold hat
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← norm_inv_smul hR, smul_sub]
  exact abs_norm_sub_norm_le _ _

/-! ## Convolutions in `[0, ∞]` and the Neumann series -/

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- The convolution of `[0, ∞]`-valued functions. -/
def econv (f g : E → ℝ≥0∞) (l : E) : ℝ≥0∞ := ∫⁻ k, f (l - k) * g k

theorem measurable_econv {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (econv f g) :=
  Measurable.lintegral_prod_right' (f := fun q : E × E ↦ f (q.1 - q.2) * g q.2)
    ((hf.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd))

theorem lintegral_econv {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ l, econv f g l = (∫⁻ l, f l) * ∫⁻ l, g l := by
  have hm : Measurable fun q : E × E ↦ f (q.1 - q.2) * g q.2 :=
    (hf.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
  unfold econv
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∀ k, ∫⁻ l, f (l - k) * g k = (∫⁻ l, f l) * g k := fun k ↦ by
    rw [lintegral_mul_const _ (show Measurable fun l ↦ f (l - k) from
      hf.comp (measurable_sub_const k)), lintegral_sub_right_eq_self f k]
  simp only [h1]
  rw [lintegral_const_mul _ hg]

theorem econv_assoc {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : econv f (econv g h) = econv (econv f g) h := by
  funext l
  have hm : Measurable fun q : E × E ↦ f (l - q.1) * (g (q.1 - q.2) * h q.2) :=
    (hf.comp (measurable_fst.const_sub l)).mul
      ((hg.comp (measurable_fst.sub measurable_snd)).mul (hh.comp measurable_snd))
  unfold econv
  have h1 : ∀ k, f (l - k) * ∫⁻ m, g (k - m) * h m = ∫⁻ m, f (l - k) * (g (k - m) * h m) :=
    fun k ↦ (lintegral_const_mul _ (show Measurable fun m ↦ g (k - m) * h m from
      (hg.comp (measurable_id.const_sub k)).mul hh)).symm
  simp only [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun m ↦ ?_
  rw [← lintegral_sub_right_eq_self (fun k ↦ f (l - m - k) * g k) m]
  simp only [sub_sub_sub_cancel_right]
  rw [← lintegral_mul_const _ (show Measurable fun k ↦ f (l - k) * g (k - m) from
      (hf.comp (measurable_id.const_sub l)).mul (hg.comp (measurable_sub_const m)))]
  simp only [mul_assoc]

/-- **Neumann series.** If `∫ v ≤ 1/2`, then a bounded solution of `a ≤ b + v ⋆ a` satisfies
`a ≤ b + w ⋆ b`, where `∫ w ≤ 1` and `w` depends only on `v`. -/
theorem exists_econv_neumann {v : E → ℝ≥0∞} (hv : Measurable v) (hv2 : ∫⁻ x, v x ≤ 2⁻¹) :
    ∃ w : E → ℝ≥0∞, Measurable w ∧ ∫⁻ x, w x ≤ 1 ∧
      ∀ a b : E → ℝ≥0∞, Measurable a → Measurable b → (∃ M : ℝ≥0, ∀ l, a l ≤ M) →
        (∀ l, a l ≤ b l + econv v a l) → ∀ l, a l ≤ b l + econv w b l := by
  let u : ℕ → E → ℝ≥0∞ := fun n ↦ (fun f ↦ econv f v)^[n] v
  have hu0 : u 0 = v := rfl
  have husucc : ∀ n, u (n + 1) = econv (u n) v := fun n ↦
    Function.iterate_succ_apply' (fun f ↦ econv f v) n v
  have hum : ∀ n, Measurable (u n) := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih => rw [husucc]; exact measurable_econv ih hv
  have hui : ∀ n, ∫⁻ x, u n x ≤ 2⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa [hu0] using hv2
    | succ n ih =>
      rw [husucc, lintegral_econv (hum n) hv, pow_succ _ (n + 1)]
      exact mul_le_mul' ih hv2
  refine ⟨fun x ↦ ∑' n, u n x, Measurable.tsum hum, ?_,
    fun a b ha hb ⟨M, hM⟩ h l ↦ ?_⟩
  · rw [lintegral_tsum fun n ↦ (hum n).aemeasurable]
    refine (tsum_le_tsum hui).trans_eq ?_
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hsum : econv (fun x ↦ ∑' n, u n x) b l = ∑' n, econv (u n) b l := by
    unfold econv
    simp only [← ENNReal.tsum_mul_right]
    exact lintegral_tsum fun n ↦
      (((hum n).comp (measurable_id.const_sub l)).mul hb).aemeasurable
  have hiter : ∀ n, a l ≤ b l + ∑ m ∈ Finset.range n, econv (u m) b l + econv (u n) a l := by
    intro n
    induction n with
    | zero => simpa [hu0] using h l
    | succ n ih =>
      have hstep : econv (u n) a l ≤ econv (u n) b l + econv (u (n + 1)) a l := by
        rw [husucc, ← econv_assoc (hum n) hv ha]
        unfold econv
        rw [← lintegral_add_left (show Measurable fun k ↦ u n (l - k) * b k from
          ((hum n).comp (measurable_id.const_sub l)).mul hb)]
        refine lintegral_mono fun k ↦ ?_
        rw [← mul_add]
        exact mul_le_mul' le_rfl (h k)
      refine ih.trans ((add_le_add le_rfl hstep).trans_eq ?_)
      rw [Finset.sum_range_succ]
      ac_rfl
  have hrem : ∀ n, econv (u n) a l ≤ 2⁻¹ ^ (n + 1) * M := by
    intro n
    calc econv (u n) a l ≤ ∫⁻ k, u n (l - k) * M :=
          lintegral_mono fun k ↦ mul_le_mul' le_rfl (hM k)
      _ = (∫⁻ k, u n k) * M := by
        rw [lintegral_mul_const _ (show Measurable fun k ↦ u n (l - k) from
          (hum n).comp (measurable_id.const_sub l)), lintegral_sub_left_eq_self (u n) l]
      _ ≤ 2⁻¹ ^ (n + 1) * M := mul_le_mul' (hui n) le_rfl
  have hlim : Tendsto (fun n : ℕ ↦ b l + econv (fun x ↦ ∑' n, u n x) b l + 2⁻¹ ^ (n + 1) * M)
      atTop (𝓝 (b l + econv (fun x ↦ ∑' n, u n x) b l + 0 * M)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.coe_ne_top))
    exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).comp (tendsto_add_atTop_nat 1)
  rw [zero_mul, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n ↦ (hiter n).trans (add_le_add (add_le_add le_rfl ?_) (hrem n))
  rw [hsum]
  exact _root_.sum_le_tsum _

end SD
