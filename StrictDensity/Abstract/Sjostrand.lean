/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Sjostrand.Tools

/-!
# Sjöstrand's form of Wiener's lemma

A localized matrix which is bounded below on `ℓ^p` for one `p` satisfies a pointwise estimate with
an envelope that depends only on the data; hence it is bounded below on `ℓ^q` for all `q`.

## Implementation notes

* The sequence norms, the hat windows `hat R` and the Neumann series are in
  `StrictDensity.Abstract.Sjostrand.Tools`.
* The envelope is first made even (`Θ t + Θ (-t)`), so that the bounds of the row sums of the
  commutator follow from the bounds of the column sums.
* The Neumann series is that of the convolution operator `f ↦ v ⋆ₗ f` (`lconvolution`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

universe u v

/-! ## The Schur bounds of the commutator -/

/-- The part of `Θ` that is seen by the commutator at distances small compared with `R`. -/
def nearPart (Θ : E → ℝ≥0∞) (R : ℝ) (t : E) : ℝ≥0∞ :=
  Θ t * ENNReal.ofReal (min 1 (‖t‖ / R))

/-- The integral of the local supremum of `Θ` over the ball of radius `3R` around `t`. -/
def ballPart (Θ : E → ℝ≥0∞) (R : ℝ) (t : E) : ℝ≥0∞ :=
  ∫⁻ u in ball t (3 * R), sup1 Θ u

/-- The bound of the row and column sums of the blocks of the commutator. -/
def commBound (Θ : E → ℝ≥0∞) (R : ℝ) (C : ℝ≥0∞) (t : E) : ℝ≥0∞ :=
  C * ((closedBall (0 : E) (4 * R)).indicator (fun _ ↦ amalgamNorm (nearPart Θ R)) t +
    (closedBall (0 : E) (4 * R))ᶜ.indicator (fun t ↦ ballPart Θ R t + ballPart Θ R (-t)) t)

/-- `ballPart Θ R` is measurable, for any `Θ`. -/
theorem measurable_ballPart (Θ : E → ℝ≥0∞) (R : ℝ) : Measurable (ballPart Θ R) := by
  have hs : MeasurableSet {q : E × E | dist q.2 q.1 < 3 * R} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have h := Measurable.lintegral_prod_right' (ν := volume)
    (f := {q : E × E | dist q.2 q.1 < 3 * R}.indicator fun q ↦ sup1 Θ q.2)
    (((measurable_sup1 Θ).comp measurable_snd).indicator hs)
  have heq : ballPart Θ R = fun t ↦
      ∫⁻ u, {q : E × E | dist q.2 q.1 < 3 * R}.indicator (fun q ↦ sup1 Θ q.2) (t, u) := by
    funext t
    rw [ballPart, ← lintegral_indicator measurableSet_ball]
    rfl
  rw [heq]
  exact h

/-- `commBound Θ R C` is measurable, for any `Θ`. -/
theorem measurable_commBound (Θ : E → ℝ≥0∞) (R : ℝ) (C : ℝ≥0∞) :
    Measurable (commBound Θ R C) :=
  ((measurable_const.indicator measurableSet_closedBall).add
    (((measurable_ballPart Θ R).add ((measurable_ballPart Θ R).comp measurable_neg)).indicator
      measurableSet_closedBall.compl)).const_mul C

/-- The near part tends to zero in the amalgam norm. -/
theorem tendsto_amalgamNorm_nearPart {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) :
    Tendsto (fun R ↦ amalgamNorm (nearPart Θ R)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_forall_le_of_amalgamNorm_lt_top hΘ
  have hM' : ∀ u, sup1 Θ u ≠ ∞ := fun u ↦
    ((iSup₂_le fun y _ ↦ hM y).trans_lt ENNReal.coe_lt_top).ne
  have hle : ∀ R : ℝ, 0 < R → ∀ u, sup1 (nearPart Θ R) u ≤
      sup1 Θ u * ENNReal.ofReal (min 1 ((‖u‖ + 1) / R)) := by
    refine fun R hR u ↦ iSup₂_le fun y hy ↦ mul_le_mul' (le_sup1_of_mem_ball Θ hy) ?_
    refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl (div_le_div_of_nonneg_right ?_ hR.le))
    have h1 : ‖y‖ - ‖u‖ ≤ 1 := by
      refine (norm_sub_norm_le y u).trans ?_
      rw [← dist_eq_norm]
      exact (mem_ball.1 hy).le
    linarith
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun R u ↦ sup1 (nearPart Θ R) u) (f := fun _ ↦ 0) (sup1 Θ)
    (Eventually.of_forall fun R ↦ measurable_sup1 _)
    (by
      filter_upwards [eventually_gt_atTop 0] with R hR
      refine ae_of_all _ fun u ↦ (hle R hR u).trans ?_
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (min_le_left _ _)))
    hΘ.ne
    (ae_of_all _ fun u ↦ by
      have h0 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (min 1 ((‖u‖ + 1) / R))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ ↦ min 1 ((‖u‖ + 1) / R)) atTop (𝓝 (min 1 0)) :=
          tendsto_const_nhds.min (tendsto_const_nhds.div_atTop tendsto_id)
        rw [min_eq_right zero_le_one] at h1
        simpa using ENNReal.tendsto_ofReal h1
      have h2 := ENNReal.Tendsto.const_mul h0 (Or.inr (hM' u))
      rw [mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_gt_atTop 0] with R hR using hle R hR u)
  simpa only [amalgamNorm_eq, lintegral_zero] using h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The tails of the integral of the local supremum tend to zero. -/
theorem tendsto_setLIntegral_sup1_tail {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) :
    Tendsto (fun R : ℝ ↦ ∫⁻ u in (closedBall (0 : E) R)ᶜ, sup1 Θ u) atTop (𝓝 0) := by
  have h : ∀ R : ℝ, (closedBall (0 : E) R)ᶜ = {u | R < ‖u‖} := fun R ↦ by
    ext u
    simp
  simp only [h]
  exact tendsto_setLIntegral_norm_gt (measurable_sup1 Θ) hΘ.ne

/-- The integral of the bound of the blocks, divided by the integral of a window, is small. -/
theorem lintegral_commBound_le (Θ : E → ℝ≥0∞) {R : ℝ} (hR : 0 < R) (C : ℝ≥0∞) :
    ∫⁻ t, commBound Θ R C t ≤
      C * ENNReal.ofReal (R ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) *
        (ENNReal.ofReal (4 ^ Module.finrank ℝ E) * amalgamNorm (nearPart Θ R) +
          2 * ENNReal.ofReal (3 ^ Module.finrank ℝ E) *
            ∫⁻ u in (closedBall (0 : E) R)ᶜ, sup1 Θ u) := by
  set d := Module.finrank ℝ E
  set T := ∫⁻ u in (closedBall (0 : E) R)ᶜ, sup1 Θ u with hT
  set S := (closedBall (0 : E) (4 * R))ᶜ with hS
  have hSm : MeasurableSet S := measurableSet_closedBall.compl
  have hball : ∫⁻ t in S, ballPart Θ R t ≤
      ENNReal.ofReal (R ^ d) * volume (ball (0 : E) 1) * (ENNReal.ofReal (3 ^ d) * T) := by
    have hm : Measurable fun q : E × E ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 *
        (ball q.1 (3 * R)).indicator (sup1 Θ) q.2 := by
      refine ((measurable_const.indicator hSm).comp measurable_fst).mul ?_
      exact ((measurable_sup1 Θ).comp measurable_snd).indicator
        (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const :
          IsOpen {q : E × E | dist q.2 q.1 < 3 * R}).measurableSet
    have h1 : ∫⁻ t in S, ballPart Θ R t = ∫⁻ t, ∫⁻ u, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
        (ball t (3 * R)).indicator (sup1 Θ) u := by
      rw [← lintegral_indicator hSm]
      refine lintegral_congr fun t ↦ ?_
      rw [lintegral_const_mul _ ((measurable_sup1 Θ).indicator measurableSet_ball),
        lintegral_indicator measurableSet_ball, ← ballPart]
      by_cases ht : t ∈ S <;> simp [ht]
    have h2 : ∀ u, ∫⁻ t, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
        (ball t (3 * R)).indicator (sup1 Θ) u ≤
        (closedBall (0 : E) R)ᶜ.indicator (sup1 Θ) u * volume (ball u (3 * R)) := by
      intro u
      rw [← lintegral_indicator_const measurableSet_ball]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht : t ∈ S
      swap
      · simp [ht]
      by_cases hu : u ∈ ball t (3 * R)
      swap
      · simp [hu]
      have htu : t ∈ ball u (3 * R) := mem_ball_comm.1 hu
      have huR : u ∈ (closedBall (0 : E) R)ᶜ := by
        rw [hS, mem_compl_iff, mem_closedBall_zero_iff, not_le] at ht
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        rw [mem_ball, dist_eq_norm] at htu
        have := norm_le_insert' t u
        linarith
      simp [ht, hu, htu, huR]
    rw [h1, lintegral_lintegral_swap hm.aemeasurable]
    refine (lintegral_mono h2).trans_eq ?_
    have h3 : ∀ u : E, volume (ball u (3 * R)) =
        ENNReal.ofReal (R ^ d) * volume (ball (0 : E) 1) * ENNReal.ofReal (3 ^ d) := fun u ↦ by
      rw [Measure.addHaar_ball_of_pos volume u (by positivity), mul_pow,
        ENNReal.ofReal_mul (by positivity)]
      ring
    simp only [h3]
    rw [lintegral_mul_const _ ((measurable_sup1 Θ).indicator measurableSet_closedBall.compl),
      lintegral_indicator measurableSet_closedBall.compl, ← hT]
    ring
  have hneg : ∫⁻ t in S, ballPart Θ R (-t) = ∫⁻ t in S, ballPart Θ R t := by
    rw [← lintegral_indicator hSm, ← lintegral_indicator hSm,
      ← lintegral_neg_eq_self (μ := volume) (S.indicator (ballPart Θ R))]
    refine lintegral_congr fun t ↦ ?_
    have : -t ∈ S ↔ t ∈ S := by simp [hS]
    by_cases ht : t ∈ S <;> simp [ht, this]
  have hvol : volume (closedBall (0 : E) (4 * R)) =
      ENNReal.ofReal (R ^ d) * volume (ball (0 : E) 1) * ENNReal.ofReal (4 ^ d) := by
    rw [Measure.addHaar_closedBall volume (0 : E) (by positivity), mul_pow,
      ENNReal.ofReal_mul (by positivity)]
    ring
  have hm1 : Measurable fun t ↦ (closedBall (0 : E) (4 * R)).indicator
      (fun _ ↦ amalgamNorm (nearPart Θ R)) t := measurable_const.indicator measurableSet_closedBall
  have hm2 : Measurable fun t ↦
      S.indicator (fun t ↦ ballPart Θ R t + ballPart Θ R (-t)) t :=
    ((measurable_ballPart Θ R).add ((measurable_ballPart Θ R).comp measurable_neg)).indicator hSm
  unfold commBound
  rw [← hS, lintegral_const_mul _ (show Measurable fun t ↦ (closedBall (0 : E) (4 * R)).indicator
      (fun _ ↦ amalgamNorm (nearPart Θ R)) t +
      S.indicator (fun t ↦ ballPart Θ R t + ballPart Θ R (-t)) t from hm1.add hm2),
    lintegral_add_left hm1,
    lintegral_indicator_const measurableSet_closedBall, lintegral_indicator hSm,
    lintegral_add_left (measurable_ballPart Θ R), hneg, hvol, ← two_mul]
  calc C * (amalgamNorm (nearPart Θ R) *
          (ENNReal.ofReal (R ^ d) * volume (ball (0 : E) 1) * ENNReal.ofReal (4 ^ d)) +
          2 * ∫⁻ t in S, ballPart Θ R t)
      ≤ C * (amalgamNorm (nearPart Θ R) *
          (ENNReal.ofReal (R ^ d) * volume (ball (0 : E) 1) * ENNReal.ofReal (4 ^ d)) +
          2 * (ENNReal.ofReal (R ^ d) * volume (ball (0 : E) 1) *
            (ENNReal.ofReal (3 ^ d) * T))) := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- Far from the diagonal, a block of the commutator only sees `Θ` near `l - k`. -/
theorem commutator_far {R : ℝ} (hR : 0 < R) {l k a b : E} (hlk : 4 * R < ‖l - k‖)
    (hkb : ‖k - b‖ < R) (h : hat R (l - b) - hat R (l - a) ≠ 0) :
    a - b ∈ ball (l - k) (2 * R) := by
  have hb : hat R (l - b) = 0 := by
    by_contra hb
    have h1 := norm_lt_of_hat_ne_zero hR hb
    have h2 : ‖l - k‖ ≤ ‖l - b‖ + ‖k - b‖ := by
      rw [← norm_sub_rev b k]
      exact norm_sub_le_norm_sub_add_norm_sub l b k
    linarith
  have ha : hat R (l - a) ≠ 0 := by simpa [hb] using h
  have h1 := norm_lt_of_hat_ne_zero hR ha
  rw [mem_ball, dist_eq_norm, show a - b - (l - k) = (k - b) - (l - a) by abel]
  calc ‖k - b - (l - a)‖ ≤ ‖k - b‖ + ‖l - a‖ := norm_sub_le _ _
    _ < 2 * R := by linarith

variable (E) in
/-- **Schur bounds for the blocks of the commutator.** -/
theorem exists_commutator_schur :
    ∃ C : ℝ≥0, ∀ (Θ : E → ℝ≥0∞), (∀ t, Θ (-t) = Θ t) → ∀ (R : ℝ), 1 ≤ R → ∀ (N : ℕ)
      {I : Type u} {J : Type v} (x : I → E) (y : J → E), IsRelSep N x → IsRelSep N y →
      ∀ l k : E,
      let T : I → J → ℝ≥0∞ := fun i j ↦ Θ (x i - y j) *
        ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * (ball k R).indicator 1 (y j)
      (∀ i, ∑' j, T i j ≤ commBound Θ R (C * N) (l - k)) ∧
        ∀ j, ∑' i, T i j ≤ commBound Θ R (C * N) (l - k) := by
  obtain ⟨C1, h1⟩ := exists_tsum_le.{u} E
  obtain ⟨C2, h2⟩ := exists_tsum_le.{v} E
  obtain ⟨C3, h3⟩ := exists_tsum_indicator_le.{u} E
  obtain ⟨C4, h4⟩ := exists_tsum_indicator_le.{v} E
  refine ⟨C1 + C2 + C3 + C4, fun Θ hΘ R hR N {I J} x y hx hy l k ↦ ?_⟩
  intro T
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hC : ∀ C' : ℝ≥0, C' ≤ C1 + C2 + C3 + C4 →
      (C' : ℝ≥0∞) * N ≤ ((C1 + C2 + C3 + C4 : ℝ≥0) : ℝ≥0∞) * N :=
    fun C' h ↦ mul_le_mul' (ENNReal.coe_le_coe.2 h) le_rfl
  have hC1 : C1 ≤ C1 + C2 + C3 + C4 := le_add_right (le_add_right (le_add_right le_rfl))
  have hC2 : C2 ≤ C1 + C2 + C3 + C4 := le_add_right (le_add_right (le_add_left le_rfl))
  have hC3 : C3 ≤ C1 + C2 + C3 + C4 := le_add_right (le_add_left le_rfl)
  have hC4 : C4 ≤ C1 + C2 + C3 + C4 := le_add_left le_rfl
  have hind : ∀ j, (ball k R).indicator (1 : E → ℝ≥0∞) (y j) ≤ 1 := fun j ↦
    indicator_le_self' (fun _ _ ↦ zero_le) _
  by_cases hlk : ‖l - k‖ ≤ 4 * R
  · have hmem : l - k ∈ closedBall (0 : E) (4 * R) := mem_closedBall_zero_iff.2 hlk
    have hV : commBound Θ R (((C1 + C2 + C3 + C4 : ℝ≥0) : ℝ≥0∞) * N) (l - k) =
        ((C1 + C2 + C3 + C4 : ℝ≥0) : ℝ≥0∞) * N * amalgamNorm (nearPart Θ R) := by
      rw [commBound, indicator_of_mem hmem, indicator_of_notMem (not_not_intro hmem), add_zero]
    have hT : ∀ i j, T i j ≤ nearPart Θ R (x i - y j) := by
      intro i j
      refine (mul_le_of_le_one_right' (hind j)).trans (mul_le_mul' le_rfl ?_)
      refine ENNReal.ofReal_le_ofReal (le_min (abs_sub_le_of_nonneg_of_le (hat_nonneg _ _)
        (hat_le_one _ _) (hat_nonneg _ _) (hat_le_one _ _)) ?_)
      refine (abs_hat_sub_le hR0 _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_left]
    have heven : ∀ t, nearPart Θ R (-t) = nearPart Θ R t := fun t ↦ by
      simp only [nearPart, hΘ, norm_neg]
    rw [hV]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · refine (tsum_le_tsum fun j ↦ (hT i j).trans_eq ?_).trans
        ((h2 (nearPart Θ R) N y hy (x i)).trans (mul_le_mul' (hC C2 hC2) le_rfl))
      rw [← heven, neg_sub]
    · exact (tsum_le_tsum fun i ↦ hT i j).trans
        ((h1 (nearPart Θ R) N x hx (y j)).trans (mul_le_mul' (hC C1 hC1) le_rfl))
  · have hmem : l - k ∉ closedBall (0 : E) (4 * R) := by rwa [mem_closedBall_zero_iff]
    have hV : commBound Θ R (((C1 + C2 + C3 + C4 : ℝ≥0) : ℝ≥0∞) * N) (l - k) =
        ((C1 + C2 + C3 + C4 : ℝ≥0) : ℝ≥0∞) * N *
          (ballPart Θ R (l - k) + ballPart Θ R (-(l - k))) := by
      rw [commBound, indicator_of_notMem hmem, indicator_of_mem (mem_compl hmem), zero_add]
    have hT : ∀ i j, T i j ≤ (ball (l - k) (2 * R)).indicator Θ (x i - y j) := by
      intro i j
      by_cases hj : y j ∈ ball k R
      swap
      · simp [T, hj]
      by_cases h0 : hat R (l - y j) - hat R (l - x i) = 0
      · simp [T, h0]
      have hmem' : x i - y j ∈ ball (l - k) (2 * R) := by
        refine commutator_far hR0 (not_le.1 hlk) ?_ h0
        rwa [mem_ball', dist_eq_norm] at hj
      rw [indicator_of_mem hmem']
      refine (mul_le_of_le_one_right' (hind j)).trans (mul_le_of_le_one_right' ?_)
      exact ENNReal.ofReal_le_one.2 (abs_sub_le_of_nonneg_of_le (hat_nonneg _ _) (hat_le_one _ _)
        (hat_nonneg _ _) (hat_le_one _ _))
    have hthick : ∀ t : E, ∫⁻ u in thickening 1 (ball t (2 * R)), sup1 Θ u ≤ ballPart Θ R t := by
      refine fun t ↦ lintegral_mono_set fun u hu ↦ ?_
      obtain ⟨z, hz, huz⟩ := mem_thickening_iff.1 hu
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle u z t]
    have hneg : ∀ i j, (ball (l - k) (2 * R)).indicator Θ (x i - y j) =
        (ball (-(l - k)) (2 * R)).indicator Θ (y j - x i) := by
      intro i j
      have : y j - x i ∈ ball (-(l - k)) (2 * R) ↔ x i - y j ∈ ball (l - k) (2 * R) := by
        rw [mem_ball, mem_ball, ← neg_sub (x i), dist_neg_neg]
      by_cases h : x i - y j ∈ ball (l - k) (2 * R)
      · rw [indicator_of_mem h, indicator_of_mem (this.2 h), ← neg_sub (x i), hΘ]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]
    rw [hV]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · refine (tsum_le_tsum fun j ↦ (hT i j).trans_eq (hneg i j)).trans ?_
      refine (h4 Θ N y hy _ (x i)).trans (mul_le_mul' (hC C4 hC4) ?_)
      exact (hthick _).trans le_add_self
    · refine (tsum_le_tsum fun i ↦ hT i j).trans ?_
      refine (h3 Θ N x hx _ (y j)).trans (mul_le_mul' (hC C3 hC3) ?_)
      exact (hthick _).trans le_self_add

/-! ## The windows -/

/-- The integral of the window of radius `R`, as a function of its centre. -/
theorem lintegral_hat_sub {R : ℝ} (hR : 0 < R) (y : E) :
    ∫⁻ k, ENNReal.ofReal (hat R (k - y)) =
      ENNReal.ofReal (R ^ Module.finrank ℝ E) * ∫⁻ k : E, ENNReal.ofReal (hat 1 k) := by
  have hm : Measurable fun k : E ↦ ENNReal.ofReal (hat 1 k) :=
    (continuous_hat 1).measurable.ennreal_ofReal
  have h1 : ∀ k : E, hat R k = hat 1 (R⁻¹ • k) := fun k ↦ by simp [hat]
  rw [lintegral_sub_right_eq_self (fun k ↦ ENNReal.ofReal (hat R k)) y]
  simp only [h1]
  rw [← lintegral_map hm (measurable_const_smul R⁻¹),
    Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'), lintegral_smul_measure, inv_pow,
    inv_inv, abs_of_pos (pow_pos hR _), smul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- The hat window of radius `1` has positive integral. -/
theorem lintegral_hat_pos : 0 < ∫⁻ k : E, ENNReal.ofReal (hat 1 k) := by
  refine (lintegral_pos_iff_support (continuous_hat 1).measurable.ennreal_ofReal).2 ?_
  refine (measure_ball_pos volume (0 : E) one_pos).trans_le (measure_mono fun k hk ↦ ?_)
  rw [Function.mem_support, Ne, ENNReal.ofReal_eq_zero, not_le, hat, inv_one, one_smul]
  rw [mem_ball_zero_iff] at hk
  exact lt_max_of_lt_right (sub_pos.2 hk)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The hat window is bounded by the indicator of its ball. -/
theorem hat_le_indicator {R : ℝ} (hR : 0 < R) (k : E) :
    ENNReal.ofReal (hat R k) ≤ (ball (0 : E) R).indicator 1 k := by
  by_cases h : hat R k = 0
  · simp [h]
  rw [indicator_of_mem (mem_ball_zero_iff.2 (norm_lt_of_hat_ne_zero hR h))]
  exact ENNReal.ofReal_le_one.2 (hat_le_one _ _)

/-- The hat windows are envelopes. -/
theorem amalgamNorm_hat_lt_top {R : ℝ} (hR : 0 < R) :
    amalgamNorm (fun k : E ↦ ENNReal.ofReal (hat R k)) < ∞ :=
  (amalgamNorm_mono (hat_le_indicator hR)).trans_lt (amalgamNorm_indicator_one_ball_lt_top R)

/-- The amalgam norm of a convolution with an integrable function. -/
theorem amalgamNorm_lconvolution_le {w h : E → ℝ≥0∞} (hw : Measurable w) :
    amalgamNorm (w ⋆ₗ h) ≤ (∫⁻ x, w x) * amalgamNorm h := by
  rw [amalgamNorm_eq, amalgamNorm_eq, ← lintegral_lconvolution_volume hw (measurable_sup1 h)]
  refine lintegral_mono fun t ↦ iSup₂_le fun t' ht' ↦ ?_
  rw [lconvolution_def, lconvolution_def]
  refine lintegral_mono fun k ↦ mul_le_mul' le_rfl (le_sup1_of_mem_ball h ?_)
  rwa [mem_ball, dist_add_left]

/-! ## The inequality between the window norms -/

/-- The `ℓ^p` norm of the sequence `r` seen through the window of radius `R` centred at `l`. -/
def windowNorm {ι : Type*} (p : ℝ≥0∞) (R : ℝ) (z : ι → E) (r : ι → ℝ≥0∞) (l : E) : ℝ≥0∞ :=
  lpE p fun i ↦ ENNReal.ofReal (hat R (l - z i)) * r i

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The window norms are measurable functions of the centre. -/
theorem measurable_windowNorm {ι : Type*} [Countable ι] (p : ℝ≥0∞) (R : ℝ) (z : ι → E)
    (r : ι → ℝ≥0∞) : Measurable (windowNorm p R z r) :=
  measurable_lpE p fun _ ↦ ((continuous_hat R).comp
    (continuous_id.sub continuous_const)).measurable.ennreal_ofReal.mul_const _

/-- The window norm of `c` is bounded by the window norm of `A c` and the norm of the
commutator. -/
private theorem windowNorm_le_add_commutator {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) {R : ℝ}
    (hR : 0 < R) {N : ℕ} {I J : Type*} {x : I → E} {y : J → E} (hx : IsRelSep N x)
    (hy : IsRelSep N y) {A : I → J → ℂ} (hA : ∀ i j, ‖A i j‖ₑ ≤ Θ (x i - y j)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {K : ℝ≥0}
    (hK : ∀ c : J → ℂ, (Function.support c).Finite →
      lpNorm p c ≤ K * lpNorm p fun i ↦ ∑' j, A i j * c j)
    {c : J → ℂ} {M : ℝ≥0} (hc : ∀ j, ‖c j‖ₑ ≤ M) (l : E) :
    windowNorm p R y (fun j ↦ ‖c j‖ₑ) l ≤
      K * windowNorm p R x (fun i ↦ ‖∑' j, A i j * c j‖ₑ) l +
        K * lpE p (fun i ↦ ∑' j, Θ (x i - y j) *
          ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * ‖c j‖ₑ) := by
  have := hx.countable
  -- the rows of the matrix are absolutely summable against `c`
  have hsum : ∀ i, Summable fun j ↦ A i j * c j := by
    intro i
    obtain ⟨C, hC⟩ := exists_tsum_le E
    have hrow : ∑' j, Θ (x i - y j) ≠ ∞ := by
      have h := hC (fun t ↦ Θ (-t)) N y hy (x i)
      simp only [neg_sub] at h
      refine ne_top_of_le_ne_top ?_ h
      rw [amalgamNorm_comp_neg]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.natCast_ne_top N)) hΘ.ne
    refine Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hrow (ENNReal.coe_ne_top (r := M))) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun j ↦ ?_
    rw [← eNorm_eq_nnNorm, eNorm_mul]
    exact mul_le_mul' (hA i j) (hc j)
  -- the cut-off sequence
  set c' : J → ℂ := fun j ↦ (hat R (l - y j) : ℂ) * c j with hc'
  have henorm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ)‖ₑ = ENNReal.ofReal t := fun t ht ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht]
  have hfin : (Function.support c').Finite := by
    obtain ⟨N', hN'⟩ := IsRelSep.exists_encard_le (E := E) N R
    refine (finite_of_encard_le_coe (hN' hy l)).subset fun j hj ↦ ?_
    have h0 : hat R (l - y j) ≠ 0 := fun h ↦ hj (by simp [hc', h])
    rw [mem_preimage, mem_ball', dist_eq_norm]
    exact norm_lt_of_hat_ne_zero hR h0
  set comm : I → ℝ≥0∞ := fun i ↦ ∑' j, Θ (x i - y j) *
    ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * ‖c j‖ₑ
  have hsplit : ∀ i, ‖∑' j, A i j * c' j‖ₑ ≤
      ENNReal.ofReal (hat R (l - x i)) * ‖∑' j, A i j * c j‖ₑ + comm i := by
    intro i
    set δ : J → ℂ := fun j ↦ ((hat R (l - y j) - hat R (l - x i) : ℝ) : ℂ) with hδ
    have h1 : Summable fun j ↦ A i j * c' j :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj ↦ by
        rw [hfin.mem_toFinset, Function.notMem_support] at hj
        rw [hj, mul_zero]
    have h2 : Summable fun j ↦ (hat R (l - x i) : ℂ) * (A i j * c j) := (hsum i).mul_left _
    have h3 : ∑' j, A i j * c' j = (hat R (l - x i) : ℂ) * (∑' j, A i j * c j) +
        ∑' j, (A i j * c' j - (hat R (l - x i) : ℂ) * (A i j * c j)) := by
      rw [h1.tsum_sub h2, tsum_mul_left]
      ring
    have h4 : ∀ j, ‖A i j * c' j - (hat R (l - x i) : ℂ) * (A i j * c j)‖ₑ ≤
        Θ (x i - y j) * ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * ‖c j‖ₑ := by
      intro j
      have : A i j * c' j - (hat R (l - x i) : ℂ) * (A i j * c j) = A i j * δ j * c j := by
        simp only [hc', hδ, Complex.ofReal_sub]
        ring
      rw [this, eNorm_mul, eNorm_mul]
      refine mul_le_mul' (mul_le_mul' (hA i j) (le_of_eq ?_)) le_rfl
      rw [← ofReal_norm, hδ, Complex.norm_real, Real.norm_eq_abs]
    rw [h3]
    refine (eNorm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [eNorm_mul, henorm _ (hat_nonneg _ _)]
    · exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum h4)
  have h1 : windowNorm p R y (fun j ↦ ‖c j‖ₑ) l = lpNorm p c' := by
    rw [lpNorm_eq_lpE, windowNorm]
    congr 1
    funext j
    rw [hc', eNorm_mul, henorm _ (hat_nonneg _ _)]
  rw [h1, ← mul_add]
  refine (hK c' hfin).trans (mul_le_mul' le_rfl ?_)
  rw [lpNorm_eq_lpE]
  exact (lpE_mono hsplit).trans (lpE_add_le hp _ _)

/-- The commutator is an average of its blocks, so the Schur bounds of the blocks bound its norm
by a convolution. -/
private theorem lpE_commutator_le {Θ : E → ℝ≥0∞} {R : ℝ} (hR : 0 < R) {I J : Type*} [Countable I]
    [Countable J] {x : I → E} {y : J → E} {p : ℝ≥0∞} (hp : 1 ≤ p) {c : J → ℂ} {V : E → ℝ≥0∞}
    (l : E)
    (hschur : ∀ k : E,
      let T : I → J → ℝ≥0∞ := fun i j ↦ Θ (x i - y j) *
        ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * (ball k R).indicator 1 (y j)
      (∀ i, ∑' j, T i j ≤ V (l - k)) ∧ ∀ j, ∑' i, T i j ≤ V (l - k)) :
    lpE p (fun i ↦ ∑' j, Θ (x i - y j) *
        ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * ‖c j‖ₑ) ≤
      (ENNReal.ofReal (R ^ Module.finrank ℝ E) * ∫⁻ k : E, ENNReal.ofReal (hat 1 k))⁻¹ *
        ∫⁻ k, V (l - k) * windowNorm p R y (fun j ↦ ‖c j‖ₑ) k := by
  set κ := ENNReal.ofReal (R ^ Module.finrank ℝ E) * ∫⁻ k : E, ENNReal.ofReal (hat 1 k) with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hR _)).ne'
    lintegral_hat_pos.ne'
  have hκtop : κ ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_
      (lintegral_le_amalgamNorm _))
    exact (amalgamNorm_hat_lt_top one_pos).ne
  set comm : I → ℝ≥0∞ := fun i ↦ ∑' j, Θ (x i - y j) *
    ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * ‖c j‖ₑ
  -- the commutator as an average of its blocks
  set T : E → I → J → ℝ≥0∞ := fun k i j ↦ Θ (x i - y j) *
    ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * (ball k R).indicator 1 (y j) with hT
  set g : E → J → ℝ≥0∞ := fun k j ↦ ENNReal.ofReal (hat R (k - y j)) * ‖c j‖ₑ with hg
  have hgm : ∀ j, Measurable fun k ↦ g k j := fun j ↦ ((continuous_hat R).comp
    (continuous_id.sub continuous_const)).measurable.ennreal_ofReal.mul_const _
  have hTm : ∀ i j, Measurable fun k ↦ T k i j := by
    intro i j
    have : (fun k ↦ (ball k R).indicator (1 : E → ℝ≥0∞) (y j)) =
        (ball (y j) R).indicator 1 := by
      funext k
      classical
      simp only [indicator_apply, mem_ball_comm, Pi.one_apply]
    exact (this ▸ measurable_one.indicator measurableSet_ball :
      Measurable fun k ↦ (ball k R).indicator (1 : E → ℝ≥0∞) (y j)).const_mul _
  have hFm : ∀ i, Measurable fun k ↦ ∑' j, T k i j * g k j := fun i ↦
    Measurable.tsum fun j ↦ (hTm i j).mul (hgm j)
  have hTg : ∀ k i j, T k i j * g k j = Θ (x i - y j) *
      ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * g k j := by
    intro k i j
    by_cases h : y j ∈ ball k R
    · simp [hT, h]
    · have : hat R (k - y j) = 0 := by
        by_contra h'
        exact h (by rw [mem_ball', dist_eq_norm]; exact norm_lt_of_hat_ne_zero hR h')
      simp [hg, this]
  have hgint : ∀ j, ∫⁻ k, g k j = κ * ‖c j‖ₑ := fun j ↦ by
    rw [hg, lintegral_mul_const _ (show Measurable fun k ↦ ENNReal.ofReal (hat R (k - y j)) from
      ((continuous_hat R).comp
        (continuous_id.sub continuous_const)).measurable.ennreal_ofReal),
      lintegral_hat_sub hR, ← hκ]
  have hcommeq : ∀ i, comm i = κ⁻¹ * ∫⁻ k, ∑' j, T k i j * g k j := by
    intro i
    rw [lintegral_tsum fun j ↦ (show Measurable fun k ↦ T k i j * g k j from
      (hTm i j).mul (hgm j)).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [hTg]
    rw [lintegral_const_mul _ (hgm j), hgint, mul_left_comm, ← mul_assoc κ⁻¹,
      ENNReal.inv_mul_cancel hκ0 hκtop, one_mul]
  have h1 : lpE p comm ≤ lpE p fun i ↦ ∫⁻ k, κ⁻¹ * ∑' j, T k i j * g k j :=
    lpE_mono fun i ↦ by rw [hcommeq, lintegral_const_mul _ (hFm i)]
  refine h1.trans ((lpE_lintegral_le volume hp fun i ↦ (hFm i).const_mul _).trans ?_)
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hκ0)]
  refine lintegral_mono fun k ↦ ?_
  have h2 : lpE p (fun i ↦ κ⁻¹ * ∑' j, T k i j * g k j) =
      lpE p (fun i ↦ ∑' j, κ⁻¹ * T k i j * g k j) := by
    simp only [← ENNReal.tsum_mul_left, mul_assoc]
  rw [h2, ← mul_assoc]
  refine lpE_tsum_mul_le (fun i ↦ ?_) (fun j ↦ ?_) hp (g k)
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl ((hschur k).1 i)
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl ((hschur k).2 j)

/-- **The commutator estimate.** The window norms of a bounded sequence `c` satisfy a convolution
inequality. -/
theorem windowNorm_le {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) {R : ℝ} (hR : 0 < R)
    {N : ℕ} {I J : Type*} {x : I → E} {y : J → E} (hx : IsRelSep N x) (hy : IsRelSep N y)
    {A : I → J → ℂ} (hA : ∀ i j, ‖A i j‖ₑ ≤ Θ (x i - y j)) {p : ℝ≥0∞} (hp : 1 ≤ p) {K : ℝ≥0}
    (hK : ∀ c : J → ℂ, (Function.support c).Finite →
      lpNorm p c ≤ K * lpNorm p fun i ↦ ∑' j, A i j * c j)
    {c : J → ℂ} {M : ℝ≥0} (hc : ∀ j, ‖c j‖ₑ ≤ M) {V : E → ℝ≥0∞}
    (hschur : ∀ l k : E,
      let T : I → J → ℝ≥0∞ := fun i j ↦ Θ (x i - y j) *
        ENNReal.ofReal |hat R (l - y j) - hat R (l - x i)| * (ball k R).indicator 1 (y j)
      (∀ i, ∑' j, T i j ≤ V (l - k)) ∧ ∀ j, ∑' i, T i j ≤ V (l - k))
    (l : E) :
    windowNorm p R y (fun j ↦ ‖c j‖ₑ) l ≤
      K * windowNorm p R x (fun i ↦ ‖∑' j, A i j * c j‖ₑ) l +
        ((fun t ↦ K * (ENNReal.ofReal (R ^ Module.finrank ℝ E) *
          ∫⁻ k : E, ENNReal.ofReal (hat 1 k))⁻¹ * V t) ⋆ₗ
          windowNorm p R y fun j ↦ ‖c j‖ₑ) l := by
  have := hx.countable
  have := hy.countable
  have hκ0 : ENNReal.ofReal (R ^ Module.finrank ℝ E) *
      ∫⁻ k : E, ENNReal.ofReal (hat 1 k) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hR _)).ne' lintegral_hat_pos.ne'
  refine (windowNorm_le_add_commutator hΘ hR hx hy hA hp hK hc l).trans (add_le_add le_rfl
    ((mul_le_mul' le_rfl (lpE_commutator_le hR hp l (hschur l))).trans_eq ?_))
  rw [lconvolution_eq_lintegral_sub, ← mul_assoc, ← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.2 hκ0))]
  simp only [mul_assoc]

/-- The radius of the windows can be chosen so large that the convolution operator of the
commutator estimate has norm at most `1 / 2`. -/
theorem exists_radius_lintegral_commBound_le {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (K : ℝ≥0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∫⁻ t, K * (ENNReal.ofReal (R ^ Module.finrank ℝ E) *
      ∫⁻ k : E, ENNReal.ofReal (hat 1 k))⁻¹ * commBound Θ R C t ≤ 2⁻¹ := by
  set d := Module.finrank ℝ E
  set κ := ∫⁻ k : E, ENNReal.ofReal (hat 1 k)
  have hκ0 : κ ≠ 0 := lintegral_hat_pos.ne'
  set G : ℝ → ℝ≥0∞ := fun R ↦ ENNReal.ofReal (4 ^ d) * amalgamNorm (nearPart Θ R) +
    2 * ENNReal.ofReal (3 ^ d) * ∫⁻ u in (closedBall (0 : E) R)ᶜ, sup1 Θ u with hG
  set D : ℝ≥0∞ := K * κ⁻¹ * C * volume (ball (0 : E) 1) with hD
  have hDtop : D ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.2 hκ0)) hC) measure_ball_lt_top.ne
  have hlim : Tendsto (fun R ↦ D * G R) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (tendsto_amalgamNorm_nearPart hΘ)
      (Or.inr (ENNReal.ofReal_ne_top (r := 4 ^ d)))
    have h2 := ENNReal.Tendsto.const_mul (tendsto_setLIntegral_sup1_tail hΘ)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.ofReal_ne_top (r := 3 ^ d)) :
        2 * ENNReal.ofReal (3 ^ d) ≠ ∞))
    have h3 := ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr hDtop)
    simpa only [mul_zero, add_zero] using h3
  obtain ⟨R, hR1, hR⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_le_const (ENNReal.inv_pos.2 (ENNReal.ofNat_ne_top (n := 2))))).exists
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  refine ⟨R, hR1, le_trans ?_ hR⟩
  have hRd0 : ENNReal.ofReal (R ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hR0 _)).ne'
  rw [lintegral_const_mul _ (measurable_commBound Θ R C)]
  refine (mul_le_mul' le_rfl (lintegral_commBound_le Θ hR0 C)).trans_eq ?_
  rw [ENNReal.mul_inv (Or.inl hRd0) (Or.inl ENNReal.ofReal_ne_top), hD, hG]
  calc _ = (ENNReal.ofReal (R ^ d))⁻¹ * ENNReal.ofReal (R ^ d) *
        (K * κ⁻¹ * C * volume (ball (0 : E) 1) *
          (ENNReal.ofReal (4 ^ d) * amalgamNorm (nearPart Θ R) +
            2 * ENNReal.ofReal (3 ^ d) * ∫⁻ u in (closedBall (0 : E) R)ᶜ, sup1 Θ u)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hRd0 ENNReal.ofReal_ne_top, one_mul]

/-! ## The main theorem -/

/-- **Sjöstrand's Wiener lemma**, pointwise form. If the matrix `A` has the envelope `Θ` and is
bounded below by `1 / K` on the finitely supported sequences of `ℓ^p`, then every bounded sequence
`c` satisfies `|c_j| ≤ ∑_i W(x_i - y_j) |(A c)_i|`. The envelope `W` depends only on `Θ`, on the
bound `N` of the relative separation and on `K`. -/
theorem exists_envelope_of_boundedBelow {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ)
    (K : ℝ≥0) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {I : Type u} {J : Type v} (x : I → E) (y : J → E),
      IsRelSep N x → IsRelSep N y → ∀ A : I → J → ℂ, (∀ i j, ‖A i j‖ₑ ≤ Θ (x i - y j)) →
      ∀ p : ℝ≥0∞, 1 ≤ p →
      (∀ c : J → ℂ, (Function.support c).Finite →
        lpNorm p c ≤ K * lpNorm p fun i ↦ ∑' j, A i j * c j) →
      ∀ c : J → ℂ, lpNorm ∞ c < ∞ →
        ∀ j, ‖c j‖ₑ ≤ ∑' i, W (x i - y j) * ‖∑' j', A i j' * c j'‖ₑ := by
  -- make the envelope even
  set Θs : E → ℝ≥0∞ := fun t ↦ Θ t + Θ (-t) with hΘs
  have hs : amalgamNorm Θs < ∞ := by
    refine (amalgamNorm_add_le _ _).trans_lt ?_
    rw [amalgamNorm_comp_neg]
    exact ENNReal.add_lt_top.2 ⟨hΘ, hΘ⟩
  have heven : ∀ t, Θs (-t) = Θs t := fun t ↦ by simp only [hΘs, neg_neg, add_comm]
  -- the constants, the radius and the envelope
  obtain ⟨C, hC⟩ := exists_commutator_schur.{u, v} E
  obtain ⟨R, hR1, hR⟩ := exists_radius_lintegral_commBound_le hs (C := C * N)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)) K
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set V := commBound Θs R (C * N)
  have hVm : Measurable V := measurable_commBound _ _ _
  obtain ⟨w, hwm, hw1, hw⟩ := exists_econv_neumann (hVm.const_mul _) hR
  set h : E → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (hat R k)
  have hhm : Measurable h := (continuous_hat R).measurable.ennreal_ofReal
  set G : E → ℝ≥0∞ := fun t ↦ h t + (w ⋆ₗ h) t with hG
  refine ⟨fun t ↦ K * G (-t), ?_, fun {I J} x y hx hy A hA p hp hK c hc j ↦ ?_⟩
  · rw [amalgamNorm_const_mul, amalgamNorm_comp_neg]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ((amalgamNorm_add_le _ _).trans_lt ?_)
    have hht : amalgamNorm h < ∞ := amalgamNorm_hat_lt_top hR0
    refine ENNReal.add_lt_top.2 ⟨hht, (amalgamNorm_lconvolution_le hwm).trans_lt ?_⟩
    exact ENNReal.mul_lt_top (hw1.trans_lt ENNReal.one_lt_top) hht
  have := hx.countable
  have := hy.countable
  set M : ℝ≥0 := (lpNorm ∞ c).toNNReal with hM
  have hcM : ∀ j, ‖c j‖ₑ ≤ M := fun j ↦ by
    rw [hM, ENNReal.coe_toNNReal hc.ne, lpNorm_eq_lpE]
    exact le_lpE le_top (fun j ↦ ‖c j‖ₑ) j
  set r : I → ℝ≥0∞ := fun i ↦ ‖∑' j', A i j' * c j'‖ₑ
  set a := windowNorm p R y (fun j ↦ ‖c j‖ₑ)
  set b := windowNorm p R x r
  have ham : Measurable a := measurable_windowNorm _ _ _ _
  have hbm : Measurable b := measurable_windowNorm _ _ _ _
  have hbdd : ∃ M' : ℝ≥0, ∀ l, a l ≤ M' := by
    obtain ⟨N', hN'⟩ := IsRelSep.exists_encard_le (E := E) N R
    refine ⟨N' * M, fun l ↦ (lpE_le_tsum hp _).trans ?_⟩
    have h1 : ∀ j, ENNReal.ofReal (hat R (l - y j)) * ‖c j‖ₑ ≤
        (y ⁻¹' ball l R).indicator (fun _ ↦ (M : ℝ≥0∞)) j := by
      intro j
      by_cases h0 : hat R (l - y j) = 0
      · simp [h0]
      have : j ∈ y ⁻¹' ball l R := by
        rw [mem_preimage, mem_ball', dist_eq_norm]
        exact norm_lt_of_hat_ne_zero hR0 h0
      rw [indicator_of_mem this]
      exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (hat_le_one _ _))).trans (hcM j)
    refine (tsum_le_tsum h1).trans ?_
    rw [← tsum_subtype, ENNReal.tsum_set_const, ENNReal.coe_mul, ENNReal.coe_natCast]
    exact mul_le_mul' (by exact_mod_cast hN' hy l) le_rfl
  have hineq : ∀ l, a l ≤ K * b l + ((fun t ↦ K *
      (ENNReal.ofReal (R ^ Module.finrank ℝ E) * ∫⁻ k : E, ENNReal.ofReal (hat 1 k))⁻¹ * V t) ⋆ₗ
      a) l := fun l ↦
    windowNorm_le hs hR0 hx hy (fun i j ↦ (hA i j).trans le_self_add) hp hK hcM
      (hC Θs heven R hR1 N x y hx hy) l
  have hsol := hw a (fun l ↦ K * b l) ham (hbm.const_mul _) hbdd hineq
  -- evaluate at `y j`
  have hcj : ‖c j‖ₑ ≤ a (y j) := by
    refine le_of_eq_of_le ?_ (le_lpE hp _ j)
    simp
  have hb_le : ∀ l, b l ≤ ∑' i, h (l - x i) * r i := fun l ↦ lpE_le_tsum hp _
  have hconv : (w ⋆ₗ fun l ↦ K * b l) (y j) ≤
      K * ∑' i, (w ⋆ₗ h) (y j - x i) * r i := by
    have hmi : ∀ i, Measurable fun k ↦ w (y j - k) * (h (k - x i) * r i) := fun i ↦
      (hwm.comp (measurable_id.const_sub _)).mul
        ((hhm.comp (measurable_sub_const _)).mul_const _)
    have h1 : ∀ i, ∫⁻ k, w (y j - k) * (h (k - x i) * r i) = (w ⋆ₗ h) (y j - x i) * r i := by
      intro i
      simp only [← mul_assoc]
      rw [lintegral_mul_const _ (show Measurable fun k ↦ w (y j - k) * h (k - x i) from
        (hwm.comp (measurable_id.const_sub _)).mul (hhm.comp (measurable_sub_const _))),
        ← lintegral_add_right_eq_self (fun k ↦ w (y j - k) * h (k - x i)) (x i)]
      simp only [add_sub_cancel_right, ← sub_sub, sub_right_comm (y j) _ (x i),
        lconvolution_eq_lintegral_sub]
    rw [lconvolution_eq_lintegral_sub]
    calc ∫⁻ k, w (y j - k) * (K * b k)
        ≤ ∫⁻ k, K * ∑' i, w (y j - k) * (h (k - x i) * r i) := by
          refine lintegral_mono fun k ↦ ?_
          rw [mul_left_comm, ENNReal.tsum_mul_left]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hb_le k))
      _ = K * ∑' i, (w ⋆ₗ h) (y j - x i) * r i := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_tsum fun i ↦ (hmi i).aemeasurable]
          simp only [h1]
  calc ‖c j‖ₑ ≤ K * b (y j) + (w ⋆ₗ fun l ↦ K * b l) (y j) := hcj.trans (hsol _)
    _ ≤ K * (∑' i, h (y j - x i) * r i) + K * ∑' i, (w ⋆ₗ h) (y j - x i) * r i :=
        add_le_add (mul_le_mul' le_rfl (hb_le _)) hconv
    _ = ∑' i, K * G (-(x i - y j)) * r i := by
        rw [← mul_add, ← _root_.tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [hG, neg_sub, ← add_mul, mul_assoc]

end SD
