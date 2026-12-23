/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Amalgam

/-!
# Comparison of a trace with a number of points

The abstract form of the density theorem of Section 2.3 (Theorem 2.1, quoted in the paper from
Führ, Gröchenig, Haimi, Klotz and Romero). It replaces spectral estimates of concentration
operators by the localization of the dual system.

## Implementation notes

* The envelopes `Θ`, `W` need not be measurable; they are replaced by their local suprema.
* The difference of the two traces is bounded by the sum of `∫ T (z - y i)` over the pairs
  `(i, z)` on different sides of the sphere. These pairs are split at the distance `√r`.
* In dimension `0` the difference vanishes and `ε = 0`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

universe u

/-- The volume of a shell of width `2(√r + 1)` around the sphere of radius `r` is `o(r^d)`. -/
theorem tendsto_shell_div_pow (d : ℕ) :
    Tendsto (fun r : ℝ ↦ ((r + √r + 1) ^ d - max (r - √r - 1) 0 ^ d) / r ^ d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ (√r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 := (((tendsto_const_nhds (x := (1 : ℝ))).add h1).add h2).pow d
  have h4 := ((((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2).max
    (tendsto_const_nhds (x := (0 : ℝ)))).pow d
  have h := h3.sub h4
  simp only [add_zero, sub_zero, max_eq_left zero_le_one, one_pow, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hs : √r / r = (√r)⁻¹ := Real.sqrt_div_self
  have e1 : 1 + (√r)⁻¹ + r⁻¹ = (r + √r + 1) / r := by
    rw [← hs]
    field_simp
  have e2 : max (1 - (√r)⁻¹ - r⁻¹) 0 = max (r - √r - 1) 0 / r := by
    have : 1 - (√r)⁻¹ - r⁻¹ = (r - √r - 1) / r := by
      rw [← hs]
      field_simp
    rw [this, ← zero_div r, max_div_div_right hr.le, zero_div]
  rw [e1, e2, div_pow, div_pow, sub_div]

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- A point within `ρ` of a point on the other side of a sphere of radius `r` lies in the shell of
width `ρ` around the sphere. -/
private theorem mem_shell {a x z : E} {r ρ : ℝ} (h : ‖z - x‖ ≤ ρ)
    (hxz : ¬(x ∈ ball a r ↔ z ∈ ball a r)) : r - ρ ≤ dist x a ∧ dist x a ≤ r + ρ := by
  rw [← dist_eq_norm] at h
  have h1 := dist_triangle x z a
  have h2 := dist_triangle z x a
  rw [dist_comm x z] at h1
  have : 0 ≤ ρ := dist_nonneg.trans h
  simp only [mem_ball] at hxz
  by_cases hx : dist x a < r
  · have hz : ¬dist z a < r := fun hz ↦ hxz (iff_of_true hx hz)
    constructor <;> linarith
  · have hz : dist z a < r := by_contra fun hz ↦ hxz (iff_of_false hx hz)
    constructor <;> linarith

/-- The number of points of a relatively separated family in a set is bounded by the volume of the
unit neighbourhood of the set. -/
theorem IsRelSep.tsum_indicator_one_le {J : Type*} {N : ℕ} {y : J → E} (hy : IsRelSep N y)
    (S : Set E) : ∑' j, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y j) ≤
      N * (volume (ball (0 : E) 1))⁻¹ * volume (thickening 1 S) := by
  have hS : MeasurableSet (thickening 1 S) := isOpen_thickening.measurableSet
  rw [← setLIntegral_one (thickening 1 S), ← lintegral_indicator hS]
  refine hy.tsum_le_lintegral (measurable_const.indicator hS) fun j u hu ↦ ?_
  by_cases hj : y j ∈ S
  · rw [indicator_of_mem hj,
      indicator_of_mem (mem_thickening_iff.2 ⟨_, hj, mem_ball.1 hu⟩)]
  · simp [hj]

/-- A relatively separated family has at most `N (r + 1)^d` points in a ball of radius `r`. -/
private theorem tsum_indicator_ball_le {J : Type*} {N : ℕ} {y : J → E} (hy : IsRelSep N y)
    (a : E) {r : ℝ} (hr : 0 < r) :
    ∑' j, (ball a r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y j) ≤
      N * ENNReal.ofReal ((r + 1) ^ Module.finrank ℝ E) := by
  have h0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have htop : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  refine (hy.tsum_indicator_one_le _).trans ?_
  have hsub : thickening 1 (ball a r) ⊆ ball a (r + 1) := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := mem_thickening_iff.1 hu
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle u x a]
  calc (N : ℝ≥0∞) * (volume (ball (0 : E) 1))⁻¹ * volume (thickening 1 (ball a r))
      ≤ N * (volume (ball (0 : E) 1))⁻¹ * volume (ball a (r + 1)) := by
        gcongr
    _ = N * ENNReal.ofReal ((r + 1) ^ Module.finrank ℝ E) *
          ((volume (ball (0 : E) 1))⁻¹ * volume (ball (0 : E) 1)) := by
        rw [Measure.addHaar_ball_of_pos volume a (by positivity : (0 : ℝ) < r + 1)]
        ring
    _ = N * ENNReal.ofReal ((r + 1) ^ Module.finrank ℝ E) := by
        rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- The number of points of a relatively separated family in a shell, in positive dimension. -/
private theorem tsum_indicator_shell_le {J : Type*} {N : ℕ} {y : J → E} (hy : IsRelSep N y)
    (hd : Module.finrank ℝ E ≠ 0) (a : E) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    ∑' j, {x | r - ρ ≤ dist x a ∧ dist x a ≤ r + ρ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y j) ≤
      N * ENNReal.ofReal ((r + ρ + 1) ^ Module.finrank ℝ E -
        max (r - ρ - 1) 0 ^ Module.finrank ℝ E) := by
  have h0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have htop : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  refine (hy.tsum_indicator_one_le _).trans ?_
  set s := max (r - ρ - 1) 0 with hs
  have hs0 : 0 ≤ s := le_max_right _ _
  have hst : s ≤ r + ρ + 1 := max_le (by linarith) (by linarith)
  have hsub : thickening 1 {x | r - ρ ≤ dist x a ∧ dist x a ≤ r + ρ} ⊆
      closedBall a (r + ρ + 1) \ ball a s := by
    intro u hu
    obtain ⟨x, ⟨hx1, hx2⟩, hux⟩ := mem_thickening_iff.1 hu
    refine ⟨mem_closedBall.2 (by linarith [dist_triangle u x a]), fun h ↦ ?_⟩
    rw [mem_ball, hs, lt_max_iff] at h
    rcases h with h | h
    · have := dist_triangle x u a
      rw [dist_comm x u] at this
      linarith
    · exact absurd h (not_lt.2 dist_nonneg)
  have hball : volume (ball a s) =
      ENNReal.ofReal (s ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) := by
    rcases hs0.eq_or_lt with h | h
    · rw [← h, ball_zero, measure_empty, zero_pow hd, ENNReal.ofReal_zero, zero_mul]
    · exact Measure.addHaar_ball_of_pos volume a h
  have hvol : volume (closedBall a (r + ρ + 1) \ ball a s) =
      ENNReal.ofReal ((r + ρ + 1) ^ Module.finrank ℝ E - s ^ Module.finrank ℝ E) *
        volume (ball (0 : E) 1) := by
    rw [measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hst))
        measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      Measure.addHaar_closedBall volume a (by positivity : (0 : ℝ) ≤ r + ρ + 1), hball,
      ← ENNReal.sub_mul (fun _ _ ↦ htop), ← ENNReal.ofReal_sub _ (pow_nonneg hs0 _)]
  calc (N : ℝ≥0∞) * (volume (ball (0 : E) 1))⁻¹ *
        volume (thickening 1 {x | r - ρ ≤ dist x a ∧ dist x a ≤ r + ρ})
      ≤ N * (volume (ball (0 : E) 1))⁻¹ * volume (closedBall a (r + ρ + 1) \ ball a s) := by
        gcongr
    _ = N * ENNReal.ofReal ((r + ρ + 1) ^ Module.finrank ℝ E - s ^ Module.finrank ℝ E) *
          ((volume (ball (0 : E) 1))⁻¹ * volume (ball (0 : E) 1)) := by
        rw [hvol]
        ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The difference between the integrals of `F i` summed over the indices in `S` and the integral
over `B` of the sum of all the `F i`. -/
private theorem enorm_tsum_integral_sub_setIntegral_le {J : Type*} [Countable J]
    {F : J → E → ℂ} (hF : ∀ i, Integrable (F i)) {S : Set J} (hS : S.Finite) {B : Set E}
    (hB : MeasurableSet B) (hfin : ∫⁻ z in B, ∑' i, ‖F i z‖ₑ ≠ ∞) :
    ‖(∑' i : S, ∫ z, F i z) - ∫ z in B, ∑' i, F i z‖ₑ ≤
      ∑' i, ∫⁻ z, ‖S.indicator (fun i ↦ F i z) i - B.indicator (F i) z‖ₑ := by
  classical
  have hm : ∀ i, AEStronglyMeasurable (F i) (volume.restrict B) := fun i ↦ (hF i).1.restrict
  have hsum : ∑' i, ∫⁻ z in B, ‖F i z‖ₑ ≠ ∞ := by
    rwa [← lintegral_tsum fun i ↦ (hm i).eNorm]
  have h1 : Summable fun i ↦ ∫ z in B, F i z := by
    refine Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
    exact ne_top_of_le_ne_top hsum
      (tsum_le_tsum fun i ↦ eNorm_integral_le_lintegral_eNorm (F i))
  have h2 : Summable (S.indicator fun i ↦ ∫ z, F i z) :=
    summable_of_ne_finset_zero (s := hS.toFinset) fun i hi ↦
      indicator_of_notMem (by simpa using hi) _
  have h3 : ∀ i, ∫ z, (S.indicator (fun i ↦ F i z) i - B.indicator (F i) z) =
      S.indicator (fun i ↦ ∫ z, F i z) i - ∫ z in B, F i z := by
    intro i
    have h4 : Integrable fun z ↦ S.indicator (fun i ↦ F i z) i := by
      by_cases hi : i ∈ S
      · simpa only [indicator_of_mem hi] using hF i
      · simp [indicator_of_notMem hi]
    have h5 : ∫ z, S.indicator (fun i ↦ F i z) i = S.indicator (fun i ↦ ∫ z, F i z) i := by
      by_cases hi : i ∈ S
      · simp only [indicator_of_mem hi]
      · simp only [indicator_of_notMem hi, integral_zero]
    rw [integral_sub h4 ((hF i).indicator hB), h5, integral_indicator hB]
  rw [tsum_subtype S fun i ↦ ∫ z, F i z, integral_tsum hm hsum, ← h2.tsum_sub h1]
  simp only [← h3]
  exact eNorm_tsum_le_tsum_eNorm.trans
    (tsum_le_tsum fun i ↦ eNorm_integral_le_lintegral_eNorm _)

/-- The difference between the two traces is bounded by the sum over `i` of the integrals of
`T (z - y i)` over the points `z` that are not on the same side of the sphere as `y i`. -/
private theorem enorm_trace_sub_le {T T' : E → ℝ≥0∞} (hTint : ∫⁻ u, T u ≠ ∞) {C M : ℝ≥0∞}
    (hC : C ≠ ∞) (hM : M ≠ ∞) {K : E → E → ℂ} (hKc : Continuous fun q : E × E ↦ K q.1 q.2)
    (hKT : ∀ x z, ‖K x z‖ₑ ≤ T (x - z)) (hrep : ∀ x y, ∫ z, K x z * K z y = K x y)
    {J : Type*} [Countable J] (y : J → E) {B : J → J → ℂ}
    (hB : ∀ i j, ‖B i j‖ₑ ≤ T' (y i - y j))
    (hrow : ∀ i z, ∑' j, T' (y i - y j) * T (y j - z) ≤ C) (hcol : ∀ z, ∑' i, T (z - y i) ≤ M)
    (a : E) (r : ℝ) (hfinite : (y ⁻¹' ball a r).Finite) :
    ‖(∑' i : y ⁻¹' ball a r, ∑' j, B i j * K (y j) (y i)) -
        ∫ z in ball a r, ∑' q : J × J, K z (y q.1) * B q.1 q.2 * K (y q.2) z‖ₑ ≤
      ∑' i, ∫⁻ z, C * {z | ¬(y i ∈ ball a r ↔ z ∈ ball a r)}.indicator
        (fun z ↦ T (z - y i)) z := by
  set f : J → J → E → ℂ := fun i j z ↦ K z (y i) * B i j * K (y j) z with hfdef
  have hfc : ∀ i j, Continuous (f i j) := fun i j ↦
    ((hKc.comp (continuous_id.prodMk continuous_const)).mul continuous_const).mul
      (hKc.comp (continuous_const.prodMk continuous_id))
  -- the absolute bounds
  have hfsum : ∀ i z, ∑' j, ‖f i j z‖ₑ ≤ C * T (z - y i) := by
    intro i z
    have h : ∀ j, ‖f i j z‖ₑ ≤ T (z - y i) * (T' (y i - y j) * T (y j - z)) := fun j ↦ by
      simp only [hfdef, eNorm_mul, mul_assoc]
      exact mul_le_mul' (hKT _ _) (mul_le_mul' (hB i j) (hKT _ _))
    refine (tsum_le_tsum h).trans ?_
    rw [ENNReal.tsum_mul_left, mul_comm C]
    exact mul_le_mul' le_rfl (hrow i z)
  set F : J → E → ℂ := fun i z ↦ ∑' j, f i j z with hFdef
  have hTz : ∀ i z, T (z - y i) ≤ M := fun i z ↦ (le_tsum _ i).trans (hcol z)
  have hfs : ∀ i z, Summable fun j ↦ f i j z := fun i z ↦ by
    refine Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ne_top_of_le_ne_top hM (hTz i z)))
      (hfsum i z)
  have hFle : ∀ i z, ‖F i z‖ₑ ≤ C * T (z - y i) := fun i z ↦
    eNorm_tsum_le_tsum_eNorm.trans (hfsum i z)
  have hTsub : ∀ x : E, ∫⁻ z, T (z - x) = ∫⁻ u, T u := fun x ↦ lintegral_sub_right_eq_self T x
  have hfm : ∀ i j, AEStronglyMeasurable (f i j) volume := fun i j ↦
    (hfc i j).aestronglyMeasurable
  have hfint : ∀ i, ∑' j, ∫⁻ z, ‖f i j z‖ₑ ≠ ∞ := by
    intro i
    rw [← lintegral_tsum fun j ↦ (hfm i j).eNorm]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (hfsum i))
    rw [lintegral_const_mul' _ _ hC, hTsub]
    exact ENNReal.mul_ne_top hC hTint
  have hFm : ∀ i, AEStronglyMeasurable (F i) volume := fun i ↦
    aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun s : Finset J ↦ fun z ↦ ∑ j ∈ s, f i j z)
      (fun s ↦ (continuous_finsetSum s fun j _ ↦ hfc i j).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ (hfs i z).hasSum)
  have hFint : ∀ i, Integrable (F i) := by
    refine fun i ↦ ⟨hFm i, (lintegral_mono (hFle i)).trans_lt ?_⟩
    rw [lintegral_const_mul' _ _ hC, hTsub]
    exact ENNReal.mul_lt_top hC.lt_top hTint.lt_top
  -- the two terms
  have hdiag : ∀ i, ∑' j, B i j * K (y j) (y i) = ∫ z, F i z := by
    intro i
    rw [hFdef, integral_tsum (hfm i) (hfint i)]
    refine tsum_congr fun j ↦ ?_
    rw [← hrep (y j) (y i), ← integral_const_mul]
    congr 1
    funext z
    simp only [hfdef]
    ring
  have hdouble : ∀ z, ∑' q : J × J, K z (y q.1) * B q.1 q.2 * K (y q.2) z = ∑' i, F i z := by
    intro z
    refine Summable.tsum_prod' (f := fun q : J × J ↦ f q.1 q.2 z) ?_ fun i ↦ hfs i z
    refine Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
    change ∑' q : J × J, ‖f q.1 q.2 z‖ₑ ≠ ∞
    rw [tsum_prod' (f := fun q : J × J ↦ ‖f q.1 q.2 z‖ₑ)]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun i ↦ hfsum i z)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC (ne_top_of_le_ne_top hM (hcol z))
  have hfin : ∫⁻ z in ball a r, ∑' i, ‖F i z‖ₑ ≠ ∞ := by
    have h : ∀ z, ∑' i, ‖F i z‖ₑ ≤ C * M := fun z ↦ by
      refine (tsum_le_tsum fun i ↦ hFle i z).trans ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (hcol z)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h)
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hM) measure_ball_lt_top.ne
  simp only [hdiag, hdouble]
  refine (enorm_tsum_integral_sub_setIntegral_le hFint hfinite measurableSet_ball hfin).trans
    (tsum_le_tsum fun i ↦ lintegral_mono fun z ↦ ?_)
  -- the pointwise bound of the difference
  by_cases h : (y i ∈ ball a r ↔ z ∈ ball a r)
  · have h0 : (y ⁻¹' ball a r).indicator (fun i ↦ F i z) i - (ball a r).indicator (F i) z = 0 := by
      by_cases hz : z ∈ ball a r
      · have hi : i ∈ y ⁻¹' ball a r := h.2 hz
        rw [indicator_of_mem hi, indicator_of_mem hz, sub_self]
      · have hi : i ∉ y ⁻¹' ball a r := fun hi ↦ hz (h.1 hi)
        rw [indicator_of_notMem hi, indicator_of_notMem hz, sub_self]
    simp [h0]
  have hGF : ‖(y ⁻¹' ball a r).indicator (fun i ↦ F i z) i - (ball a r).indicator (F i) z‖ₑ ≤
      ‖F i z‖ₑ := by
    by_cases hz : z ∈ ball a r
    · have hi : i ∉ y ⁻¹' ball a r := fun hi ↦ h (iff_of_true hi hz)
      rw [indicator_of_notMem hi, indicator_of_mem hz, zero_sub, eNorm_neg]
    · have hi : i ∈ y ⁻¹' ball a r := by_contra fun hi ↦ h (iff_of_false hi hz)
      rw [indicator_of_mem hi, indicator_of_notMem hz, sub_zero]
  rw [indicator_of_mem (s := {z | ¬(y i ∈ ball a r ↔ z ∈ ball a r)}) h]
  exact hGF.trans (hFle i z)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- The pairs on different sides of the sphere: either the distance is larger than `ρ`, or the
point of the family lies in the shell of width `ρ`. -/
private theorem tsum_lintegral_crossing_le {T : E → ℝ≥0∞} (hT : Measurable T) {J : Type*}
    [Countable J] (y : J → E) (a : E) (r ρ : ℝ) :
    ∑' i, ∫⁻ z, {z | ¬(y i ∈ ball a r ↔ z ∈ ball a r)}.indicator (fun z ↦ T (z - y i)) z ≤
      (∑' i, (ball a r).indicator (fun _ ↦ 1) (y i)) * (∫⁻ u, {u : E | ρ < ‖u‖}.indicator T u) +
        (∫⁻ z in ball a r, ∑' i, {u : E | ρ < ‖u‖}.indicator T (z - y i)) +
        (∑' i, {x | r - ρ ≤ dist x a ∧ dist x a ≤ r + ρ}.indicator (fun _ ↦ 1) (y i)) *
          ∫⁻ u, T u := by
  set R : Set E := {u | ρ < ‖u‖}
  set A : Set E := {x | r - ρ ≤ dist x a ∧ dist x a ≤ r + ρ}
  have hRm : MeasurableSet R := measurableSet_lt measurable_const measurable_norm
  set χ : J → ℝ≥0∞ := fun i ↦ (ball a r).indicator (fun _ ↦ 1) (y i) with hχ
  set χA : J → ℝ≥0∞ := fun i ↦ A.indicator (fun _ ↦ 1) (y i) with hχA
  have hm1 : ∀ i, Measurable fun z ↦ R.indicator T (z - y i) := fun i ↦
    (hT.indicator hRm).comp (measurable_sub_const _)
  have hm2 : ∀ i, Measurable fun z ↦ T (z - y i) := fun i ↦ hT.comp (measurable_sub_const _)
  have hpt : ∀ i z, {z | ¬(y i ∈ ball a r ↔ z ∈ ball a r)}.indicator (fun z ↦ T (z - y i)) z ≤
      χ i * R.indicator T (z - y i) +
        (ball a r).indicator (fun z ↦ R.indicator T (z - y i)) z + χA i * T (z - y i) := by
    intro i z
    refine indicator_apply_le' (fun (h : ¬(y i ∈ ball a r ↔ z ∈ ball a r)) ↦ ?_)
      fun _ ↦ zero_le
    by_cases hfar : z - y i ∈ R
    · refine le_add_right ?_
      by_cases hz : z ∈ ball a r
      · refine le_add_left ?_
        rw [indicator_of_mem hz, indicator_of_mem hfar]
      · have hi : y i ∈ ball a r := by_contra fun hi ↦ h (iff_of_false hi hz)
        refine le_add_right ?_
        simp only [hχ, indicator_of_mem hi, indicator_of_mem hfar, one_mul, le_refl]
    · refine le_add_left ?_
      have hi : y i ∈ A := mem_shell (not_lt.1 hfar) h
      simp only [hχA, indicator_of_mem hi, one_mul, le_refl]
  have h1 : ∀ i, ∫⁻ z, {z | ¬(y i ∈ ball a r ↔ z ∈ ball a r)}.indicator (fun z ↦ T (z - y i)) z ≤
      χ i * (∫⁻ u, R.indicator T u) + (∫⁻ z in ball a r, R.indicator T (z - y i)) +
        χA i * ∫⁻ u, T u := by
    intro i
    refine (lintegral_mono (hpt i)).trans_eq ?_
    rw [lintegral_add_right _ ((hm2 i).const_mul _),
      lintegral_add_right _ ((hm1 i).indicator measurableSet_ball),
      lintegral_const_mul _ (hm1 i), lintegral_const_mul _ (hm2 i),
      lintegral_indicator measurableSet_ball, lintegral_sub_right_eq_self T (y i),
      lintegral_sub_right_eq_self (R.indicator T) (y i)]
  refine (tsum_le_tsum h1).trans_eq ?_
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
    ← lintegral_tsum fun i ↦ (hm1 i).aemeasurable]

/-- The integral of `T` outside the ball of radius `ρ` is at most the integral of the local
supremum of the reflection of `T` outside the ball of radius `ρ - 1`. -/
private theorem lintegral_indicator_norm_gt_le (T : E → ℝ≥0∞) (ρ : ℝ) :
    ∫⁻ u, {u : E | ρ < ‖u‖}.indicator T u ≤
      ∫⁻ u in {u : E | ρ - 1 < ‖u‖}, sup1 (fun x ↦ T (-x)) u := by
  set R : Set E := {u | ρ < ‖u‖} with hR
  have hRm : MeasurableSet R := measurableSet_lt measurable_const measurable_norm
  have h1 : ∫⁻ u, R.indicator T u = ∫⁻ u, R.indicator (fun x ↦ T (-x)) u := by
    rw [← lintegral_neg_eq_self (μ := volume) (R.indicator T)]
    refine lintegral_congr fun u ↦ ?_
    classical
    simp only [indicator_apply, hR, mem_ofPred_eq, norm_neg]
  rw [h1, lintegral_indicator hRm]
  refine (lintegral_mono (le_sup1 _)).trans (lintegral_mono_set fun u hu ↦ ?_)
  exact (sub_lt_self ρ one_pos).trans hu

omit [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
  [BorelSpace E] in
/-- The sum of the values of `T` at the points `z - y i` far from the origin, given a bound `C` of
the sums over relatively separated families. -/
private theorem tsum_indicator_norm_gt_le {T : E → ℝ≥0∞} {J : Type*} {y : J → E} (z : E)
    (ρ : ℝ) {C : ℝ≥0∞}
    (hC : ∀ S : Set E, ∑' i, S.indicator (fun x ↦ T (-x)) (y i - z) ≤
      C * ∫⁻ u in thickening 1 S, sup1 (fun x ↦ T (-x)) u) :
    ∑' i, {u : E | ρ < ‖u‖}.indicator T (z - y i) ≤
      C * ∫⁻ u in {u : E | ρ - 1 < ‖u‖}, sup1 (fun x ↦ T (-x)) u := by
  set R : Set E := {u | ρ < ‖u‖} with hR
  have h1 : ∀ i, R.indicator T (z - y i) = R.indicator (fun x ↦ T (-x)) (y i - z) := fun i ↦ by
    classical
    simp only [indicator_apply, hR, mem_ofPred_eq, neg_sub, norm_sub_rev z]
  simp only [h1]
  refine (hC R).trans (mul_le_mul' le_rfl (lintegral_mono_set fun u hu ↦ ?_))
  obtain ⟨x, hx, hux⟩ := mem_thickening_iff.1 hu
  have h2 := norm_sub_norm_le x u
  rw [← dist_eq_norm, dist_comm] at h2
  have h3 : ρ < ‖x‖ := hx
  change ρ - 1 < ‖u‖
  linarith

/-- The bound of the three terms of `tsum_lintegral_crossing_le`, as a real number. -/
private theorem mul_counting_le_ofReal (C₁ C₃ : ℝ≥0) (N : ℕ) {w m v : ℝ≥0∞} (hw : w ≠ ∞)
    (hm : m ≠ ∞) (hv : v ≠ ∞) {a b P : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P) :
    (C₁ : ℝ≥0∞) * (N * ENNReal.ofReal (a * b) * w + C₃ * N * w * (ENNReal.ofReal b * v) +
        N * ENNReal.ofReal P * m) =
      ENNReal.ofReal (C₁ * ((N * a + C₃ * N * v.toReal) * b * w.toReal + N * m.toReal * P)) := by
  obtain ⟨w', hw0, rfl⟩ : ∃ w' : ℝ, 0 ≤ w' ∧ w = ENNReal.ofReal w' :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hw).symm⟩
  obtain ⟨m', hm0, rfl⟩ : ∃ m' : ℝ, 0 ≤ m' ∧ m = ENNReal.ofReal m' :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hm).symm⟩
  obtain ⟨v', hv0, rfl⟩ : ∃ v' : ℝ, 0 ≤ v' ∧ v = ENNReal.ofReal v' :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hv).symm⟩
  rw [ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal hm0, ENNReal.toReal_ofReal hv0,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_coe_nnreal (p := C₁),
    ← ENNReal.ofReal_coe_nnreal (p := C₃)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The bound of the sum of the integrals over the pairs on different sides of the sphere, for a
relatively separated family, in terms of the tail `w` of `T`. -/
private theorem tsum_lintegral_mul_crossing_le {T : E → ℝ≥0∞} (hT : Measurable T)
    (hI : ∫⁻ u, T u ≠ ∞) (C₁ C₃ : ℝ≥0) {J : Type*} [Countable J] {N : ℕ} {y : J → E}
    (hy : IsRelSep N y) (hd : Module.finrank ℝ E ≠ 0) (a : E) {r ρ : ℝ} (hr : 1 ≤ r)
    (hρ : 0 ≤ ρ) {w : ℝ≥0∞} (hw : w ≠ ∞) (htail : ∫⁻ u, {u : E | ρ < ‖u‖}.indicator T u ≤ w)
    (hfar : ∀ z, ∑' i, {u : E | ρ < ‖u‖}.indicator T (z - y i) ≤ C₃ * N * w) :
    ∑' i, ∫⁻ z, (C₁ : ℝ≥0∞) * {z | ¬(y i ∈ ball a r ↔ z ∈ ball a r)}.indicator
        (fun z ↦ T (z - y i)) z ≤
      ENNReal.ofReal (C₁ * ((N * 2 ^ Module.finrank ℝ E +
          C₃ * N * (volume (ball (0 : E) 1)).toReal) * r ^ Module.finrank ℝ E * w.toReal +
        N * (∫⁻ u, T u).toReal * ((r + ρ + 1) ^ Module.finrank ℝ E -
          max (r - ρ - 1) 0 ^ Module.finrank ℝ E))) := by
  set d := Module.finrank ℝ E
  set v := volume (ball (0 : E) 1)
  have hv : v ≠ ∞ := measure_ball_lt_top.ne
  have hr0 : 0 < r := one_pos.trans_le hr
  -- the counting of the points
  set P : ℝ := (r + ρ + 1) ^ d - max (r - ρ - 1) 0 ^ d
  have hP : 0 ≤ P := sub_nonneg.2
    (pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by positivity)) _)
  have hχ : ∑' i, (ball a r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y i) ≤
      N * ENNReal.ofReal (2 ^ d * r ^ d) := by
    refine (tsum_indicator_ball_le hy a hr0).trans ?_
    rw [← mul_pow]
    gcongr
    linarith
  have hχA : ∑' i, {x | r - ρ ≤ dist x a ∧ dist x a ≤ r + ρ}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) (y i) ≤ N * ENNReal.ofReal P :=
    tsum_indicator_shell_le hy hd a hr0.le hρ
  have hfarint : ∫⁻ z in ball a r, ∑' i, {u : E | ρ < ‖u‖}.indicator T (z - y i) ≤
      C₃ * N * w * (ENNReal.ofReal (r ^ d) * v) := by
    refine (lintegral_mono hfar).trans_eq ?_
    rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume a hr0]
  simp only [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl ((tsum_lintegral_crossing_le hT y a r ρ).trans
    (add_le_add (add_le_add (mul_le_mul' hχ htail) hfarint)
      (mul_le_mul' hχA le_rfl)))).trans_eq ?_
  exact mul_counting_le_ofReal C₁ C₃ N hw hI hv (by positivity) (by positivity) hP

/-- The error term of `exists_trace_sub_le` tends to zero. -/
private theorem tendsto_trace_error {ω : ℝ → ℝ≥0∞} (hω : Tendsto ω atTop (𝓝 0)) (d : ℕ)
    (C c m : ℝ) :
    Tendsto (fun r : ℝ ↦ if d = 0 then 0 else C * (c * (ω (√r)).toReal +
      m * (((r + √r + 1) ^ d - max (r - √r - 1) 0 ^ d) / r ^ d))) atTop (𝓝 0) := by
  by_cases hd : d = 0
  · simp only [ite_eq_left hd]
    exact tendsto_const_nhds
  simp only [ite_eq_right hd]
  have h1 : Tendsto (fun r : ℝ ↦ (ω (√r)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hω.comp Real.tendsto_sqrt_atTop)
  have h := ((h1.const_mul c).add ((tendsto_shell_div_pow d).const_mul m)).const_mul C
  simpa only [mul_zero, add_zero] using h

/-- For a localized reproducing kernel `K` and a localized matrix `B`, the sum over the points of a
ball of the diagonal of the matrix `B K` and the integral over the ball of the diagonal of the
kernel `∑ K(z, y_i) B_ij K(y_j, z)` differ by `o(r^d)`, uniformly in the centre of the ball. -/
theorem exists_trace_sub_le {Θ W : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (hW : amalgamNorm W < ∞)
    (N : ℕ) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ K : E → E → ℂ, (Continuous fun q : E × E ↦ K q.1 q.2) →
      (∀ x z, ‖K x z‖ₑ ≤ Θ (x - z)) → (∀ x y, ∫ z, K x z * K z y = K x y) →
      ∀ {J : Type u} (y : J → E), IsRelSep N y → ∀ B : J → J → ℂ,
      (∀ i j, ‖B i j‖ₑ ≤ W (y i - y j)) → ∀ (a : E) (r : ℝ), 1 ≤ r →
        ‖(∑' i : y ⁻¹' ball a r, ∑' j, B i j * K (y j) (y i)) -
            ∫ z in ball a r, ∑' q : J × J, K z (y q.1) * B q.1 q.2 * K (y q.2) z‖ ≤
          ε r * r ^ Module.finrank ℝ E := by
  have hd' : Module.finrank ℝ E = 0 ↔ Subsingleton E := Module.finrank_zero_iff
  obtain ⟨C₀, hC₀⟩ := exists_amalgamNorm_sup1_le E
  set T := sup1 Θ
  set T' := sup1 W
  have hTm : Measurable T := measurable_sup1 Θ
  have hT : amalgamNorm T < ∞ := (hC₀ Θ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hΘ)
  have hT' : amalgamNorm T' < ∞ := (hC₀ W).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hW)
  set I := ∫⁻ u, T u
  have hI : I ≠ ∞ := ((lintegral_le_amalgamNorm T).trans_lt hT).ne
  obtain ⟨V, hV, hVsum⟩ := exists_tsum_mul_le.{u} hT' hT N
  obtain ⟨C₁, hC₁⟩ := exists_forall_le_of_amalgamNorm_lt_top hV
  obtain ⟨C₂, hC₂⟩ := exists_tsum_le.{u} E
  obtain ⟨C₃, hC₃⟩ := exists_tsum_indicator_le.{u} E
  set U : E → ℝ≥0∞ := fun x ↦ T (-x) with hUdef
  have hU : amalgamNorm U < ∞ := by rwa [amalgamNorm_comp_neg]
  set ω : ℝ → ℝ≥0∞ := fun ρ ↦ ∫⁻ u in {u : E | ρ - 1 < ‖u‖}, sup1 U u
  have hω : Tendsto ω atTop (𝓝 0) :=
    (tendsto_setLIntegral_norm_gt (measurable_sup1 U) hU.ne).comp
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have hωtop : ∀ ρ, ω ρ ≠ ∞ := fun ρ ↦ ((setLIntegral_le_lintegral _ _).trans_lt hU).ne
  set d := Module.finrank ℝ E
  set v := volume (ball (0 : E) 1)
  set c : ℝ := N * 2 ^ d + C₃ * N * v.toReal
  set ε : ℝ → ℝ := fun r ↦ if d = 0 then 0 else
    C₁ * (c * (ω (√r)).toReal +
      N * I.toReal * (((r + √r + 1) ^ d - max (r - √r - 1) 0 ^ d) / r ^ d)) with hεdef
  refine ⟨ε, tendsto_trace_error hω d C₁ c (N * I.toReal), ?_⟩
  intro K hKc hK hrep J y hy B hB a r hr
  have := hy.countable
  have hr0 : 0 < r := one_pos.trans_le hr
  set ρ := √r with hρdef
  have hρ : 1 ≤ ρ := by rwa [hρdef, Real.one_le_sqrt]
  have hSfin : (y ⁻¹' ball a r).Finite := by
    obtain ⟨N', hN'⟩ := IsRelSep.exists_encard_le.{u} (E := E) N r
    exact finite_of_encard_le_coe (hN' hy a)
  have htrace := enorm_trace_sub_le (T := T) (T' := T') hI (C := C₁)
    (M := C₂ * N * amalgamNorm U) ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)) hU.ne)
    hKc (fun x z ↦ (hK x z).trans (le_sup1 Θ _)) hrep y
    (fun i j ↦ (hB i j).trans (le_sup1 W _)) (fun i z ↦ (hVsum y hy (y i) z).trans (hC₁ _))
    (fun z ↦ by simpa only [hUdef, neg_sub] using hC₂ U N y hy z) a r hSfin
  by_cases hd : d = 0
  · have := hd'.1 hd
    have h0 : ∀ i, {z | ¬(y i ∈ ball a r ↔ z ∈ ball a r)} = (∅ : Set E) := fun i ↦
      eq_empty_of_forall_notMem fun z (hz : ¬(y i ∈ ball a r ↔ z ∈ ball a r)) ↦
        hz (by rw [Subsingleton.elim (y i) z])
    simp only [h0, indicator_empty, mul_zero, lintegral_zero, tsum_zero, nonpos_iff_eq_zero,
      eNorm_eq_zero] at htrace
    simp only [htrace, norm_zero, hεdef, ite_eq_left hd, zero_mul, le_refl]
  -- the tail
  set R : Set E := {u | ρ < ‖u‖}
  have hRω : ∫⁻ u, R.indicator T u ≤ ω ρ := lintegral_indicator_norm_gt_le T ρ
  have hfar : ∀ z, ∑' i, R.indicator T (z - y i) ≤ C₃ * N * ω ρ := fun z ↦
    tsum_indicator_norm_gt_le z ρ fun S ↦ hC₃ U N y hy S z
  -- conclusion
  set P : ℝ := (r + ρ + 1) ^ d - max (r - ρ - 1) 0 ^ d with hPdef
  have hP : 0 ≤ P := sub_nonneg.2
    (pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by positivity)) _)
  set Q : ℝ := C₁ * (c * r ^ d * (ω ρ).toReal + N * I.toReal * P) with hQdef
  have hQ : 0 ≤ Q := by positivity
  have hfinal : ∑' i, ∫⁻ z, (C₁ : ℝ≥0∞) * {z | ¬(y i ∈ ball a r ↔ z ∈ ball a r)}.indicator
      (fun z ↦ T (z - y i)) z ≤ ENNReal.ofReal Q :=
    tsum_lintegral_mul_crossing_le hTm hI C₁ C₃ hy hd a hr (zero_le_one.trans hρ) (hωtop ρ)
      hRω hfar
  have hnorm := htrace.trans hfinal
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hQ] at hnorm
  refine hnorm.trans_eq ?_
  have hrd : r ^ d ≠ 0 := (pow_pos hr0 _).ne'
  simp only [hQdef, hεdef, ite_eq_right hd, ← hρdef, ← hPdef]
  field_simp

end SD
