/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Frame
public import StrictDensity.Abstract.WeakSets

/-!
# Weak limits of Fekete points

Theorem 7.6: in a uniformly localizable space there is a set which is interpolating from `ℓ¹` to
`V^∞` and sampling from `V¹` to `ℓ^∞` with constant `1`.

## Implementation notes

* The determinant argument (`exists_det_basis_ne_zero`, `exists_fekete`) is adapted from
  `BeurlingLandau/Fekete.lean` of the project MR2956935 (same author, Apache 2.0).
* The common subsequence for the countably many Lagrange functions is obtained from compactness of
  a countable product in `C(E, ℂ)` instead of a diagonal argument.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate ZeroAtInfty

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The determinant of the values of a basis of a space of functions does not vanish at some
points. -/
theorem exists_det_basis_ne_zero {X : Type*} {P : Submodule ℂ (X → ℂ)} {n : ℕ}
    (b : Module.Basis (Fin n) ℂ P) :
    ∃ x : Fin n → X, (Matrix.of fun i j ↦ (b i : X → ℂ) (x j)).det ≠ 0 := by
  -- Adapted from `BeurlingLandau.exists_det_ne_zero` (project MR2956935, same author, Apache 2.0).
  set v : X → (Fin n → ℂ) := fun x i ↦ (b i : X → ℂ) x with hv
  have htop : Submodule.span ℂ (range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hbot⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    set a : Fin n → ℂ := fun i ↦ f (Pi.single i 1)
    have hfa : ∀ w : Fin n → ℂ, f w = ∑ i, w i * a i := fun w ↦ by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp only [map_sum, map_smul, smul_eq_mul, a]
    have hsum : ∑ i, a i • b i = 0 := by
      apply Subtype.ext
      funext x
      have h0 : f (v x) = 0 := by
        have : f (v x) ∈ (Submodule.span ℂ (range v)).map f :=
          Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self x))
        rwa [hbot, Submodule.mem_bot] at this
      rw [hfa] at h0
      simpa [hv, mul_comm] using h0
    have ha := Fintype.linearIndependent_iff.1 b.linearIndependent a hsum
    exact hf (LinearMap.ext fun w ↦ by simp [hfa, ha])
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent ℂ (range v)
  have : Finite t := hli.finite
  have : Fintype t := Fintype.ofFinite t
  let B : Module.Basis t ℂ (Fin n → ℂ) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, htop])
  have hcard : Fintype.card t = n := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e : Fin n ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hx : ∀ j, ∃ x, v x = (e j : Fin n → ℂ) := fun j ↦ hts (e j).property
  choose x hx using hx
  refine ⟨x, ?_⟩
  have hcol : LinearIndependent ℂ (Matrix.of fun i j ↦ (b i : X → ℂ) (x j)).col := by
    have : (Matrix.of fun i j ↦ (b i : X → ℂ) (x j)).col = fun j ↦ (e j : Fin n → ℂ) := by
      funext j
      rw [← hx j]
      rfl
    rw [this]
    exact hli.comp e e.injective
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hcol
  exact hcol.ne_zero

/-- **Cramer's rule at Fekete points.** If the determinant of the values `v (z j) i` has maximal
modulus, then the coefficients of `v x` in the basis of the columns have modulus at most `1`. -/
private theorem norm_inv_mulVec_le_one {X : Type*} {n : ℕ} (v : X → Fin n → ℂ) (z : Fin n → X)
    (hdet : (Matrix.of fun i j ↦ v (z j) i).det ≠ 0)
    (hz : ∀ y : Fin n → X, ‖(Matrix.of fun i j ↦ v (y j) i).det‖ ≤
      ‖(Matrix.of fun i j ↦ v (z j) i).det‖) (j : Fin n) (x : X) :
    ‖((Matrix.of fun i j ↦ v (z j) i)⁻¹.mulVec (v x)) j‖ ≤ 1 := by
  set A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ v (z j) i with hA
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have h1 : A.det * (A⁻¹.mulVec (v x)) j = (A.updateCol j (v x)).det := by
    have h2 : A.mulVec (A⁻¹.mulVec (v x)) = v x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    have h3 : A.cramer (v x) = A.det • A⁻¹.mulVec (v x) := by
      conv_lhs => rw [← h2]
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← Matrix.cramer_apply, h3]
    rfl
  have h4 : A.updateCol j (v x) = Matrix.of fun i k ↦ v (Function.update z j x k) i := by
    ext i k
    rw [Matrix.updateCol_apply]
    rcases eq_or_ne k j with rfl | hk
    · simp
    · simp [hk, hA]
  have h5 : ‖A.det * (A⁻¹.mulVec (v x)) j‖ ≤ ‖A.det‖ * 1 := by
    rw [h1, h4, mul_one]
    exact hz _
  rw [norm_mul] at h5
  exact le_of_mul_le_mul_left h5 (norm_pos_iff.2 hdet)

/-- A space of dimension `n` with `n` functions that interpolate `n` points with a nonzero
determinant of values: every function of the space is recovered from its values at the points. -/
private theorem eq_sum_of_interpolation {X : Type*} {P : Submodule ℂ (X → ℂ)} {n : ℕ}
    (b : Module.Basis (Fin n) ℂ P) (z : Fin n → X)
    (hdet : (Matrix.of fun i j ↦ (b i : X → ℂ) (z j)).det ≠ 0) {L : Fin n → X → ℂ}
    (hmem : ∀ j, L j ∈ P) (hdelta : ∀ i j, L i (z j) = if i = j then 1 else 0) {f : X → ℂ}
    (hf : f ∈ P) (x : X) : f x = ∑ j, f (z j) * L j x := by
  set g : P := ⟨f, hf⟩ - ∑ j, f (z j) • ⟨L j, hmem j⟩ with hg
  have hgz : ∀ k, (g : X → ℂ) (z k) = 0 := by
    intro k
    simp [hg, hdelta]
  have hrepr : ∀ y, (g : X → ℂ) y = ∑ i, b.repr g i * (b i : X → ℂ) y := by
    intro y
    have := congrArg (fun q : P ↦ (q : X → ℂ) y) (b.sum_repr g)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hc0 : (fun i ↦ b.repr g i) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hdet ?_
    funext k
    have := hrepr (z k)
    rw [hgz] at this
    exact this.symm
  have : (g : X → ℂ) x = 0 := by
    rw [hrepr]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [congrFun hc0 i, Pi.zero_apply, zero_mul]
  simpa [hg, sub_eq_zero] using this

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- For functions that vanish at infinity, the determinant of their values at `n` points attains a
positive maximum of its modulus. -/
private theorem exists_forall_norm_det_le {P : Submodule ℂ (E → ℂ)} {n : ℕ}
    (b : Module.Basis (Fin n) ℂ P) (hc : ∀ f ∈ P, Continuous f)
    (h0 : ∀ f ∈ P, Tendsto f (cocompact E) (𝓝 0)) :
    ∃ z : Fin n → E, (Matrix.of fun i j ↦ (b i : E → ℂ) (z j)).det ≠ 0 ∧
      ∀ y : Fin n → E, ‖(Matrix.of fun i j ↦ (b i : E → ℂ) (y j)).det‖ ≤
        ‖(Matrix.of fun i j ↦ (b i : E → ℂ) (z j)).det‖ := by
  set M : (Fin n → E) → Matrix (Fin n) (Fin n) ℂ :=
    fun y ↦ Matrix.of fun i j ↦ (b i : E → ℂ) (y j)
  have hcont : Continuous fun y ↦ ‖(M y).det‖ :=
    (Continuous.matrix_det (continuous_matrix fun i j ↦
      (hc _ (b i).property).comp (continuous_apply j))).norm
  have hbd : ∀ i, ∃ C : ℝ, ∀ x, ‖(b i : E → ℂ) x‖ ≤ C := fun i ↦ by
    obtain ⟨C, hC⟩ := (ZeroAtInftyContinuousMap.isBounded_range
      ⟨⟨_, hc _ (b i).property⟩, h0 _ (b i).property⟩).exists_norm_le
    exact ⟨C, fun x ↦ hC _ (mem_range_self x)⟩
  choose C hC using hbd
  have htend : Tendsto (fun y ↦ (M y).det) (cocompact (Fin n → E)) (𝓝 0) := by
    rw [← coprodᵢ_cocompact, Filter.coprodᵢ, tendsto_iSup]
    intro j
    simp only [Matrix.det_apply]
    rw [show (0 : ℂ) = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun σ _ ↦ Tendsto.const_smul ?_ _
    have hprod : ∀ y : Fin n → E, ∏ i, M y (σ i) i =
        (b (σ j) : E → ℂ) (y j) * ∏ i ∈ Finset.univ.erase j, (b (σ i) : E → ℂ) (y i) :=
      fun y ↦ (Finset.mul_prod_erase _ (fun i ↦ M y (σ i) i) (Finset.mem_univ j)).symm
    simp only [hprod]
    refine ((h0 _ (b (σ j)).property).comp tendsto_comap).zero_mul_isBoundedUnder_le ?_
    refine isBoundedUnder_of ⟨∏ i ∈ Finset.univ.erase j, C (σ i), fun y ↦ ?_⟩
    rw [Function.comp_apply, norm_prod]
    gcongr with i _
    exact hC _ _
  obtain ⟨y₀, hy₀⟩ := exists_det_basis_ne_zero b
  obtain ⟨z, hz⟩ : ∃ z, ∀ y, ‖(M y).det‖ ≤ ‖(M z).det‖ := by
    refine hcont.exists_forall_ge' y₀ ?_
    have := htend.norm
    rw [norm_zero] at this
    exact this.eventually_le_const (norm_pos_iff.2 hy₀)
  refine ⟨z, fun h ↦ hy₀ (norm_le_zero_iff.1 ?_), hz⟩
  have := hz y₀
  rwa [h, norm_zero] at this
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- Fekete points of a finite-dimensional space of continuous functions that vanish at infinity:
Lagrange functions bounded by `1`. -/
theorem exists_fekete {P : Submodule ℂ (E → ℂ)} [FiniteDimensional ℂ P]
    (hc : ∀ f ∈ P, Continuous f) (h0 : ∀ f ∈ P, Tendsto f (cocompact E) (𝓝 0)) :
    ∃ (s : Finset E) (l : E → E → ℂ), (∀ a ∈ s, l a ∈ P) ∧ (∀ a ∈ s, ∀ x, ‖l a x‖ ≤ 1) ∧
      (open scoped Classical in ∀ a ∈ s, ∀ b ∈ s, l a b = if a = b then 1 else 0) ∧
      ∀ f ∈ P, ∀ x, f x = ∑ a ∈ s, f a * l a x := by
  classical
  set n := Module.finrank ℂ P
  set b : Module.Basis (Fin n) ℂ P := Module.finBasis ℂ P
  obtain ⟨z, hdet, hz⟩ := exists_forall_norm_det_le b hc h0
  set A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (b i : E → ℂ) (z j) with hAdef
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  set L : Fin n → E → ℂ := fun j x ↦ (A⁻¹.mulVec fun i ↦ (b i : E → ℂ) x) j with hL
  have hmem : ∀ j, L j ∈ P := by
    intro j
    have : L j = ((∑ i, A⁻¹ j i • b i : P) : E → ℂ) := by
      funext x
      simp [hL, Matrix.mulVec, dotProduct]
    rw [this]
    exact Submodule.coe_mem _
  have hdelta : ∀ i j, L i (z j) = if i = j then 1 else 0 := by
    intro i j
    have : L i (z j) = (A⁻¹ * A) i j := by
      simp [hL, hAdef, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [this, Matrix.nonsing_inv_mul A hunit, Matrix.one_apply]
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun k ↦ by simp [hAdef, hij])
  have hbound : ∀ j x, ‖L j x‖ ≤ 1 := fun j x ↦
    norm_inv_mulVec_le_one (fun x i ↦ (b i : E → ℂ) x) z hdet hz j x
  have hrepr : ∀ f ∈ P, ∀ x, f x = ∑ j, f (z j) * L j x := fun f hf x ↦
    eq_sum_of_interpolation b z hdet hmem hdelta hf x
  set l : E → E → ℂ := fun a x ↦ ∑ j, if z j = a then L j x else 0
  have hl : ∀ j, l (z j) = L j := by
    intro j
    funext x
    simp [l, hinj.eq_iff]
  refine ⟨Finset.univ.image z, l, ?_, ?_, ?_, fun f hf x ↦ ?_⟩
  · simp only [Finset.forall_mem_image, hl]
    exact fun j _ ↦ hmem j
  · simp only [Finset.forall_mem_image, hl]
    exact fun j _ ↦ hbound j
  · simp only [Finset.forall_mem_image, hl]
    intro i _ j _
    simp only [hdelta, hinj.eq_iff]
  · rw [Finset.sum_image hinj.injOn]
    simp only [hl]
    exact hrepr f hf x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A continuous function is bounded everywhere by its essential supremum. -/
theorem enorm_le_eLpNorm_top {f : E → ℂ} (hf : Continuous f) (x : E) :
    ‖f x‖ₑ ≤ eLpNorm f ∞ volume := by
  have hd := Measure.dense_of_ae (μ := volume) (p := fun y ↦ ‖f y‖ₑ ≤ eLpNorm f ∞ volume) (by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup)
  have hcl : IsClosed {y | ‖f y‖ₑ ≤ eLpNorm f ∞ volume} := isClosed_le hf.eNorm continuous_const
  have := hd x
  rwa [hcl.closure_eq] at this

/-- A function dominated by a translate of an envelope of the amalgam space vanishes at
infinity. -/
private theorem tendsto_zero_of_enorm_le_envelope {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞)
    {f : E → ℂ} {γ : E} (hf : ∀ x, ‖f x‖ₑ ≤ Θ (x - γ)) : Tendsto f (cocompact E) (𝓝 0) := by
  have := FiniteDimensional.proper_real E
  have : (cocompact E).IsCountablyGenerated :=
    Metric.cobounded_eq_cocompact (α := E) ▸ inferInstance
  have h0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have htop : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hm : Measurable fun u ↦ sup1 Θ (u - γ) :=
    (measurable_sup1 Θ).comp (measurable_id.sub_const γ)
  have hfin : ∫⁻ u, sup1 Θ (u - γ) ≠ ∞ := by
    rw [lintegral_sub_right_eq_self, ← amalgamNorm_eq]
    exact hΘ.ne
  have hint : Tendsto (fun x : E ↦ ∫⁻ u, (ball x 1).indicator (fun u ↦ sup1 Θ (u - γ)) u)
      (cocompact E) (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∫⁻ _ : E, 0 by simp]
    refine tendsto_lintegral_filter_of_dominated_convergence _
      (Eventually.of_forall fun x ↦ hm.indicator measurableSet_ball)
      (Eventually.of_forall fun x ↦ Eventually.of_forall fun u ↦ indicator_le_self _ _ _) hfin
      (Eventually.of_forall fun u ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isCompact_closedBall u 1).compl_mem_cocompact] with x hx
    rw [indicator_of_notMem]
    exact fun h ↦ hx (mem_closedBall_comm.1 (ball_subset_closedBall h))
  have hle : ∀ x, ‖f x‖ₑ ≤ (∫⁻ u, (ball x 1).indicator (fun u ↦ sup1 Θ (u - γ)) u) /
      volume (ball (0 : E) 1) := by
    intro x
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop), lintegral_indicator measurableSet_ball,
      ← Measure.addHaar_ball_center volume x, ← setLIntegral_const]
    refine setLIntegral_mono hm fun u hu ↦ (hf x).trans (le_sup1_of_mem_ball Θ ?_)
    rw [mem_ball, dist_sub_right, dist_comm]
    exact hu
  have hdiv := ENNReal.Tendsto.div_const hint (Or.inr h0)
  rw [ENNReal.zero_div] at hdiv
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun _ ↦ zero_le) hle)
  simpa [Function.comp_def] using this

/-- Sums of a finite combination of translates of envelopes over relatively separated finite sets
have uniformly small tails. -/
private theorem exists_tail_le {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) {ι : Type*}
    (S : Finset ι) (c : ι → ℂ) (p : ι → E) (N0 : ℕ) {f : E → ℂ}
    (hle : ∀ b, ‖f b‖ₑ ≤ ∑ γ ∈ S, ‖c γ‖ₑ * Θ (b - p γ)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : Finset E, IsRelSep N0 ((↑) : ↥(t : Set E) → E) →
      ∑ b ∈ t.filter (fun b ↦ R < ‖b‖), ‖f b‖ₑ ≤ ε := by
  classical
  obtain ⟨C, hC⟩ := exists_tsum_indicator_le E
  set tail : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ u in {u : E | t < ‖u‖}, sup1 Θ u
  have htail0 : Tendsto tail atTop (𝓝 0) :=
    tendsto_setLIntegral_norm_gt (measurable_sup1 Θ) (by rw [← amalgamNorm_eq]; exact hΘ.ne)
  have hsum0 : Tendsto (fun R : ℝ ↦ ∑ γ ∈ S, ‖c γ‖ₑ * (C * N0 * tail (R - ‖p γ‖ - 1)))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ γ ∈ S, ‖c γ‖ₑ * (C * N0 * 0) by simp]
    refine tendsto_finsetSum _ fun γ _ ↦
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (htail0.comp ?_)
        (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _))))
        (Or.inr eNorm_ne_top)
    simp only [sub_sub, sub_eq_add_neg _ (_ + (1 : ℝ))]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  obtain ⟨R, hR, hR0⟩ := ((hsum0.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
  refine ⟨R, hR0, fun t ht ↦ le_trans ?_ hR⟩
  refine (Finset.sum_le_sum fun b _ ↦ hle b).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun γ _ ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  set T : Set E := {u | R - ‖p γ‖ < ‖u‖}
  have h1 : ∑ b ∈ t.filter (fun b ↦ R < ‖b‖), Θ (b - p γ) ≤
      ∑' b : ↥(t : Set E), T.indicator Θ ((b : E) - p γ) := by
    rw [Finset.tsum_subtype' t fun b ↦ T.indicator Θ (b - p γ), Finset.sum_filter]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    split_ifs with hb
    · rw [indicator_of_mem]
      have := norm_le_norm_sub_add b (p γ)
      change R - ‖p γ‖ < ‖b - p γ‖
      linarith
    · exact zero_le
  refine h1.trans ((hC Θ N0 _ ht T (p γ)).trans (mul_le_mul_right ?_ _))
  refine lintegral_mono_set fun u hu ↦ ?_
  obtain ⟨v, hv, huv⟩ := mem_thickening_iff.1 hu
  have hv' : R - ‖p γ‖ < ‖v‖ := hv
  have := norm_le_norm_add_norm_sub u v
  rw [← dist_eq_norm] at this
  change R - ‖p γ‖ - 1 < ‖u‖
  linarith

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- An inequality `M ≤ ∑_{b ∈ s j} ‖f b‖` passes to the weak limit of the separated sets `s j`,
provided that the sums have uniformly small tails. -/
theorem le_tsum_enorm_of_weakConv {f : E → ℂ} (hfc : Continuous f) {s : ℕ → Finset E} {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ j, ∀ a ∈ s j, ∀ b ∈ s j, a ≠ b → δ ≤ dist a b) {Λ : Set E}
    (hΛ : WeakConv (fun j ↦ (s j : Set E)) Λ)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ j,
      ∑ b ∈ (s j).filter (fun b ↦ R < ‖b‖), ‖f b‖ₑ ≤ ε)
    {M : ℝ≥0∞} (hM : ∀ᶠ j in atTop, M ≤ ∑ b ∈ s j, ‖f b‖ₑ) : M ≤ ∑' a : Λ, ‖f a‖ₑ := by
  classical
  have := FiniteDimensional.proper_real E
  have hΛsep : IsSeparated Λ := ⟨δ, hδ, hΛ.le_dist hsep⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
  obtain ⟨R, hR0, htailR⟩ := htail _ hε2
  -- the points in the ball
  have hTfin : (Λ ∩ closedBall 0 (R + 1)).Finite := by
    obtain ⟨M, hM⟩ := (hΛsep.isRelativelySeparated).exists_encard_inter_closedBall_le (R + 1)
    exact finite_of_encard_le_coe (hM 0)
  set T := hTfin.toFinset
  set ε' : ℝ≥0∞ := ε / 2 / (T.card + 1) with hε'
  have hε'0 : 0 < ε' := ENNReal.div_pos hε2.ne' (by simp)
  have hcontT : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ T, ∀ w, dist w z < η → ‖f w‖ₑ ≤ ‖f z‖ₑ + ε' := by
    refine (eventually_all_finset T).2 fun z _ ↦ ?_
    have : ∀ᶠ w in 𝓝 z, ‖f w‖ₑ ≤ ‖f z‖ₑ + ε' :=
      (hfc.eNorm.tendsto z).eventually_le_const
        (ENNReal.lt_add_right eNorm_ne_top hε'0.ne')
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 this
    filter_upwards [Ioo_mem_nhdsGT hr] with η hη w hw
    exact hr' (hw.trans hη.2)
  obtain ⟨η, hη, hη0, hηδ⟩ := (hcontT.and (Ioo_mem_nhdsGT
    (lt_min (half_pos hδ) one_pos))).exists
  have hηδ2 : η < δ / 2 := hηδ.trans_le (min_le_left _ _)
  have hη1 : η < 1 := hηδ.trans_le (min_le_right _ _)
  obtain ⟨j, hj, hjM⟩ := ((hΛ (R + 1) η (by positivity) hη0).and hM).exists
  have hnear : ∀ b : E, ∃ z, b ∈ (s j).filter (fun b ↦ ¬ R < ‖b‖) → z ∈ T ∧ dist b z < η := by
    intro b
    by_cases hb : b ∈ (s j).filter (fun b ↦ ¬ R < ‖b‖)
    swap
    · exact ⟨0, fun h ↦ absurd h hb⟩
    obtain ⟨hbs, hbR⟩ := Finset.mem_filter.1 hb
    rw [not_lt] at hbR
    obtain ⟨z, hz, hbz⟩ := mem_thickening_iff.1
      (hj.2 ⟨hbs, mem_ball_zero_iff.2 (hbR.trans_lt (lt_add_one R))⟩)
    refine ⟨z, fun _ ↦ ⟨hTfin.mem_toFinset.2 ⟨hz, ?_⟩, hbz⟩⟩
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub b z
    rw [← dist_eq_norm] at this
    linarith
  choose π hπ using hnear
  set B := (s j).filter (fun b ↦ ¬ R < ‖b‖)
  have hπinj : InjOn π B := by
    intro a ha b hb hab
    by_contra hne
    have h1 := (hπ a ha).2
    have h2 := (hπ b hb).2
    rw [← hab] at h2
    have h3 := dist_triangle_right a b (π a)
    linarith [hsep j a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hne]
  have hin : ∑ b ∈ B, ‖f b‖ₑ ≤ (∑' a : Λ, ‖f a‖ₑ) + ε / 2 := by
    calc ∑ b ∈ B, ‖f b‖ₑ ≤ ∑ b ∈ B, (‖f (π b)‖ₑ + ε') :=
          Finset.sum_le_sum fun b hb ↦ hη _ (hπ b hb).1 _ (hπ b hb).2
      _ = ∑ z ∈ B.image π, ‖f z‖ₑ + B.card * ε' := by
          rw [Finset.sum_add_distrib, Finset.sum_image hπinj, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ T, ‖f z‖ₑ + (T.card + 1) * ε' := by
          have hsub : B.image π ⊆ T := Finset.image_subset_iff.2 fun b hb ↦ (hπ b hb).1
          have hcard : B.card ≤ T.card :=
            (Finset.card_image_of_injOn hπinj).symm.trans_le (Finset.card_le_card hsub)
          refine add_le_add (Finset.sum_le_sum_of_subset hsub) (mul_le_mul_left ?_ _)
          exact_mod_cast hcard.trans (Nat.le_succ _)
      _ ≤ (∑' a : Λ, ‖f a‖ₑ) + ε / 2 := by
          refine add_le_add ?_ (by rw [hε']; exact ENNReal.mul_div_le)
          have hTΛ : (T : Set E) ⊆ Λ := fun z hz ↦ (hTfin.mem_toFinset.1 hz).1
          rw [← Finset.tsum_subtype' T fun z ↦ ‖f z‖ₑ]
          exact tsum_mono_subtype (fun z ↦ ‖f z‖ₑ) hTΛ
  calc M ≤ ∑ b ∈ s j, ‖f b‖ₑ := hjM
    _ = ∑ b ∈ (s j).filter (fun b ↦ R < ‖b‖), ‖f b‖ₑ + ∑ b ∈ B, ‖f b‖ₑ :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ ε / 2 + ((∑' a : Λ, ‖f a‖ₑ) + ε / 2) := add_le_add (htailR j) hin
    _ = (∑' a : Λ, ‖f a‖ₑ) + ε := by
        rw [add_left_comm, ENNReal.add_halves]

/-- The inequality `‖f‖_∞ ≤ ∑_{λ ∈ Λ} |f(λ)|` on `V¹` follows from the same inequality for the
partial sums of the frame expansion. -/
private theorem eLpNorm_top_le_of_partialSums {Γ : Set E} {Θ : E → ℝ≥0∞} {F G : Γ → E → ℂ}
    {K : E → E → ℂ} (h : IsLocFrame Γ Θ F G K) {Λ : Set E} {N0 : ℕ}
    (hΛrel : IsRelSep N0 ((↑) : Λ → E)) {S : ℕ → Finset Γ}
    (hSlim : Tendsto S atTop atTop)
    (hS : ∀ (c : Γ → ℂ) n x, ‖∑ γ ∈ S n, c γ * F γ x‖ₑ ≤
      ∑' a : Λ, ‖∑ γ ∈ S n, c γ * F γ a‖ₑ)
    {f : E → ℂ} (hf : f ∈ rangeSpace F 1) : eLpNorm f ∞ volume ≤ ∑' a : Λ, ‖f a‖ₑ := by
  have hΘ := h.amalgamNorm_lt_top
  obtain ⟨c, hc1, hcf⟩ := hf
  have hcsum : ∑' γ, ‖c γ‖ₑ ≠ ∞ := by
    rw [lpNorm, ite_eq_right ENNReal.one_ne_top] at hc1
    simpa using hc1.ne
  obtain ⟨CΘ, hCΘ⟩ := exists_forall_le_of_amalgamNorm_lt_top hΘ
  obtain ⟨C, hC⟩ := exists_tsum_le E
  set B : ℝ≥0∞ := max (CΘ : ℝ≥0∞) (C * N0 * amalgamNorm Θ)
  have hBtop : B ≠ ∞ := (max_lt ENNReal.coe_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top _)) hΘ)).ne
  set fn : ℕ → E → ℂ := fun n x ↦ ∑ γ ∈ S n, c γ * F γ x
  set r : ℕ → ℝ≥0∞ := fun n ↦ ∑' γ : {γ // γ ∉ S n}, ‖c γ‖ₑ
  have hr : Tendsto r atTop (𝓝 0) := (ENNReal.tendsto_tsum_compl_atTop_zero hcsum).comp hSlim
  have hdiff : ∀ n x, ‖f x - fn n x‖ₑ ≤ ∑' γ : {γ // γ ∉ S n}, ‖c γ‖ₑ * Θ (x - (γ : Γ)) := by
    intro n x
    have hsm : Summable fun γ ↦ c γ * F γ x := by
      refine Summable.of_eNorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hcsum
        (ENNReal.coe_ne_top (r := CΘ))) ?_)
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun γ ↦ ?_
      rw [eNorm_mul]
      exact mul_le_mul_right ((h.norm_left_le γ x).trans (hCΘ _)) _
    have heq : f x - fn n x = ∑' γ : {γ // γ ∉ S n}, c γ * F γ x := by
      rw [hcf, ← hsm.sum_add_tsum_subtype_compl (S n)]
      ring
    rw [heq]
    refine (eNorm_tsum_le_tsum_eNorm).trans (tsum_le_tsum fun γ ↦ ?_)
    rw [eNorm_mul]
    exact mul_le_mul_right (h.norm_left_le _ x) _
  have hpt : ∀ n x, ‖f x - fn n x‖ₑ ≤ r n * B := by
    intro n x
    refine (hdiff n x).trans ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun γ ↦
      mul_le_mul_right ((hCΘ _).trans (le_max_left _ _)) _
  have hsumΛ : ∀ n, ∑' a : Λ, ‖f a - fn n a‖ₑ ≤ r n * B := by
    intro n
    refine (tsum_le_tsum fun a : Λ ↦ hdiff n a).trans ?_
    rw [tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun γ ↦ ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((hC Θ N0 _ hΛrel _).trans (le_max_right _ _)) _
  have hmain : ∀ x, ‖f x‖ₑ ≤ ∑' a : Λ, ‖f a‖ₑ := by
    intro x
    have hbound : ∀ n, ‖f x‖ₑ ≤ (∑' a : Λ, ‖f a‖ₑ) + (r n * B + r n * B) := by
      intro n
      have h1 : ∑' a : Λ, ‖fn n a‖ₑ ≤ (∑' a : Λ, ‖f a‖ₑ) + r n * B := by
        refine le_trans ?_ (add_le_add_right (hsumΛ n) _)
        rw [← tsum_add]
        refine tsum_le_tsum fun a ↦ ?_
        have : fn n a = f a + -(f a - fn n a) := by ring
        conv_lhs => rw [this]
        exact (eNorm_add_le _ _).trans_eq (by rw [eNorm_neg])
      calc ‖f x‖ₑ = ‖fn n x + (f x - fn n x)‖ₑ := by rw [add_sub_cancel]
        _ ≤ ‖fn n x‖ₑ + ‖f x - fn n x‖ₑ := eNorm_add_le _ _
        _ ≤ ((∑' a : Λ, ‖f a‖ₑ) + r n * B) + r n * B :=
            add_le_add ((hS c n x).trans h1) (hpt n x)
        _ = _ := add_assoc _ _ _
    have hrB : Tendsto (fun n ↦ r n * B) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const hr (Or.inr hBtop)
      rwa [zero_mul] at this
    have := (hrB.add hrB).const_add (∑' a : Λ, ‖f a‖ₑ)
    rw [add_zero, add_zero] at this
    exact ge_of_tendsto' this hbound
  have hfnc : ∀ n, Continuous (fn n) := fun n ↦
    continuous_finsetSum _ fun γ _ ↦ continuous_const.mul (h.continuous_left γ)
  have hfc : Continuous f := by
    refine TendstoUniformly.continuous (F := fn) (p := atTop) ?_
      (Frequently.of_forall hfnc)
    refine EMetric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    have hrB : Tendsto (fun n ↦ r n * B) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const hr (Or.inr hBtop)
      rwa [zero_mul] at this
    filter_upwards [hrB.eventually_lt_const hε] with n hn x
    rw [eDist_eq_eNorm_sub]
    exact (hpt n x).trans_lt hn
  rw [eLpNorm_exponent_top hfc.aestronglyMeasurable]
  exact essSup_le_of_ae_le _ (Eventually.of_forall hmain)

/-- Countably many bounded sequences of `V^∞` have a common subsequence that converges locally
uniformly. -/
theorem IsLocFrame.exists_subseq_tendstoLocallyUniformly_family {Γ : Set E} {Θ : E → ℝ≥0∞}
    {F G : Γ → E → ℂ} {K : E → E → ℂ} (h : IsLocFrame Γ Θ F G K) {ι : Type*} [Countable ι]
    {f : ι → ℕ → E → ℂ} (hf : ∀ i j, f i j ∈ rangeSpace F ∞) (hc : ∀ i j, Continuous (f i j))
    {C : ℝ} (hC : ∀ i j x, ‖f i j x‖ ≤ C) :
    ∃ (k : ℕ → ℕ) (g : ι → E → ℂ), StrictMono k ∧ (∀ i, g i ∈ rangeSpace F ∞) ∧
      (∀ i, Continuous (g i)) ∧ (∀ i x, ‖g i x‖ ≤ C) ∧
      ∀ i, TendstoLocallyUniformly (fun j ↦ f i (k j)) (g i) atTop := by
  have := FiniteDimensional.proper_real E
  set S : Set C(E, ℂ) := {g | ⇑g ∈ rangeSpace F ∞ ∧ ∀ x, ‖g x‖ ≤ C}
  have hS : IsSeqCompact S := by
    intro u hu
    obtain ⟨k, g, hk, hg, hgC, hlim⟩ := h.exists_subseq_tendstoLocallyUniformly
      (f := fun j ↦ ⇑(u j)) (fun j ↦ (hu j).1) (fun j ↦ (hu j).2)
    have hgc : Continuous g :=
      hlim.continuous (Frequently.of_forall fun j ↦ (u (k j)).continuous)
    exact ⟨⟨g, hgc⟩, ⟨hg, hgC⟩, k, hk, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hlim⟩
  have hcomp : IsCompact (univ.pi fun _ : ι ↦ S) := isCompact_univ_pi fun _ ↦ hS.isCompact
  obtain ⟨g, hg, k, hk, hlim⟩ := hcomp.tendsto_subseq
    (x := fun j i ↦ (⟨f i j, hc i j⟩ : C(E, ℂ))) fun j i _ ↦ ⟨hf i j, hC i j⟩
  refine ⟨k, fun i ↦ g i, hk, fun i ↦ (hg i trivial).1, fun i ↦ (g i).continuous,
    fun i ↦ (hg i trivial).2, fun i ↦ ?_⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (tendsto_pi_nhds.1 hlim i)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A finite combination of the functions of a frame belongs to `V^∞`. -/
private theorem sum_mul_mem_rangeSpace_top {Γ : Set E} (S : Finset Γ) (c : Γ → ℂ)
    (F : Γ → E → ℂ) : (fun x ↦ ∑ γ ∈ S, c γ * F γ x) ∈ rangeSpace F ∞ := by
  classical
  refine ⟨fun γ ↦ if γ ∈ S then c γ else 0, ?_, fun x ↦ ?_⟩
  · rw [lpNorm, ite_eq_left rfl]
    refine lt_of_le_of_lt (iSup_le fun γ ↦ ?_)
      (ENNReal.sum_lt_top.2 fun γ (_ : γ ∈ S) ↦ eNorm_lt_top (x := c γ))
    by_cases hγ : γ ∈ S
    · simp only [ite_eq_left hγ]
      exact Finset.single_le_sum (f := fun γ ↦ ‖c γ‖ₑ) (fun _ _ ↦ zero_le) hγ
    · simp [hγ]
  · rw [tsum_eq_sum (s := S) fun γ hγ ↦ by simp [hγ]]
    exact Finset.sum_congr rfl fun γ hγ ↦ by simp [hγ]

/-- The functions of the span of finitely many functions of a frame are finite combinations of
them, continuous, vanish at infinity and belong to `V^∞`. -/
private theorem IsLocFrame.span_properties {Γ : Set E} {Θ : E → ℝ≥0∞} {F G : Γ → E → ℂ}
    {K : E → E → ℂ} (h : IsLocFrame Γ Θ F G K) (S : Finset Γ) :
    ∀ f ∈ Submodule.span ℂ (F '' (S : Set Γ)),
      (∃ c : Γ → ℂ, ∀ x, f x = ∑ γ ∈ S, c γ * F γ x) ∧ Continuous f ∧
        Tendsto f (cocompact E) (𝓝 0) ∧ f ∈ rangeSpace F ∞ := by
  intro f hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 hf
  have hfc : f = fun x ↦ ∑ γ ∈ S, c γ * F γ x := by
    funext x
    simp [← hc]
  refine ⟨⟨c, fun x ↦ congrFun hfc x⟩, ?_, ?_, ?_⟩ <;> rw [hfc]
  · exact continuous_finsetSum _ fun γ _ ↦ continuous_const.mul (h.continuous_left γ)
  · rw [show (0 : ℂ) = ∑ γ ∈ S, c γ * 0 by simp]
    exact tendsto_finsetSum _ fun γ _ ↦
      (tendsto_zero_of_enorm_le_envelope h.amalgamNorm_lt_top (h.norm_left_le γ)).const_mul _
  · exact sum_mul_mem_rangeSpace_top S c F

/-- The Lagrange functions of the finite sets `s j`, taken at points that converge to the points
of the weak limit `Λ`, have a subsequence that converges to Lagrange functions of `Λ`. -/
private theorem IsLocFrame.exists_lagrange_limit {Γ : Set E} {Θ : E → ℝ≥0∞} {F G : Γ → E → ℂ}
    {K : E → E → ℂ} (h : IsLocFrame Γ Θ F G K) {Λ : Set E} [Countable Λ] {s : ℕ → Finset E}
    (hΛ : WeakConv (fun j ↦ (s j : Set E)) Λ) {l : ℕ → E → E → ℂ}
    (hlV : ∀ j, ∀ a ∈ s j, l j a ∈ rangeSpace F ∞) (hlc : ∀ j, ∀ a ∈ s j, Continuous (l j a))
    (hl1 : ∀ j, ∀ a ∈ s j, ∀ x, ‖l j a x‖ ≤ 1)
    (hlδ : open scoped Classical in
      ∀ j, ∀ a ∈ s j, ∀ b ∈ s j, l j a b = if a = b then 1 else 0) :
    ∃ g : Λ → E → ℂ, (∀ a, g a ∈ rangeSpace F ∞) ∧ (∀ a, Continuous (g a)) ∧
      (∀ a x, ‖g a x‖ ≤ 1) ∧
      open scoped Classical in ∀ a b : Λ, g a b = if a = b then 1 else 0 := by
  classical
  have hpts := fun a : Λ ↦ hΛ.exists_tendsto a.prop
  choose y hymem hylim using hpts
  set m : Λ → ℕ → E → ℂ := fun a j ↦ if y a j ∈ s j then l j (y a j) else 0 with hm
  have hmV : ∀ a j, m a j ∈ rangeSpace F ∞ := by
    intro a j
    simp only [hm]
    split_ifs with hy
    · exact hlV _ _ hy
    · exact ⟨0, by simp [lpNorm], fun x ↦ by simp⟩
  have hmc : ∀ a j, Continuous (m a j) := by
    intro a j
    simp only [hm]
    split_ifs with hy
    · exact hlc _ _ hy
    · exact continuous_zero
  have hm1 : ∀ a j x, ‖m a j x‖ ≤ 1 := by
    intro a j x
    simp only [hm]
    split_ifs with hy
    · exact hl1 _ _ hy x
    · simp
  obtain ⟨φ, g, hφ, hg, hgc, hg1, hglim⟩ := h.exists_subseq_tendstoLocallyUniformly_family
    hmV hmc hm1
  have hgδ : ∀ a b : Λ, g a b = if a = b then 1 else 0 := by
    intro a b
    have hlim : Tendsto (fun j ↦ m a (φ j) (y b (φ j))) atTop (𝓝 (g a b)) :=
      tendsto_comp_of_locally_uniform_limit (hgc a).continuousAt
        ((hylim b).comp hφ.tendsto_atTop) (fun u hu ↦ hglim a u hu b)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    have key : ∀ᶠ j in atTop, m a j (y b j) = if a = b then 1 else 0 := by
      have hne : ∀ᶠ j in atTop, a ≠ b → y a j ≠ y b j := by
        by_cases hab : a = b
        · exact Eventually.of_forall fun _ h ↦ absurd hab h
        have hab' : (a : E) ≠ b := fun h ↦ hab (Subtype.ext h)
        filter_upwards [((hylim a).dist (hylim b)).eventually_const_lt (dist_pos.2 hab')]
          with j hj _ heq
        rw [heq, dist_self] at hj
        exact lt_irrefl _ hj
      filter_upwards [hymem a, hymem b, hne] with j ha hb hne
      rw [Finset.mem_coe] at ha hb
      simp only [hm, ite_eq_left ha]
      rw [hlδ _ _ ha _ hb]
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab, ite_eq_right (hne hab)]
    filter_upwards [hφ.tendsto_atTop.eventually key] with j hj using hj.symm
  exact ⟨g, hg, hgc, hg1, hgδ⟩

/-- A function which is interpolated by Lagrange functions bounded by `1` is bounded by the sum of
its moduli at the nodes. -/
private theorem enorm_le_sum_of_lagrange {X : Type*} {s : Finset X} {l : X → X → ℂ}
    (hl : ∀ a ∈ s, ∀ x, ‖l a x‖ ≤ 1) {f : X → ℂ} (hf : ∀ x, f x = ∑ a ∈ s, f a * l a x)
    (x : X) : ‖f x‖ₑ ≤ ∑ a ∈ s, ‖f a‖ₑ := by
  rw [hf x]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
  rw [eNorm_mul]
  refine mul_le_of_le_one_right' ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (hl b hb x)

/-- **Theorem 7.6.** -/
theorem IsLocFrame.exists_fekete_set {Γ : Set E} {Θ : E → ℝ≥0∞} {F G : Γ → E → ℂ}
    {K : E → E → ℂ} (h : IsLocFrame Γ Θ F G K) (hu : IsUniformlyLocalized F) :
    ∃ (Λ : Set E) (l : Λ → E → ℂ), IsSeparated Λ ∧ (∀ a, l a ∈ rangeSpace F ∞) ∧
      (∀ a, eLpNorm (l a) ∞ volume = 1) ∧
      (open scoped Classical in ∀ a b : Λ, l a b = if a = b then 1 else 0) ∧
      ∀ f ∈ rangeSpace F 1, eLpNorm f ∞ volume ≤ ∑' a : Λ, ‖f a‖ₑ := by
  classical
  have := FiniteDimensional.proper_real E
  have hΘ := h.amalgamNorm_lt_top
  obtain ⟨NΓ, hNΓ⟩ := isRelativelySeparated_iff.1 h.relativelySeparated
  have : Countable Γ := hNΓ.countable
  -- the exhaustion of the nodes and the finite-dimensional spaces
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Γ
  set S : ℕ → Finset Γ := fun n ↦ (Finset.range n).preimage e he.injOn with hSdef
  have hSmono : Monotone S := fun n m hnm γ hγ ↦ by
    simp only [hSdef, Finset.mem_preimage, Finset.mem_range] at hγ ⊢
    exact hγ.trans_le hnm
  have hSlim : Tendsto S atTop atTop := tendsto_atTop_finset_of_monotone hSmono fun γ ↦
    ⟨e γ + 1, by simp [hSdef]⟩
  set P : ℕ → Submodule ℂ (E → ℂ) :=
    fun n ↦ Submodule.span ℂ (F '' (S n : Set Γ))
  have hPfin : ∀ n, FiniteDimensional ℂ (P n) := fun n ↦
    FiniteDimensional.span_of_finite ℂ ((S n).finite_toSet.image F)
  have hPmono : Monotone P := fun n m hnm ↦
    Submodule.span_mono (image_mono (Finset.coe_subset.2 (hSmono hnm)))
  have hP := fun n ↦ h.span_properties (S n)
  have hPrepr : ∀ n, ∀ f ∈ P n, ∃ c : Γ → ℂ, ∀ x, f x = ∑ γ ∈ S n, c γ * F γ x :=
    fun n f hf ↦ (hP n f hf).1
  have hPcont : ∀ n, ∀ f ∈ P n, Continuous f := fun n f hf ↦ (hP n f hf).2.1
  have hP0 : ∀ n, ∀ f ∈ P n, Tendsto f (cocompact E) (𝓝 0) := fun n f hf ↦ (hP n f hf).2.2.1
  have hPrange : ∀ n, ∀ f ∈ P n, f ∈ rangeSpace F ∞ := fun n f hf ↦ (hP n f hf).2.2.2
  -- Fekete points and their separation
  have hfek := fun n ↦
    have := hPfin n
    exists_fekete (P := P n) (hPcont n) (hP0 n)
  choose s l hlP hl1 hlδ hlrepr using hfek
  obtain ⟨δ, hδ, hloc⟩ := hu (1 / 2) (by norm_num)
  have hsep : ∀ n, ∀ a ∈ (s n : Set E), ∀ b ∈ (s n : Set E), a ≠ b → δ ≤ dist a b := by
    intro n a ha b hb hab
    by_contra! hlt
    have hnorm : eLpNorm (l n a) ∞ volume ≤ 1 := by
      rw [eLpNorm_exponent_top (hPcont n _ (hlP n a ha)).aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := 1) (Eventually.of_forall (hl1 n a ha))).trans ?_
      simp
    have := hloc _ (hPrange n _ (hlP n a ha)) hnorm a b hlt.le
    rw [hlδ n a ha a ha, hlδ n a ha b hb, ite_eq_left rfl, ite_eq_right hab] at this
    norm_num at this
  obtain ⟨N0, hN0⟩ := exists_encard_le_of_le_dist (E := E) hδ
  have hrel : ∀ n, IsRelSep N0 ((↑) : ↥(s n : Set E) → E) := by
    intro n z
    rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
    exact hN0 _ (hsep n) z
  -- the weak limit
  obtain ⟨k, Λ, hk, -, hΛ⟩ := exists_subseq_weakConv (fun n ↦ (s n : Set E))
  have hΛsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b := hΛ.le_dist fun j ↦ hsep (k j)
  have hΛsep' : IsSeparated Λ := ⟨δ, hδ, hΛsep⟩
  have hΛN : ∀ x, (Λ ∩ ball x 1).encard ≤ N0 := hN0 Λ hΛsep
  have hΛrel : IsRelSep N0 ((↑) : Λ → E) := by
    intro z
    rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
    exact hΛN z
  have : Countable Λ := hΛrel.countable
  obtain ⟨g, hg, hgc, hg1, hgδ⟩ := h.exists_lagrange_limit (s := fun j ↦ s (k j)) hΛ
    (l := fun j ↦ l (k j)) (fun j a ha ↦ hPrange _ _ (hlP _ a ha))
    (fun j a ha ↦ hPcont _ _ (hlP _ a ha)) (fun j ↦ hl1 (k j)) (fun j ↦ hlδ (k j))
  refine ⟨Λ, g, hΛsep', hg, fun a ↦ ?_, hgδ, fun f hf ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [eLpNorm_exponent_top (hgc a).aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := 1) (Eventually.of_forall (hg1 a))).trans ?_
      simp
    · have := enorm_le_eLpNorm_top (hgc a) a
      rwa [hgδ a a, ite_eq_left rfl, eNorm_one] at this
  -- the inequality for the finite-dimensional spaces
  have hfinite : ∀ n, ∀ f ∈ P n, ∀ x, ‖f x‖ₑ ≤ ∑' a : Λ, ‖f a‖ₑ := by
    intro n f hf x
    obtain ⟨c, hc⟩ := hPrepr n f hf
    have hle : ∀ b, ‖f b‖ₑ ≤ ∑ γ ∈ S n, ‖c γ‖ₑ * Θ (b - (γ : E)) := by
      intro b
      rw [hc]
      refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
      rw [eNorm_mul]
      exact mul_le_mul_right (h.norm_left_le γ b) _
    refine le_tsum_enorm_of_weakConv (hPcont n f hf) (s := fun j ↦ s (k j)) hδ
      (fun j ↦ hsep (k j)) hΛ (fun ε hε ↦ ?_) ?_
    · obtain ⟨R, hR0, hR⟩ := exists_tail_le hΘ (S n) c (fun γ ↦ (γ : E)) N0 hle hε
      exact ⟨R, hR0, fun j ↦ hR _ (hrel _)⟩
    · filter_upwards [hk.tendsto_atTop.eventually_ge_atTop n] with j hjn
      exact enorm_le_sum_of_lagrange (hl1 (k j)) (hlrepr (k j) f (hPmono hjn hf)) x
  -- density of the finite-dimensional spaces
  refine eLpNorm_top_le_of_partialSums h hΛrel hSlim (fun c n x ↦ ?_) hf
  refine hfinite n (fun x ↦ ∑ γ ∈ S n, c γ * F γ x) ?_ x
  have : (fun x ↦ ∑ γ ∈ S n, c γ * F γ x) = ∑ γ ∈ S n, c γ • F γ := by
    funext x
    simp
  rw [this]
  exact sum_mem fun γ hγ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem F hγ))

end SD
