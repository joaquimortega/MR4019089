/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Sjostrand

/-!
# Localized dual systems

The pseudo-inverse of the Gram matrix of a localized frame is localized, and so is the inverse of
the Gram matrix of a localized Riesz sequence.

## Implementation notes

* `ℓ²(J)` is `lp (fun _ : J ↦ ℂ) 2`. Every bounded operator acts on it by its matrix, so the
  localized matrices are only ever handled through their operators; the Gram operator is `T T†` for
  the analysis operator `T`. Boundedness of `T` uses `2 |c_i| |c_j| ≤ |c_i|² + |c_j|²` instead of
  Schur's test.
* The only inverse-closedness input is `exists_envelope_of_boundedBelow` with `p = 2`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

universe u v

section Operators

/-- The unit vectors of `ℓ²(J)`. -/
private abbrev unitVec {J : Type u} [DecidableEq J] (j : J) :
    lp (fun _ : J ↦ ℂ) 2 := lp.single 2 j 1

private theorem norm_unitVec {J : Type u} [DecidableEq J] (j : J) : ‖unitVec j‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

private theorem inner_unitVec {J : Type u} [DecidableEq J] (i : J)
    (c : lp (fun _ : J ↦ ℂ) 2) : inner ℂ (unitVec i) c = c i := by
  rw [lp.inner_single_left]
  simp

private theorem hasSum_smul_unitVec {J : Type u} [DecidableEq J] (c : lp (fun _ : J ↦ ℂ) 2) :
    HasSum (fun j ↦ c j • unitVec j) c := by
  have h : (fun j ↦ c j • unitVec j) = fun j ↦ lp.single 2 j (c j) := by
    funext j
    rw [← lp.single_smul]
    simp
  rw [h]
  exact lp.hasSum_single (by norm_num) c

/-- A bounded operator of `ℓ²(J)` acts by its matrix. -/
private theorem apply_eq_tsum_matrix {J : Type u} [DecidableEq J]
    (L : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2)
    (c : lp (fun _ : J ↦ ℂ) 2) (i : J) : L c i = ∑' j, L (unitVec j) i * c j := by
  have h := ((hasSum_smul_unitVec c).mapL L).mapL (innerSL ℂ (unitVec i))
  simp only [map_smul, innerSL_apply_apply, inner_unitVec, smul_eq_mul] at h
  rw [← h.tsum_eq]
  exact tsum_congr fun j ↦ mul_comm _ _

/-- The matrix of a selfadjoint operator is hermitian. -/
private theorem matrix_conj_of_isSelfAdjoint {J : Type u} [DecidableEq J]
    {L : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2} (hL : IsSelfAdjoint L) (i j : J) :
    L (unitVec i) j = conj (L (unitVec j) i) := by
  rw [← inner_unitVec j, ← inner_unitVec i (L (unitVec j)), inner_conj_symm]
  exact (hL.isSymmetric _ _).symm

private theorem tsum_enorm_sq {J : Type u} (c : lp (fun _ : J ↦ ℂ) 2) :
    ∑' j, ‖c j‖ₑ ^ 2 = ‖c‖ₑ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
  have hs := (lp.memℓp c).summable (p := 2) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h hs
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs]

private theorem lpNorm_two_coe {J : Type u} (c : lp (fun _ : J ↦ ℂ) 2) :
    lpNorm 2 (c : J → ℂ) = ‖c‖ₑ := by
  rw [lpNorm, ite_eq_right (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [tsum_enorm_sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- An operator which is bounded below, as is its adjoint, is invertible. -/
private theorem isUnit_of_boundedBelow {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (L : X →L[ℂ] X) (K : ℝ≥0) (h : ∀ c, ‖c‖ ≤ K * ‖L c‖)
    (h' : ∀ c, ‖c‖ ≤ K * ‖L.adjoint c‖) : IsUnit L := by
  have hanti : AntilipschitzWith K L := L.antilipschitz_of_bound h
  have hclosed : IsClosed (L.range : Set X) := by
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range L.uniformContinuous
  have : CompleteSpace L.range := hclosed.completeSpace_coe
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨hanti.injective, ?_⟩
  have htop : L.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, ContinuousLinearMap.orthogonal_range,
      Submodule.eq_bot_iff]
    intro c hc
    have h0 : L.adjoint c = 0 := hc
    have := h' c
    rw [h0, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  exact fun c ↦ (LinearMap.range_eq_top.1 htop) c

end Operators

/-- The pointwise estimate of `exists_envelope_of_boundedBelow` for the inverse of an operator of
`ℓ²(J)` with a localized matrix. -/
private theorem exists_envelope_of_inverse {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ)
    (K : ℝ≥0) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {J : Type u} [DecidableEq J] (y : J → E), IsRelSep N y →
      ∀ L : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2,
      (∀ i j, ‖L (unitVec j) i‖ₑ ≤ Θ (y i - y j)) → (∀ c, ‖c‖ ≤ K * ‖L c‖) →
      ∀ c m, L c = unitVec m → ∀ j, ‖c j‖ₑ ≤ W (y m - y j) := by
  obtain ⟨W, hW, hest⟩ := exists_envelope_of_boundedBelow.{u, u} hΘ N K
  refine ⟨W, hW, fun {J} _ y hy L hL hlow c m hc j ↦ ?_⟩
  have h := hest y y hy hy (fun i j ↦ L (unitVec j) i) hL 2 one_le_two (fun d hd ↦ ?_) c ?_ j
  · simp only [← apply_eq_tsum_matrix, hc] at h
    rw [tsum_eq_single m fun i hi ↦ by simp [hi]] at h
    simpa using h
  · have hd2 : Memℓp d 2 := by
      refine memℓp_gen (summable_of_ne_finset_zero (s := hd.toFinset) fun i hi ↦ ?_)
      have : d i = 0 := by simpa using hi
      simp [this]
    let d' : lp (fun _ : J ↦ ℂ) 2 := ⟨d, hd2⟩
    have h1 : (fun i ↦ ∑' j, L (unitVec j) i * d j) = (L d' : J → ℂ) := by
      funext i
      exact (apply_eq_tsum_matrix L d' i).symm
    have h2 : lpNorm 2 d = ‖d'‖ₑ := lpNorm_two_coe d'
    rw [h1, h2, lpNorm_two_coe, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hlow d')
  · rw [lpNorm, ite_eq_left rfl]
    refine (iSup_le fun i ↦ ?_).trans_lt (eNorm_lt_top (x := c))
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm (by norm_num) c i)

/-- Row and column sums of a localized matrix. -/
private theorem exists_schur_bound {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {J : Type u} (y : J → E), IsRelSep N y →
      (∀ i, ∑' j, Θ (y i - y j) ≤ C) ∧ (∀ j, ∑' i, Θ (y i - y j) ≤ C) := by
  obtain ⟨C, hC⟩ := exists_tsum_le.{u} E
  have htop : (C : ℝ≥0∞) * N * amalgamNorm Θ ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top N))
      hΘ).ne
  refine ⟨(C * N * amalgamNorm Θ).toNNReal, fun {J} y hy ↦ ?_⟩
  rw [ENNReal.coe_toNNReal htop]
  refine ⟨fun i ↦ ?_, fun j ↦ hC Θ N y hy (y j)⟩
  have h := hC (fun x ↦ Θ (-x)) N y hy (y i)
  simp only [neg_sub] at h
  rwa [amalgamNorm_comp_neg] at h

/-- The analysis operator `f ↦ (⟪k_j, f⟫)_j` of a family with a localized Gram matrix is
bounded. -/
private theorem exists_analysis {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ)
    {J : Type u} (y : J → E) (hy : IsRelSep N y) {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (k : J → H) (hk : ∀ i j, ‖inner ℂ (k i) (k j)‖ₑ ≤ Θ (y i - y j)) :
    ∃ T : H →L[ℂ] lp (fun _ : J ↦ ℂ) 2, ∀ f j, T f j = inner ℂ (k j) f := by
  obtain ⟨C, hC⟩ := exists_schur_bound.{u} hΘ N
  obtain ⟨hrow, -⟩ := hC y hy
  have hrowR : ∀ (i : J) (s : Finset J), ∑ j ∈ s, ‖inner ℂ (k i) (k j)‖ ≤ C := fun i s ↦ by
    have h : ∑ j ∈ s, ‖inner ℂ (k i) (k j)‖ₑ ≤ C :=
      ((Finset.sum_le_sum fun j _ ↦ hk i j).trans (sum_le_tsum s)).trans (hrow i)
    simp only [← ofReal_norm] at h
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff C.coe_nonneg] at h
    exact h
  have hsynth : ∀ (s : Finset J) (c : J → ℂ),
      ‖∑ j ∈ s, c j • k j‖ ^ 2 ≤ C * ∑ j ∈ s, ‖c j‖ ^ 2 := by
    intro s c
    have h1 : ‖∑ j ∈ s, c j • k j‖ ^ 2 ≤
        ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * ‖inner ℂ (k i) (k j)‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      refine (RCLike.re_le_norm _).trans ?_
      rw [sum_inner]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [inner_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_)
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
    have h2 : ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ ^ 2 * ‖inner ℂ (k i) (k j)‖ ≤ C * ∑ j ∈ s, ‖c j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.mul_sum, mul_comm (C : ℝ)]
      exact mul_le_mul_of_nonneg_left (hrowR i s) (sq_nonneg _)
    have h3 : ∑ i ∈ s, ∑ j ∈ s, ‖c j‖ ^ 2 * ‖inner ℂ (k i) (k j)‖ =
        ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ ^ 2 * ‖inner ℂ (k i) (k j)‖ := by
      rw [Finset.sum_comm]
      simp only [norm_inner_symm]
    have h4 : ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * ‖inner ℂ (k i) (k j)‖ ≤
        ∑ i ∈ s, ∑ j ∈ s, (‖c i‖ ^ 2 * ‖inner ℂ (k i) (k j)‖ / 2 +
          ‖c j‖ ^ 2 * ‖inner ℂ (k i) (k j)‖ / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have := mul_le_mul_of_nonneg_right (two_mul_le_add_sq ‖c i‖ ‖c j‖)
        (norm_nonneg (inner ℂ (k i) (k j)))
      linarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_div] at h4
    rw [h3] at h4
    linarith
  have hbessel : ∀ (f : H) (s : Finset J), ∑ j ∈ s, ‖inner ℂ (k j) f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
    intro f s
    set A := ∑ j ∈ s, ‖inner ℂ (k j) f‖ ^ 2 with hA
    have h0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    set g := ∑ j ∈ s, inner ℂ (k j) f • k j with hg
    have h1 : inner ℂ g f = (A : ℂ) := by
      rw [hg, sum_inner, hA, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_mul]
      simp
    have h2 : A ≤ ‖g‖ * ‖f‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) g f
      rwa [h1, Complex.norm_real, Real.norm_of_nonneg h0] at this
    have h3 : ‖g‖ ^ 2 ≤ C * A := hsynth s _
    have h4 : A * A ≤ (C * ‖f‖ ^ 2) * A := by
      calc A * A ≤ (‖g‖ * ‖f‖) * (‖g‖ * ‖f‖) := mul_self_le_mul_self h0 h2
        _ = ‖g‖ ^ 2 * ‖f‖ ^ 2 := by ring
        _ ≤ (C * A) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = (C * ‖f‖ ^ 2) * A := by ring
    rcases h0.eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right h4 h
  have hmem : ∀ f : H, Memℓp (fun j ↦ inner ℂ (k j) f) 2 := fun f ↦ by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_sum_le (fun _ ↦ sq_nonneg _) (hbessel f)
  let T : H →ₗ[ℂ] lp (fun _ : J ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨_, hmem f⟩
      map_add' := fun f g ↦ by
        refine lp.ext (funext fun j ↦ ?_)
        exact inner_add_right _ _ _
      map_smul' := fun z f ↦ by
        refine lp.ext (funext fun j ↦ ?_)
        exact inner_smul_right _ _ _ }
  refine ⟨T.mkContinuous (Real.sqrt C) fun f ↦ ?_, fun f j ↦ rfl⟩
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [mul_pow, Real.sq_sqrt C.coe_nonneg]
  exact hbessel f s

/-- The adjoint of the analysis operator sends the unit vectors to the vectors of the family. -/
private theorem adjoint_analysis_unitVec {J : Type u} [DecidableEq J] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {k : J → H}
    {T : H →L[ℂ] lp (fun _ : J ↦ ℂ) 2} (hT : ∀ f j, T f j = inner ℂ (k j) f) (j : J) :
    T.adjoint (unitVec j) = k j := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_unitVec, hT]

/-- The average of the resolvents `(1 - ζ^k X)⁻¹` over the `n`-th roots of unity is the inverse of
`1 - X ^ n`. -/
private theorem average_roots_mul {A : Type*} [Ring A] [Algebra ℂ A] (X : A) {n : ℕ} (hn : n ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hu : ∀ k, IsUnit (1 - ζ ^ k • X)) :
    ((n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, Ring.inverse (1 - ζ ^ k • X)) * (1 - X ^ n) = 1 ∧
      (1 - X ^ n) * ((n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, Ring.inverse (1 - ζ ^ k • X)) = 1 := by
  have hpow : ∀ k, (ζ ^ k • X) ^ n = X ^ n := fun k ↦ by
    rw [smul_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, one_smul]
  have hroots : ∀ m ∈ Finset.range n, ∑ k ∈ Finset.range n, (ζ ^ k) ^ m =
      if m = 0 then (n : ℂ) else 0 := by
    intro m hm
    split_ifs with h
    · simp [h]
    have h1 : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h (Finset.mem_range.1 hm)
    have h2 := geom_sum_mul (ζ ^ m) n
    rw [← pow_mul, mul_comm m, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 h1)
    rw [← h3]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
  have hsum : ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range n, (ζ ^ k • X) ^ m = (n : ℂ) • (1 : A) := by
    rw [Finset.sum_comm]
    simp only [smul_pow, ← Finset.sum_smul]
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hroots m hm]]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' (Finset.range n) 0,
      ite_eq_left (Finset.mem_range.2 (Nat.pos_of_ne_zero hn)), pow_zero]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  constructor
  · rw [smul_mul_assoc, Finset.sum_mul]
    have h : ∀ k, Ring.inverse (1 - ζ ^ k • X) * (1 - X ^ n) =
        ∑ m ∈ Finset.range n, (ζ ^ k • X) ^ m := fun k ↦ by
      rw [← hpow k, ← mul_neg_geom_sum, Ring.inverse_mul_cancel_left _ _ (hu k)]
    simp only [h]
    rw [hsum, inv_smul_smul₀ hn']
  · rw [mul_smul_comm, Finset.mul_sum]
    have h : ∀ k, (1 - X ^ n) * Ring.inverse (1 - ζ ^ k • X) =
        ∑ m ∈ Finset.range n, (ζ ^ k • X) ^ m := fun k ↦ by
      rw [← hpow k, ← geom_sum_mul_neg, Ring.mul_inverse_cancel_right _ _ (hu k)]
    simp only [h]
    rw [hsum, inv_smul_smul₀ hn']

/-- If `A` maps into the subspace `U`, vanishes on `Uᗮ` and at least doubles the norms on `U`,
then `1 - ω A` does not decrease norms for `‖ω‖ = 1`. -/
private theorem norm_le_norm_one_sub_smul_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (U : Submodule ℂ X) [U.HasOrthogonalProjection] (A : X →L[ℂ] X)
    (hAU : ∀ c, A c ∈ U) (hA0 : ∀ v ∈ Uᗮ, A v = 0) (hAlow : ∀ u ∈ U, 2 * ‖u‖ ≤ ‖A u‖)
    {ω : ℂ} (hω : ‖ω‖ = 1) (c : X) : ‖c‖ ≤ ‖(1 - ω • A) c‖ := by
  set u := U.starProjection c
  set w := c - u with hw
  have huU : u ∈ U := U.starProjection_apply_mem c
  have hwU : w ∈ Uᗮ := U.sub_starProjection_mem_orthogonal c
  have hc : c = u + w := by rw [hw]; abel
  have h1 : (1 - ω • A) c = (u - ω • A u) + w := by
    rw [hc]
    change (u + w) - ω • A (u + w) = _
    rw [map_add, hA0 w hwU, add_zero]
    abel
  have h2 : u - ω • A u ∈ U := U.sub_mem huU (U.smul_mem _ (hAU u))
  have h3 : ‖u‖ ≤ ‖u - ω • A u‖ := by
    have h4 := norm_sub_norm_le (ω • A u) u
    rw [norm_smul, hω, one_mul, norm_sub_rev] at h4
    linarith [hAlow u huU]
  have h5 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (hwU u huU)
  have h6 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (hwU _ h2)
  rw [← h1] at h6
  rw [← hc] at h5
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [norm_nonneg u]

/-- Under the hypotheses of `norm_le_norm_one_sub_smul_apply`, the averages of the resolvents over
the roots of unity converge strongly to `1` minus the orthogonal projection onto `U`. -/
private theorem tendsto_average_resolvent {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (U : Submodule ℂ X) [U.HasOrthogonalProjection] (A : X →L[ℂ] X)
    (hAU : ∀ c, A c ∈ U) (hA0 : ∀ v ∈ Uᗮ, A v = 0) (hAlow : ∀ u ∈ U, 2 * ‖u‖ ≤ ‖A u‖)
    (hunit : ∀ ω : ℂ, ‖ω‖ = 1 → IsUnit (1 - ω • A)) (e : X) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹ • ∑ k ∈ Finset.range n,
      Ring.inverse (1 - Complex.exp (2 * Real.pi * Complex.I / n) ^ k • A)) e)
      atTop (𝓝 (e - U.starProjection e)) := by
  set v := e - U.starProjection e with hv
  set u := U.starProjection e
  have huU : u ∈ U := U.starProjection_apply_mem e
  have hvU : v ∈ Uᗮ := U.sub_starProjection_mem_orthogonal e
  set ζ : ℕ → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I / n)
  set Q : ℕ → X →L[ℂ] X := fun n ↦
    (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, Ring.inverse (1 - ζ n ^ k • A)
  have hQn : ∀ n ≠ 0, ‖Q n e - v‖ ≤ ‖u‖ / (2 ^ n - 1) := by
    intro n hn
    have hζ : IsPrimitiveRoot (ζ n) n := Complex.isPrimitiveRoot_exp n hn
    have hζk : ∀ k, ‖ζ n ^ k‖ = 1 := fun k ↦ by rw [norm_pow, hζ.norm'_eq_one hn, one_pow]
    have havg := average_roots_mul A hn hζ fun k ↦ hunit _ (hζk k)
    have hXv : (A ^ n) v = 0 := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ]
      change (A ^ n') (A v) = 0
      rw [hA0 v hvU, map_zero]
    have hQv : Q n v = v := by
      have h := DFunLike.congr_fun havg.1 v
      change Q n (v - (A ^ n) v) = v at h
      rwa [hXv, sub_zero] at h
    set w := Q n u
    have h1 : w - (A ^ n) w = u := DFunLike.congr_fun havg.2 u
    have hXnU : ∀ c, (A ^ n) c ∈ U := fun c ↦ by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ']
      exact hAU _
    have hwU : w ∈ U := by
      have : w = u + (A ^ n) w := by rw [← h1]; abel
      rw [this]
      exact U.add_mem huU (hXnU w)
    have hgrow : ∀ (l : ℕ), ∀ c ∈ U, 2 ^ l * ‖c‖ ≤ ‖(A ^ l) c‖ := by
      intro l
      induction l with
      | zero => intro c _; simp
      | succ l ih =>
        intro c hc
        rw [pow_succ A]
        change _ ≤ ‖(A ^ l) (A c)‖
        refine le_trans ?_ (ih _ (hAU c))
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hAlow c hc) (by positivity)
    have h2 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn
    have h3 : (2 ^ n - 1) * ‖w‖ ≤ ‖u‖ := by
      have h4 := norm_sub_norm_le ((A ^ n) w) w
      rw [norm_sub_rev, h1] at h4
      linarith [hgrow n w hwU]
    have h5 : Q n e - v = w := by
      have : e = u + v := by rw [hv]; abel
      rw [this, map_add, hQv, add_sub_cancel_right]
    rw [h5, le_div_iff₀ (sub_pos.2 h2), mul_comm]
    exact h3
  change Tendsto (fun n ↦ Q n e) atTop (𝓝 v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ ↦ ‖u‖ / (2 ^ n - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n + (-1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simp only [← sub_eq_add_neg] at h1
    exact tendsto_const_nhds.div_atTop h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
  filter_upwards [eventually_ne_atTop 0] with n hn using hQn n hn

/-- For `T` bounded below, `T T†` maps into the range of `T`, vanishes on its orthogonal
complement and is bounded below on it. -/
private theorem analysis_range_properties {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (T : H →L[ℂ] X) {a : ℝ} (ha : 0 < a)
    (hTlow : ∀ f : H, a * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2) :
    IsClosed (T.range : Set X) ∧ Function.Injective T ∧
      (∀ w ∈ T.rangeᗮ, (T ∘L T.adjoint) w = 0) ∧
      ∀ u ∈ T.range, a * ‖u‖ ≤ ‖(T ∘L T.adjoint) u‖ := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hTlow' : ∀ f : H, √a * ‖f‖ ≤ ‖T f‖ := by
    intro f
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt ha.le]
    exact hTlow f
  have hanti : AntilipschitzWith (√a).toNNReal⁻¹ T := by
    refine T.antilipschitz_of_bound fun f ↦ ?_
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hsa.le, inv_mul_eq_div, le_div_iff₀ hsa, mul_comm]
    exact hTlow' f
  refine ⟨?_, hanti.injective, fun w hw ↦ ?_, ?_⟩
  · rw [LinearMap.coe_range]
    exact hanti.isClosed_range T.uniformContinuous
  · rw [ContinuousLinearMap.orthogonal_range] at hw
    have h0 : T.adjoint w = 0 := hw
    change T (T.adjoint w) = 0
    rw [h0, map_zero]
  rintro _ ⟨f, rfl⟩
  change a * ‖T f‖ ≤ ‖T (T.adjoint (T f))‖
  set x := T f with hx
  have h1 : ‖x‖ ^ 2 ≤ ‖T.adjoint x‖ * ‖f‖ := by
    have h : inner ℂ (T.adjoint x) f = inner ℂ x x := by
      rw [ContinuousLinearMap.adjoint_inner_left, ← hx]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← h]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : √a * ‖x‖ ≤ ‖T.adjoint x‖ := by
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    refine le_of_mul_le_mul_right ?_ h0
    calc √a * ‖x‖ * ‖x‖ = √a * ‖x‖ ^ 2 := by ring
      _ ≤ √a * (‖T.adjoint x‖ * ‖f‖) := mul_le_mul_of_nonneg_left h1 hsa.le
      _ = ‖T.adjoint x‖ * (√a * ‖f‖) := by ring
      _ ≤ ‖T.adjoint x‖ * ‖x‖ := mul_le_mul_of_nonneg_left (hTlow' f) (norm_nonneg _)
  calc a * ‖x‖ = √a * (√a * ‖x‖) := by rw [← mul_assoc, Real.mul_self_sqrt ha.le]
    _ ≤ √a * ‖T.adjoint x‖ := mul_le_mul_of_nonneg_left h2 hsa.le
    _ ≤ ‖T (T.adjoint x)‖ := hTlow' _

/-- If `S` maps into `U`, vanishes on `Uᗮ` and is bounded below by `a` on `U`, then `S + (1 - P)`,
with `P` the orthogonal projection onto `U`, is bounded below by `min a 1`. -/
private theorem min_mul_norm_le_add_one_sub_starProjection {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (U : Submodule ℂ X) [U.HasOrthogonalProjection] (S : X →L[ℂ] X)
    {a : ℝ} (ha : 0 < a) (hSU : ∀ c, S c ∈ U) (hS0 : ∀ v ∈ Uᗮ, S v = 0)
    (hSlow : ∀ u ∈ U, a * ‖u‖ ≤ ‖S u‖) (c : X) :
    min a 1 * ‖c‖ ≤ ‖(S + (1 - U.starProjection)) c‖ := by
  set P := U.starProjection
  set m : ℝ := min a 1
  have hm0 : 0 < m := lt_min ha one_pos
  have hPmem : ∀ c, P c ∈ U := U.starProjection_apply_mem
  have hPorth : ∀ c, c - P c ∈ Uᗮ := U.sub_starProjection_mem_orthogonal
  have hSP : S (P c) = S c := by
    have h := hS0 _ (hPorth c)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
    (hPorth c _ (hSU c))
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
    (hPorth c _ (hPmem c))
  rw [add_sub_cancel] at h2
  change _ ≤ ‖S c + (c - P c)‖
  have h3 : m * ‖P c‖ ≤ ‖S c‖ := by
    rw [← hSP]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (hSlow _ (hPmem c))
  have h4 : m * ‖c - P c‖ ≤ ‖c - P c‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h5 := pow_le_pow_left₀ (mul_nonneg hm0.le (norm_nonneg _)) h3 2
  have h6 := pow_le_pow_left₀ (mul_nonneg hm0.le (norm_nonneg _)) h4 2
  have h7 : (m * ‖c‖) ^ 2 = (m * ‖P c‖) ^ 2 + (m * ‖c - P c‖) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, ← mul_add, sq ‖c‖, h2]
    ring
  rw [h7, sq ‖S c + (c - P c)‖, h1, ← sq, ← sq]
  exact add_le_add h5 h6

/-- The pseudo-inverse `(S + (1 - P))⁻¹ - (1 - P)` of a selfadjoint `S` that maps into `U` and
vanishes on `Uᗮ`: it is selfadjoint and its products with `S` are the projection `P` onto `U`. -/
private theorem pseudoInverse_properties {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (U : Submodule ℂ X) [U.HasOrthogonalProjection]
    {S : X →L[ℂ] X} (hS : IsSelfAdjoint S) (hSU : ∀ c, S c ∈ U) (hS0 : ∀ v ∈ Uᗮ, S v = 0)
    (hunit : IsUnit (S + (1 - U.starProjection))) :
    IsSelfAdjoint (Ring.inverse (S + (1 - U.starProjection)) - (1 - U.starProjection)) ∧
      (∀ c, (Ring.inverse (S + (1 - U.starProjection)) - (1 - U.starProjection)) (S c) =
        U.starProjection c) ∧
      ∀ c, S ((Ring.inverse (S + (1 - U.starProjection)) - (1 - U.starProjection)) c) =
        U.starProjection c := by
  set P := U.starProjection
  set M : X →L[ℂ] X := S + (1 - P)
  set R := Ring.inverse M
  have hPmem : ∀ c, P c ∈ U := U.starProjection_apply_mem
  have hPorth : ∀ c, c - P c ∈ Uᗮ := U.sub_starProjection_mem_orthogonal
  have hPfix : ∀ c ∈ U, P c = c := fun c hc ↦ U.starProjection_eq_self_iff.2 hc
  have hPzero : ∀ c ∈ Uᗮ, P c = 0 := fun c hc ↦ (U.starProjection_apply_eq_zero_iff).2 hc
  have hPsa : IsSelfAdjoint P := isSelfAdjoint_starProjection U
  have hMsa : IsSelfAdjoint M := hS.add ((IsSelfAdjoint.one _).sub hPsa)
  have hMapp : ∀ c, M c = S c + (c - P c) := fun c ↦ rfl
  have hMR : ∀ c, M (R c) = c := fun c ↦
    DFunLike.congr_fun (Ring.mul_inverse_cancel M hunit) c
  have hRM : ∀ c, R (M c) = c := fun c ↦
    DFunLike.congr_fun (Ring.inverse_mul_cancel M hunit) c
  have hSP : ∀ c, S (P c) = S c := fun c ↦ by
    have h := hS0 _ (hPorth c)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hBapp : ∀ c, (R - (1 - P)) c = R c - (c - P c) := fun c ↦ rfl
  refine ⟨hMsa.ringInverse.sub ((IsSelfAdjoint.one _).sub hPsa), fun c ↦ ?_, fun c ↦ ?_⟩
  · have h : M (P c) = S c := by rw [hMapp, hSP, hPfix _ (hPmem c), sub_self, add_zero]
    rw [hBapp, hPfix _ (hSU c), sub_self, sub_zero, ← h, hRM]
  · have h : P c = S (R c) := by
      conv_lhs => rw [← hMR c, hMapp]
      rw [map_add, hPfix _ (hSU _), hPzero _ (hPorth _), add_zero]
    rw [hBapp, map_sub, hS0 _ (hPorth c), sub_zero, h]

/-- If a selfadjoint operator of `ℓ²(J)` with a localized matrix vanishes on the orthogonal
complement of a closed subspace `U`, maps into `U` and is bounded below on `U`, then the matrix of
the orthogonal projection onto `Uᗮ` is localized. -/
private theorem exists_envelope_orthogonal {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {J : Type u} [DecidableEq J] (y : J → E), IsRelSep N y →
      ∀ (S : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2)
        (U : Submodule ℂ (lp (fun _ : J ↦ ℂ) 2)) [U.HasOrthogonalProjection],
      IsSelfAdjoint S → (∀ c, S c ∈ U) → (∀ v ∈ Uᗮ, S v = 0) → (∀ u ∈ U, a * ‖u‖ ≤ ‖S u‖) →
      (∀ i j, ‖S (unitVec j) i‖ₑ ≤ Θ (y i - y j)) →
      ∀ j m, ‖(unitVec m - U.starProjection (unitVec m) : lp (fun _ : J ↦ ℂ) 2) j‖ₑ ≤
        W (y m - y j) := by
  set Θ₁ : E → ℝ≥0∞ := fun x ↦ (ball (0 : E) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
    ENNReal.ofReal (2 / a) * Θ x
  have hΘ₁ : amalgamNorm Θ₁ < ∞ := by
    refine (amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨amalgamNorm_indicator_one_ball_lt_top 1, ?_⟩)
    rw [amalgamNorm_const_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΘ
  obtain ⟨W, hW, hinv⟩ := exists_envelope_of_inverse.{u} hΘ₁ N 1
  refine ⟨W, hW, fun {J} _ y hy S U _ hS hSU hS0 hSlow hSmat j m ↦ ?_⟩
  set X : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 := ((2 / a : ℝ) : ℂ) • S
  have h2a : (0 : ℝ) ≤ 2 / a := by positivity
  have hXapp : ∀ c, X c = ((2 / a : ℝ) : ℂ) • S c := fun c ↦ rfl
  have hXU : ∀ c, X c ∈ U := fun c ↦ U.smul_mem _ (hSU c)
  have hX0 : ∀ v ∈ Uᗮ, X v = 0 := fun v hv ↦ by rw [hXapp, hS0 v hv, smul_zero]
  have hXlow : ∀ u ∈ U, 2 * ‖u‖ ≤ ‖X u‖ := fun u hu ↦ by
    rw [hXapp, norm_smul, Complex.norm_real, Real.norm_of_nonneg h2a]
    calc 2 * ‖u‖ = 2 / a * (a * ‖u‖) := by field_simp
      _ ≤ 2 / a * ‖S u‖ := mul_le_mul_of_nonneg_left (hSlow u hu) h2a
  have hlow : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ c, ‖c‖ ≤ ‖(1 - ω • X) c‖ := fun ω hω c ↦
    norm_le_norm_one_sub_smul_apply U X hXU hX0 hXlow hω c
  have hXsa : IsSelfAdjoint X :=
    IsSelfAdjoint.smul (show conj ((2 / a : ℝ) : ℂ) = ((2 / a : ℝ) : ℂ) from Complex.conj_ofReal _)
      hS
  have hunit : ∀ ω : ℂ, ‖ω‖ = 1 → IsUnit (1 - ω • X) := by
    intro ω hω
    refine isUnit_of_boundedBelow _ 1 (fun c ↦ ?_) (fun c ↦ ?_)
    · simpa using hlow ω hω c
    · have h : (1 - ω • X).adjoint = 1 - conj ω • X := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one, star_smul, hXsa.star_eq]
        rfl
      rw [h]
      simpa using hlow (conj ω) (by rwa [RCLike.norm_conj]) c
  have hmat : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ i j, ‖(1 - ω • X) (unitVec j) i‖ₑ ≤ Θ₁ (y i - y j) := by
    intro ω hω i j
    have h : (1 - ω • X) (unitVec j) i =
        unitVec j i - ω * (((2 / a : ℝ) : ℂ) * S (unitVec j) i) := rfl
    rw [h, sub_eq_add_neg]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    · rw [eNorm_neg, eNorm_mul, eNorm_mul, ← ofReal_norm ω, hω, ENNReal.ofReal_one,
        one_mul, ← ofReal_norm ((2 / a : ℝ) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg h2a]
      exact mul_le_mul_right (hSmat i j) _
  have hres : ∀ ω : ℂ, ‖ω‖ = 1 →
      ‖Ring.inverse (1 - ω • X) (unitVec m) j‖ₑ ≤ W (y m - y j) := by
    intro ω hω
    refine hinv y hy (1 - ω • X) (hmat ω hω) (fun c ↦ by simpa using hlow ω hω c) _ m ?_ j
    have h := Ring.mul_inverse_cancel _ (hunit ω hω)
    exact DFunLike.congr_fun h (unitVec m)
  have hlim := tendsto_average_resolvent U X hXU hX0 hXlow hunit (unitVec m)
  have hlimj := (((innerSL ℂ (unitVec j)).continuous.tendsto _).comp hlim).eNorm
  simp only [Function.comp_def, innerSL_apply_apply, inner_unitVec] at hlimj
  refine le_of_tendsto hlimj ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hζ := Complex.isPrimitiveRoot_exp n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζk : ∀ k, ‖ζ ^ k‖ = 1 := fun k ↦ by rw [norm_pow, hζ.norm'_eq_one hn, one_pow]
  have h : (((n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, Ring.inverse (1 - ζ ^ k • X)) (unitVec m) :
      lp (fun _ : J ↦ ℂ) 2) j =
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, Ring.inverse (1 - ζ ^ k • X) (unitVec m) j := by
    simp only [smul_apply, sum_apply, lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
  rw [h, eNorm_mul, eNorm_inv (Nat.cast_ne_zero.2 hn),
    show ‖(n : ℂ)‖ₑ = n by rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]]
  calc (n : ℝ≥0∞)⁻¹ * ‖∑ k ∈ Finset.range n, Ring.inverse (1 - ζ ^ k • X) (unitVec m) j‖ₑ
      ≤ (n : ℝ≥0∞)⁻¹ * (n * W (y m - y j)) := by
        refine mul_le_mul_right ((eNorm_sum_le _ _).trans ?_) _
        refine (Finset.sum_le_sum fun k _ ↦ hres _ (hζk k)).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = W (y m - y j) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]

/-- A bilinear series with a localized matrix converges absolutely on `ℓ²(J) × ℓ²(J)`. -/
private theorem summable_bilinear {W : E → ℝ≥0∞} (hW : amalgamNorm W < ∞) (N : ℕ) {J : Type u}
    (y : J → E) (hy : IsRelSep N y) (B : J → J → ℂ) (hB : ∀ i j, ‖B i j‖ₑ ≤ W (y i - y j))
    (c d : lp (fun _ : J ↦ ℂ) 2) :
    Summable fun q : J × J ↦ conj (c q.1) * B q.1 q.2 * d q.2 := by
  obtain ⟨C, hC⟩ := exists_schur_bound.{u} hW N
  obtain ⟨hrow, hcol⟩ := hC y hy
  refine Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 (ne_top_of_le_ne_top
    (b := C * ‖c‖ₑ ^ 2 + C * ‖d‖ₑ ^ 2) ?_ ?_))
  · exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top eNorm_ne_top),
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top eNorm_ne_top)⟩
  have hle : ∀ q : J × J, ‖conj (c q.1) * B q.1 q.2 * d q.2‖ₑ ≤
      W (y q.1 - y q.2) * ‖c q.1‖ₑ ^ 2 + W (y q.1 - y q.2) * ‖d q.2‖ₑ ^ 2 := by
    intro q
    have h1 : ‖conj (c q.1)‖ₑ = ‖c q.1‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
    rw [eNorm_mul, eNorm_mul, h1, ← mul_add, mul_comm ‖c q.1‖ₑ, mul_assoc]
    refine mul_le_mul' (hB _ _) ?_
    rcases le_total ‖c q.1‖ₑ ‖d q.2‖ₑ with hle | hle
    · refine le_trans ?_ le_add_self
      rw [sq]
      exact mul_le_mul_left hle _
    · refine le_trans ?_ le_self_add
      rw [sq]
      exact mul_le_mul_right hle _
  refine (tsum_le_tsum hle).trans ?_
  rw [tsum_add]
  refine add_le_add ?_ ?_
  · rw [tsum_prod', ← tsum_enorm_sq c, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    dsimp only
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hrow i) _
  · rw [tsum_prod', tsum_comm, ← tsum_enorm_sq d, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    dsimp only
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hcol j) _

/-- A localized frame `k` of a Hilbert space has a localized pseudo-inverse `B` of its Gram matrix:
`⟪h, f⟫ = ∑_i ∑_j ⟪h, k_i⟫ B_ij ⟪k_j, f⟫`. The product of `B` with the Gram matrix is an orthogonal
projection, so its diagonal is bounded by `1`. The envelope of `B` depends only on the data. -/
theorem exists_localized_pseudoinverse {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {J : Type u} (y : J → E), IsRelSep N y →
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (k : J → H),
      (∀ i j, ‖inner ℂ (k i) (k j)‖ₑ ≤ Θ (y i - y j)) →
      (∀ f : H, ENNReal.ofReal (a * ‖f‖ ^ 2) ≤ ∑' j, ‖inner ℂ (k j) f‖ₑ ^ 2) →
      ∃ B : J → J → ℂ, (∀ i j, ‖B i j‖ₑ ≤ W (y i - y j)) ∧ (∀ i j, B j i = conj (B i j)) ∧
        (∀ i, ‖∑' l, B i l * inner ℂ (k l) (k i)‖ ≤ 1) ∧
        (∀ h f : H, Summable (fun q : J × J ↦ inner ℂ h (k q.1) * B q.1 q.2 * inner ℂ (k q.2) f)) ∧
        ∀ h f : H, inner ℂ h f =
          ∑' q : J × J, inner ℂ h (k q.1) * B q.1 q.2 * inner ℂ (k q.2) f := by
  obtain ⟨W₁, hW₁, horth⟩ := exists_envelope_orthogonal.{u} hΘ N ha
  have hΘ₂ : amalgamNorm (fun x ↦ Θ x + W₁ (-x)) < ∞ :=
    (amalgamNorm_add_le _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨hΘ, (amalgamNorm_comp_neg W₁).trans_lt hW₁⟩)
  set m : ℝ := min a 1
  have hm0 : 0 < m := lt_min ha one_pos
  obtain ⟨W₂, hW₂, hinv⟩ := exists_envelope_of_inverse.{u} hΘ₂ N m.toNNReal⁻¹
  have hW : amalgamNorm (fun x ↦ W₂ (-x) + W₁ (-x)) < ∞ :=
    (amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨(amalgamNorm_comp_neg W₂).trans_lt hW₂, (amalgamNorm_comp_neg W₁).trans_lt hW₁⟩)
  refine ⟨_, hW, fun {J} y hy H _ _ _ k hk hframe ↦ ?_⟩
  classical
  obtain ⟨T, hT⟩ := exists_analysis hΘ N y hy k hk
  set S : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 := T ∘L T.adjoint
  have hSsa : IsSelfAdjoint S := T.isPositive_self_comp_adjoint.isSelfAdjoint
  have hSmat : ∀ i j, S (unitVec j) i = inner ℂ (k i) (k j) := fun i j ↦ by
    change T (T.adjoint (unitVec j)) i = _
    rw [adjoint_analysis_unitVec hT, hT]
  -- the analysis operator is bounded below, so its range is closed
  have hTlow : ∀ f : H, a * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2 := by
    intro f
    have h := hframe f
    simp only [← hT] at h
    rw [tsum_enorm_sq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
    exact h
  obtain ⟨hUclosed, hTinj, hS0, hSlow⟩ := analysis_range_properties T ha hTlow
  set U : Submodule ℂ (lp (fun _ : J ↦ ℂ) 2) := T.range
  have : CompleteSpace U := hUclosed.completeSpace_coe
  have hSU : ∀ c, S c ∈ U := fun c ↦ ⟨T.adjoint c, rfl⟩
  set P := U.starProjection
  have hQ := horth y hy S U hSsa hSU hS0 hSlow fun i j ↦ by rw [hSmat]; exact hk i j
  have hPfix : ∀ c ∈ U, P c = c := fun c hc ↦ U.starProjection_eq_self_iff.2 hc
  -- `G + (1 - P)` is invertible with a localized inverse
  set M : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 := S + (1 - P) with hM
  have hMsa : IsSelfAdjoint M :=
    hSsa.add ((IsSelfAdjoint.one _).sub (isSelfAdjoint_starProjection U))
  have hMlow : ∀ c, ‖c‖ ≤ (m.toNNReal⁻¹ : ℝ≥0) * ‖M c‖ := fun c ↦ by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hm0.le, inv_mul_eq_div, le_div_iff₀ hm0, mul_comm]
    exact min_mul_norm_le_add_one_sub_starProjection U S ha hSU hS0 hSlow c
  have hMunit : IsUnit M :=
    isUnit_of_boundedBelow M _ hMlow (by rw [hMsa.adjoint_eq]; exact hMlow)
  obtain ⟨hBsa, hBS, hSB⟩ := pseudoInverse_properties U hSsa hSU hS0 hMunit
  rw [← hM] at hBsa hBS hSB
  set R := Ring.inverse M
  have hMR : ∀ c, M (R c) = c := fun c ↦
    DFunLike.congr_fun (Ring.mul_inverse_cancel M hMunit) c
  set Bop : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 := R - (1 - P)
  set B : J → J → ℂ := fun i j ↦ Bop (unitVec j) i
  have hBW : ∀ i j, ‖B i j‖ₑ ≤ W₂ (-(y i - y j)) + W₁ (-(y i - y j)) := by
    intro i j
    rw [neg_sub]
    have h : B i j = R (unitVec j) i - (unitVec j - P (unitVec j) : lp (fun _ : J ↦ ℂ) 2) i := rfl
    rw [h, sub_eq_add_neg]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ((eNorm_neg _).trans_le (hQ i j)))
    refine hinv y hy M (fun i' j' ↦ ?_) hMlow _ j (hMR _) i
    have h' : M (unitVec j') i' = S (unitVec j') i' +
        (unitVec j' - P (unitVec j') : lp (fun _ : J ↦ ℂ) 2) i' := rfl
    rw [h', hSmat, neg_sub]
    exact (eNorm_add_le _ _).trans (add_le_add (hk _ _) (hQ _ _))
  have hBv : ∀ (c : lp (fun _ : J ↦ ℂ) 2) i, Bop c i = ∑' j, B i j * c j := fun c i ↦
    apply_eq_tsum_matrix Bop c i
  have hsum : ∀ h f : H,
      Summable (fun q : J × J ↦ inner ℂ h (k q.1) * B q.1 q.2 * inner ℂ (k q.2) f) := by
    intro h f
    refine (summable_bilinear hW N y hy B hBW (T h) (T f)).congr fun q ↦ ?_
    rw [hT, hT, inner_conj_symm]
  refine ⟨B, hBW, fun i j ↦ matrix_conj_of_isSelfAdjoint hBsa i j, fun i ↦ ?_, hsum,
    fun h f ↦ ?_⟩
  · have h : ∑' l, B i l * inner ℂ (k l) (k i) = P (unitVec i) i := by
      rw [← hBS, hBv]
      exact tsum_congr fun l ↦ by rw [hSmat]
    rw [h]
    exact (lp.norm_apply_le_norm (by norm_num) _ i).trans
      ((U.norm_starProjection_apply_le _).trans_eq (norm_unitVec i))
  · have hf : T.adjoint (Bop (T f)) = f := by
      refine hTinj ?_
      change S (Bop (T f)) = T f
      rw [hSB, hPfix _ (show T f ∈ U from ⟨f, rfl⟩)]
    conv_lhs => rw [← hf]
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum,
      (hsum h f).tsum_prod' fun i ↦ (hsum h f).prod_factor i]
    refine tsum_congr fun i ↦ ?_
    rw [RCLike.inner_apply, hBv, hT, inner_conj_symm, ← tsum_mul_right]
    exact tsum_congr fun j ↦ by rw [hT]; ring

/-- A localized Riesz sequence has a Gram matrix with a localized inverse. -/
theorem exists_localized_inverse {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {J : Type u} (y : J → E), IsRelSep N y →
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (k : J → H),
      (∀ i j, ‖inner ℂ (k i) (k j)‖ₑ ≤ Θ (y i - y j)) →
      (∀ c : J →₀ ℂ, a * ∑ j ∈ c.support, ‖c j‖ ^ 2 ≤ ‖∑ j ∈ c.support, c j • k j‖ ^ 2) →
      ∃ B : J → J → ℂ, (∀ i j, ‖B i j‖ₑ ≤ W (y i - y j)) ∧ (∀ i j, B j i = conj (B i j)) ∧
        open scoped Classical in
        ∀ i j, ∑' l, inner ℂ (k i) (k l) * B l j = if i = j then 1 else 0 := by
  obtain ⟨W, hW, hinv⟩ := exists_envelope_of_inverse.{u} hΘ N a.toNNReal⁻¹
  refine ⟨fun x ↦ W (-x), (amalgamNorm_comp_neg W).trans_lt hW,
    fun {J} y hy H _ _ _ k hk hriesz ↦ ?_⟩
  classical
  obtain ⟨T, hT⟩ := exists_analysis hΘ N y hy k hk
  set S : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 := T ∘L T.adjoint
  have hSsa : IsSelfAdjoint S := T.isPositive_self_comp_adjoint.isSelfAdjoint
  have hSmat : ∀ i j, S (unitVec j) i = inner ℂ (k i) (k j) := fun i j ↦ by
    change T (T.adjoint (unitVec j)) i = _
    rw [adjoint_analysis_unitVec hT, hT]
  -- the Riesz bound extends from finite sums to `ℓ²`
  have hlow : ∀ c : lp (fun _ : J ↦ ℂ) 2, a * ‖c‖ ^ 2 ≤ ‖T.adjoint c‖ ^ 2 := by
    intro c
    have hfin : ∀ s : Finset J, a * ‖∑ j ∈ s, c j • unitVec j‖ ^ 2 ≤
        ‖T.adjoint (∑ j ∈ s, c j • unitVec j)‖ ^ 2 := by
      intro s
      set d : J →₀ ℂ := Finsupp.indicator s fun j _ ↦ c j
      have hds : d.support ⊆ s := Finsupp.support_indicator_subset _ _
      have hdc : ∀ j ∈ s, d j = c j := fun j hj ↦ Finsupp.indicator_of_mem hj _
      have h1 : ‖∑ j ∈ s, c j • unitVec j‖ ^ 2 = ∑ j ∈ d.support, ‖d j‖ ^ 2 := by
        have h := lp.norm_sum_single (p := 2) (E := fun _ : J ↦ ℂ) (by norm_num) (fun j ↦ c j) s
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
        have h' : ∑ j ∈ s, c j • unitVec j = ∑ j ∈ s, lp.single 2 j (c j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← lp.single_smul]; simp
        rw [h', h, Finset.sum_subset hds fun j _ hj ↦ by
          rw [Finsupp.notMem_support_iff.1 hj]; simp]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hdc j hj]
      have h2 : T.adjoint (∑ j ∈ s, c j • unitVec j) = ∑ j ∈ d.support, d j • k j := by
        rw [map_sum, Finset.sum_subset hds fun j _ hj ↦ by
          rw [Finsupp.notMem_support_iff.1 hj, zero_smul]]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [map_smul, adjoint_analysis_unitVec hT, hdc j hj]
      rw [h1, h2]
      exact hriesz d
    have h := hasSum_smul_unitVec c
    exact le_of_tendsto_of_tendsto' ((h.norm.pow 2).const_mul a)
      (((T.adjoint.continuous.tendsto c).comp h).norm.pow 2) hfin
  have hSlow : ∀ c : lp (fun _ : J ↦ ℂ) 2, a * ‖c‖ ≤ ‖S c‖ := by
    intro c
    have h1 : ‖T.adjoint c‖ ^ 2 ≤ ‖S c‖ * ‖c‖ := by
      have h : inner ℂ (S c) c = inner ℂ (T.adjoint c) (T.adjoint c) := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        rfl
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← h]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    rcases (norm_nonneg c).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    refine le_of_mul_le_mul_right ?_ h0
    calc a * ‖c‖ * ‖c‖ = a * ‖c‖ ^ 2 := by ring
      _ ≤ ‖S c‖ * ‖c‖ := (hlow c).trans h1
  have hSlow' : ∀ c, ‖c‖ ≤ (a.toNNReal⁻¹ : ℝ≥0) * ‖S c‖ := fun c ↦ by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ ha.le, inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
    exact hSlow c
  have hSunit : IsUnit S :=
    isUnit_of_boundedBelow S _ hSlow' (by rw [hSsa.adjoint_eq]; exact hSlow')
  set R := Ring.inverse S
  have hSR : ∀ c, S (R c) = c := fun c ↦
    DFunLike.congr_fun (Ring.mul_inverse_cancel S hSunit) c
  refine ⟨fun i j ↦ R (unitVec j) i, fun i j ↦ ?_,
    fun i j ↦ matrix_conj_of_isSelfAdjoint hSsa.ringInverse i j, fun i j ↦ ?_⟩
  · change _ ≤ W (-(y i - y j))
    rw [neg_sub]
    exact hinv y hy S (fun i' j' ↦ by rw [hSmat]; exact hk _ _) hSlow' _ j (hSR _) i
  · have h : ∑' l, inner ℂ (k i) (k l) * R (unitVec j) l = S (R (unitVec j)) i := by
      rw [apply_eq_tsum_matrix S]
      exact tsum_congr fun l ↦ by rw [hSmat]
    rw [h, hSR]
    split_ifs with hij
    · subst hij; simp
    · simp [hij]

end SD
