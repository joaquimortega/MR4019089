/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Abstract.Sjostrand
public import StrictDensity.Abstract.Frame.Series

/-!
# Wiener's lemma for the range of an idempotent (Theorem 7.1)

The pointwise estimate for `(P c)_γ` and Theorem 7.1.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Absolute convergence of the double series of a row, a matrix with bounded rows and a bounded
column. -/
private theorem tsum_enorm_mul_tsum_ne_top {I J : Type*} {a : I → ℂ} {P : I → J → ℂ} {d : J → ℂ}
    {C : ℝ≥0} {M : ℝ≥0∞} (ha : ∑' i, ‖a i‖ₑ ≤ C) (hP : ∀ i, ∑' j, ‖P i j‖ₑ ≤ C) (hM : M ≠ ∞)
    (hd : ∀ j, ‖d j‖ₑ ≤ M) : ∑' i, ‖a i‖ₑ * ∑' j, ‖P i j‖ₑ * ‖d j‖ₑ ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := (C : ℝ≥0∞) * (C * M))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hM)) ?_
  have h1 : ∀ i, ∑' j, ‖P i j‖ₑ * ‖d j‖ₑ ≤ C * M := fun i ↦ by
    refine (tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hd j)).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' (hP i) le_rfl
  refine (tsum_le_tsum fun i ↦ mul_le_mul' le_rfl (h1 i)).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' ha le_rfl

/-- A bounded column against a matrix with bounded rows gives an absolutely convergent series,
with a bound. -/
private theorem tsum_enorm_mul_le {J : Type*} {a d : J → ℂ} {C : ℝ≥0} {M : ℝ≥0∞}
    (ha : ∑' j, ‖a j‖ₑ ≤ C) (hd : ∀ j, ‖d j‖ₑ ≤ M) : ∑' j, ‖a j * d j‖ₑ ≤ C * M := by
  refine (tsum_le_tsum fun j ↦ ?_).trans
    ((ENNReal.tsum_mul_right (f := fun j ↦ ‖a j‖ₑ) (a := M)).le.trans (mul_le_mul' ha le_rfl))
  rw [eNorm_mul]
  exact mul_le_mul' le_rfl (hd j)

/-- The rows of `I - P`. -/
private theorem tsum_single_sub_mul {J : Type*} [DecidableEq J] {P : J → J → ℂ} {d : J → ℂ}
    (i : J) (h : Summable fun j ↦ P i j * d j) :
    ∑' j, ((if i = j then 1 else 0) - P i j) * d j = d i - ∑' j, P i j * d j := by
  have h1 : Summable fun j ↦ (if i = j then (1 : ℂ) else 0) * d j :=
    summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      rw [ite_eq_right (Ne.symm hj), zero_mul]
  simp only [sub_mul]
  rw [h1.tsum_sub h, tsum_eq_single i fun j hj ↦ by rw [ite_eq_right (Ne.symm hj), zero_mul],
    ite_eq_left rfl, one_mul]

/-- If `A` is bounded below on the range of the idempotent `P`, the matrix with the rows of `A P`
and of `I - P` is bounded below on all finitely supported sequences. -/
private theorem lpNorm_le_of_range {I J : Type*} [Countable J] {A : I → J → ℂ} {P : J → J → ℂ}
    {C K : ℝ≥0} (hrowP : ∀ i, ∑' j, ‖P i j‖ₑ ≤ C) (hrowA : ∀ l, ∑' i, ‖A l i‖ₑ ≤ C) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hbb : ∀ c : J → ℂ, lpNorm p c < ∞ → lpNorm p (fun i ↦ ∑' j, P i j * c j) ≤
      K * lpNorm p fun l ↦ ∑' i, A l i * ∑' j, P i j * c j)
    {B : I ⊕ J → J → ℂ} (hBl : ∀ l j, B (Sum.inl l) j = ∑' i, A l i * P i j)
    (hBr : ∀ (d : J → ℂ) (M : ℝ≥0∞), M ≠ ∞ → (∀ j, ‖d j‖ₑ ≤ M) → ∀ i,
      ∑' j, B (Sum.inr i) j * d j = d i - ∑' j, P i j * d j)
    {d : J → ℂ} (hd : (Function.support d).Finite) :
    lpNorm p d ≤ (K + 1 : ℝ≥0) * lpNorm p fun i ↦ ∑' j, B i j * d j := by
  have hfin : lpNorm p d < ∞ := by
    rw [lpNorm_eq_lpE]
    refine lpE_lt_top_of_finite_support hp (hd.subset fun j hj ↦ ?_) fun j ↦ eNorm_ne_top
    simpa using hj
  have hdM : ∀ j, ‖d j‖ₑ ≤ lpNorm p d := fun j ↦ by
    rw [lpNorm_eq_lpE]
    exact le_lpE hp (fun j ↦ ‖d j‖ₑ) j
  have h1 := hbb d hfin
  have h2 : (fun l ↦ ∑' i, A l i * ∑' j, P i j * d j) =
      fun l ↦ ∑' j, B (Sum.inl l) j * d j := by
    funext l
    simp only [hBl]
    exact tsum_mul_tsum_assoc _ _ _
      (tsum_enorm_mul_tsum_ne_top (hrowA l) hrowP hfin.ne hdM)
  rw [h2] at h1
  simp only [lpNorm_eq_lpE] at h1 ⊢
  set v : I ⊕ J → ℝ≥0∞ := fun i ↦ ‖∑' j, B i j * d j‖ₑ
  have h3 : lpE p (fun i ↦ ‖∑' j, P i j * d j‖ₑ) ≤ K * lpE p v :=
    h1.trans (mul_le_mul' le_rfl (lpE_comp_le Sum.inl_injective v))
  have h4 : lpE p (fun i ↦ ‖d i - ∑' j, P i j * d j‖ₑ) ≤ lpE p v := by
    refine le_trans (le_of_eq ?_) (lpE_comp_le Sum.inr_injective v)
    exact congrArg _ (funext fun i ↦ by simp only [v, hBr d _ hfin.ne hdM i])
  calc lpE p (fun i ↦ ‖d i‖ₑ)
      ≤ lpE p (fun i ↦ ‖∑' j, P i j * d j‖ₑ + ‖d i - ∑' j, P i j * d j‖ₑ) := by
        refine lpE_mono fun i ↦ ?_
        refine le_trans (le_of_eq ?_) (eNorm_add_le _ _)
        rw [add_sub_cancel]
    _ ≤ K * lpE p v + lpE p v := (lpE_add_le hp _ _).trans (add_le_add h3 h4)
    _ = (K + 1 : ℝ≥0) * lpE p v := by rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]

/-- The pointwise form of Theorem 7.1: if `A` is bounded below on the range of the idempotent `P`
in `ℓ^p`, then `|(P c)_γ| ≤ ∑_λ W (λ - γ) |(A P c)_λ|` for every bounded `c`, where the envelope
`W` depends only on the envelope of `A` and `P`, on the separation and on the lower bound. -/
theorem exists_envelope_range {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (N : ℕ) (K : ℝ≥0) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ Λ Γ : Set E, (∀ x, (Λ ∩ ball x 1).encard ≤ N) →
      (∀ x, (Γ ∩ ball x 1).encard ≤ N) →
      ∀ (A : Λ → Γ → ℂ) (P : Γ → Γ → ℂ), (∀ i j, ‖A i j‖ₑ ≤ Θ (i - j)) →
      (∀ i j, ‖P i j‖ₑ ≤ Θ (i - j)) → (∀ i j, ∑' l, P i l * P l j = P i j) →
      ∀ p : ℝ≥0∞, 1 ≤ p →
      (∀ c : Γ → ℂ, lpNorm p c < ∞ → lpNorm p (fun i ↦ ∑' j, P i j * c j) ≤
        K * lpNorm p fun l ↦ ∑' i, A l i * ∑' j, P i j * c j) →
      ∀ c : Γ → ℂ, lpNorm ∞ c < ∞ → ∀ γ : Γ,
        ‖∑' j, P γ j * c j‖ₑ ≤
          ∑' l : Λ, W (l - γ) * ‖∑' i, A l i * ∑' j, P i j * c j‖ₑ := by
  classical
  obtain ⟨W₀, hW₀, hcomp⟩ := exists_tsum_mul_le (E := E) hΘ hΘ N
  obtain ⟨Θ₂, hΘ₂def⟩ : ∃ Θ₂ : E → ℝ≥0∞,
      Θ₂ = fun t ↦ (ball (0 : E) 1).indicator 1 t + Θ t + W₀ t := ⟨_, rfl⟩
  have hΘ₂ : amalgamNorm Θ₂ < ∞ := by
    rw [hΘ₂def]
    refine (amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, hW₀⟩)
    exact (amalgamNorm_add_le _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨amalgamNorm_indicator_one_ball_lt_top 1, hΘ⟩)
  obtain ⟨W, hW, hS⟩ := exists_envelope_of_boundedBelow (E := E) hΘ₂ (N + N) (K + 1)
  obtain ⟨C, hC⟩ := exists_tsum_sub_bounds hΘ N
  refine ⟨W, hW, fun Λ Γ hΛ hΓ A P hA hP hPP p hp hbb c hc γ ↦ ?_⟩
  have hyΓ : IsRelSep N ((↑) : Γ → E) := isRelSep_coe hΓ
  have hyΛ : IsRelSep N ((↑) : Λ → E) := isRelSep_coe hΛ
  have := hyΓ.countable
  have := hyΛ.countable
  have hrowP : ∀ i : Γ, ∑' j : Γ, ‖P i j‖ₑ ≤ C := fun i ↦
    (tsum_le_tsum fun j ↦ hP i j).trans ((hC _ _ hyΓ hyΓ).1 i)
  have hrowA : ∀ l : Λ, ∑' i : Γ, ‖A l i‖ₑ ≤ C := fun l ↦
    (tsum_le_tsum fun i ↦ hA l i).trans ((hC _ _ hyΛ hyΓ).1 l)
  -- absolute convergence for bounded sequences
  have hassoc : ∀ (l : Λ) (d : Γ → ℂ) (M : ℝ≥0∞), M ≠ ∞ → (∀ j, ‖d j‖ₑ ≤ M) →
      ∑' i, A l i * ∑' j, P i j * d j = ∑' j, (∑' i, A l i * P i j) * d j :=
    fun l d M hM hd ↦ tsum_mul_tsum_assoc _ _ _
      (tsum_enorm_mul_tsum_ne_top (hrowA l) hrowP hM hd)
  obtain ⟨B, hBdef⟩ : ∃ B : Λ ⊕ Γ → Γ → ℂ, B = Sum.elim (fun l j ↦ ∑' i, A l i * P i j)
      (fun i j ↦ (if i = j then 1 else 0) - P i j) := ⟨_, rfl⟩
  have hBr : ∀ (d : Γ → ℂ) (M : ℝ≥0∞), M ≠ ∞ → (∀ j, ‖d j‖ₑ ≤ M) → ∀ i : Γ,
      ∑' j, B (Sum.inr i) j * d j = d i - ∑' j, P i j * d j := by
    intro d M hM hd i
    simp only [hBdef, Sum.elim_inr]
    exact tsum_single_sub_mul i (Summable.of_eNorm (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hM) (tsum_enorm_mul_le (hrowP i) hd)))
  have hxI : IsRelSep (N + N) (Sum.elim ((↑) : Λ → E) ((↑) : Γ → E)) := by
    intro z
    have h : Sum.elim ((↑) : Λ → E) ((↑) : Γ → E) ⁻¹' ball z 1 ⊆
        Sum.inl '' (((↑) : Λ → E) ⁻¹' ball z 1) ∪ Sum.inr '' (((↑) : Γ → E) ⁻¹' ball z 1) := by
      rintro (l | i) h
      · exact Or.inl ⟨l, h, rfl⟩
      · exact Or.inr ⟨i, h, rfl⟩
    refine (encard_le_encard h).trans ((encard_union_le _ _).trans ?_)
    rw [Sum.inl_injective.encard_image, Sum.inr_injective.encard_image, Nat.cast_add]
    exact add_le_add (hyΛ z) (hyΓ z)
  have hyJ : IsRelSep (N + N) ((↑) : Γ → E) := fun z ↦
    (hyΓ z).trans (by exact_mod_cast Nat.le_add_right N N)
  have hBle : ∀ (i : Λ ⊕ Γ) (j : Γ), ‖B i j‖ₑ ≤
      Θ₂ (Sum.elim ((↑) : Λ → E) ((↑) : Γ → E) i - j) := by
    rintro (l | i) j
    · simp only [hBdef, Sum.elim_inl, hΘ₂def]
      refine le_trans ?_ le_add_self
      refine eNorm_tsum_le_tsum_eNorm.trans ?_
      refine (tsum_le_tsum fun i ↦ ?_).trans (hcomp _ hyΓ (l : E) (j : E))
      rw [eNorm_mul]
      exact mul_le_mul' (hA l i) (hP i j)
    · simp only [hBdef, Sum.elim_inr, hΘ₂def]
      refine le_trans ?_ le_self_add
      refine (eNorm_sub_le).trans (add_le_add ?_ (hP i j))
      split_ifs with h
      · subst h
        simp
      · simp
  have hlow : ∀ d : Γ → ℂ, (Function.support d).Finite →
      lpNorm p d ≤ (K + 1 : ℝ≥0) * lpNorm p fun i ↦ ∑' j, B i j * d j := fun d hd ↦
    lpNorm_le_of_range hrowP hrowA hp hbb (fun l j ↦ by rw [hBdef, Sum.elim_inl]) hBr hd
  -- the bounded sequence `P c`
  set M : ℝ≥0∞ := lpNorm ∞ c
  have hcM : ∀ j, ‖c j‖ₑ ≤ M := fun j ↦ by
    simp only [M, lpNorm_eq_lpE]
    exact le_lpE le_top (fun j ↦ ‖c j‖ₑ) j
  set d : Γ → ℂ := fun i ↦ ∑' j, P i j * c j with hd
  have hdM : ∀ i, ‖d i‖ₑ ≤ C * M := fun i ↦
    eNorm_tsum_le_tsum_eNorm.trans (tsum_enorm_mul_le (hrowP i) hcM)
  have hCM : (C : ℝ≥0∞) * M ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hc.ne
  have hPd : ∀ i, ∑' j, P i j * d j = d i := fun i ↦ by
    rw [hd]
    dsimp only
    rw [tsum_mul_tsum_assoc _ _ _ (tsum_enorm_mul_tsum_ne_top (hrowP i) hrowP hc.ne hcM)]
    simp only [hPP]
  have hdtop : lpNorm ∞ d < ∞ := by
    rw [lpNorm_eq_lpE, lpE, ite_eq_left rfl]
    exact (iSup_le hdM).trans_lt hCM.lt_top
  refine (hS _ _ hxI hyJ B hBle p hp hlow d hdtop γ).trans (le_of_eq ?_)
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  have h0 : ∀ i : Γ, ∑' j, B (Sum.inr i) j * d j = 0 := fun i ↦ by
    rw [hBr d _ hCM hdM i, hPd, sub_self]
  simp only [h0, eNorm_zero, mul_zero, tsum_zero, add_zero, Sum.elim_inl]
  refine tsum_congr fun l ↦ ?_
  have h1 : ∑' j, B (Sum.inl l) j * d j = ∑' i, A l i * d i := by
    simp only [hBdef, Sum.elim_inl]
    rw [← hassoc l d _ hCM hdM]
    simp only [hPd]
  rw [h1]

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
  obtain ⟨W, hW, hpt⟩ := exists_envelope_range (E := E) hΘ N K
  obtain ⟨C, hC⟩ := exists_lpE_tsum_sub_le (amalgamNorm_neg_lt_top hW) N
  refine ⟨C, fun Λ Γ hΛ hΓ A P hA hP hPP p hp hbb q hq c hc ↦ ?_⟩
  have hc' : lpNorm ∞ c < ∞ := by
    rw [lpNorm_eq_lpE] at hc ⊢
    exact lpE_lt_top_of_le hq le_top hc
  have h := hpt Λ Γ hΛ hΓ A P hA hP hPP p hp hbb c hc'
  simp only [lpNorm_eq_lpE]
  refine le_trans (lpE_mono fun γ ↦ (h γ).trans_eq (tsum_congr fun l ↦ ?_))
    (hC _ _ (isRelSep_coe hΓ) (isRelSep_coe hΛ) q hq
      fun l : Λ ↦ ‖∑' i, A l i * ∑' j, P i j * c j‖ₑ)
  simp only [neg_sub]

end SD
