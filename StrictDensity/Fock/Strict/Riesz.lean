/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Frame

/-!
# Riesz bases of reproducing kernels

A Riesz basis of multiples of reproducing kernels of `A²_φ` is indexed by a set that is both
sampling and interpolating for `A²_φ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-- A finite linear combination of the kernels, seen in `L²`. -/
private lemma coeFn_sum_kerLp (hφ : IsWeight m M φ) {ι : Type*} (s : Finset ι) (x : ι → Cn n)
    (d : ι → ℂ) : ⇑(∑ i ∈ s, d i • kerLp hφ (x i)) =ᵐ[volume]
      fun z ↦ (∑ i ∈ s, d i * fockKernel φ z (x i)) * (Real.exp (-φ z) : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Cn n))] with z _
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (d i • kerLp hφ (x i)) (∑ j ∈ s, d j • kerLp hφ (x j)),
      Lp.coeFn_smul (d i) (kerLp hφ (x i)), coeFn_kerLp hφ (x i), ih] with z h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hi, smul_eq_mul]
    ring

/-- The Bessel inequality that follows from the upper bound of a synthesis operator. -/
private lemma sum_sq_inner_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ι → H} {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ (s : Finset ι) (e : ι → ℂ), ‖∑ i ∈ s, e i • k i‖ ^ 2 ≤ U * ∑ i ∈ s, ‖e i‖ ^ 2)
    (g : H) (s : Finset ι) : ∑ i ∈ s, ‖inner ℂ (k i) g‖ ^ 2 ≤ U * ‖g‖ ^ 2 := by
  set e : ι → ℂ := fun i ↦ inner ℂ (k i) g
  set S : ℝ := ∑ i ∈ s, ‖e i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1 : inner ℂ (∑ i ∈ s, e i • k i) g = (S : ℂ) := by
    rw [sum_inner, hS]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, mul_comm]
    exact Complex.mul_conj' _
  have h2 : S ≤ ‖∑ i ∈ s, e i • k i‖ * ‖g‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (∑ i ∈ s, e i • k i) g
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg hS0] at this
  have h3 : S * S ≤ (U * ‖g‖ ^ 2) * S := by
    calc S * S ≤ (‖∑ i ∈ s, e i • k i‖ * ‖g‖) * (‖∑ i ∈ s, e i • k i‖ * ‖g‖) :=
          mul_self_le_mul_self hS0 h2
      _ = ‖∑ i ∈ s, e i • k i‖ ^ 2 * ‖g‖ ^ 2 := by ring
      _ ≤ (U * S) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right (h s e) (by positivity)
      _ = (U * ‖g‖ ^ 2) * S := by ring
  change S ≤ U * ‖g‖ ^ 2
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h3 h0

/-- The lower bound of a synthesis operator controls the vectors of the closed span by their
coefficients. -/
private lemma sq_le_of_mem_closure {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ι → H} {L : ℝ} (hL : 0 < L)
    (h : ∀ (s : Finset ι) (e : ι → ℂ), L * ∑ i ∈ s, ‖e i‖ ^ 2 ≤ ‖∑ i ∈ s, e i • k i‖ ^ 2)
    {g : H} (hsum : Summable fun i ↦ ‖inner ℂ (k i) g‖ ^ 2)
    (hg : g ∈ closure (Submodule.span ℂ (range k) : Set H)) :
    L * ‖g‖ ^ 2 ≤ ∑' i, ‖inner ℂ (k i) g‖ ^ 2 := by
  set T : ℝ := ∑' i, ‖inner ℂ (k i) g‖ ^ 2
  have hT0 : 0 ≤ T := tsum_nonneg fun _ ↦ by positivity
  have key : ∀ v ∈ closure (Submodule.span ℂ (range k) : Set H),
      L * ‖inner ℂ v g‖ ^ 2 ≤ ‖v‖ ^ 2 * T := by
    intro v hv
    refine closure_minimal (t := {u | L * ‖inner ℂ u g‖ ^ 2 ≤ ‖u‖ ^ 2 * T}) ?_
      (isClosed_le (((continuous_id.inner continuous_const).norm.pow 2).const_mul L)
        ((continuous_norm.pow 2).mul continuous_const)) hv
    intro w hw
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
    change L * ‖inner ℂ (∑ i ∈ c.support, c i • k i) g‖ ^ 2 ≤
      ‖∑ i ∈ c.support, c i • k i‖ ^ 2 * T
    have h1 : ‖inner ℂ (∑ i ∈ c.support, c i • k i) g‖ ≤
        ∑ i ∈ c.support, ‖c i‖ * ‖inner ℂ (k i) g‖ := by
      rw [sum_inner]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [inner_smul_left, norm_mul, RCLike.norm_conj]
    have h2 : ‖inner ℂ (∑ i ∈ c.support, c i • k i) g‖ ^ 2 ≤
        (∑ i ∈ c.support, ‖c i‖ ^ 2) * T := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun _ _ ↦ by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
    calc L * ‖inner ℂ (∑ i ∈ c.support, c i • k i) g‖ ^ 2
        ≤ L * ((∑ i ∈ c.support, ‖c i‖ ^ 2) * T) := mul_le_mul_of_nonneg_left h2 hL.le
      _ = (L * ∑ i ∈ c.support, ‖c i‖ ^ 2) * T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h _ _) hT0
  have h1 := key g hg
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hT0
  · have h2 : (0 : ℝ) < ‖g‖ ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    calc L * ‖g‖ ^ 2 * ‖g‖ ^ 2 = L * (‖g‖ ^ 2) ^ 2 := by ring
      _ ≤ ‖g‖ ^ 2 * T := h1
      _ = T * ‖g‖ ^ 2 := mul_comm _ _

/-- The normalized kernel `e^{-φ(x)} K_{φ,x}`, seen in `L²`. -/
def normKerLp (hφ : IsWeight m M φ) (x : Cn n) : Lp ℂ 2 (volume : Measure (Cn n)) :=
  (Real.exp (-φ x) : ℂ) • kerLp hφ x

/-- The inner products of the normalized kernels form the normalized kernel. -/
theorem inner_normKerLp (hφ : IsWeight m M φ) (x y : Cn n) :
    inner ℂ (normKerLp hφ x) (normKerLp hφ y) = normKernel φ x y := by
  rw [normKerLp, normKerLp, inner_smul_left, inner_smul_right, inner_kerLp_kerLp,
    Complex.conj_ofReal, normKernel, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
  ring

/-- The normalized kernels are uniformly bounded below and above on the diagonal. -/
private lemma exists_diag_bounds (hφ : IsWeight m M φ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ z : Cn n,
      c₀ ≤ (fockKernel φ z z).re * Real.exp (-φ z) ^ 2 ∧
        (fockKernel φ z z).re * Real.exp (-φ z) ^ 2 ≤ C₀ := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hker⟩ := exists_kernel_bounds n hφ.pos M
  have hb := hker φ hφ
  refine ⟨c₀, C₀, hc₀, hC₀, fun z ↦ ?_⟩
  have e2 : Real.exp (-2 * φ z) = Real.exp (-φ z) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have e3 : Real.exp (-φ z - φ z) = Real.exp (-φ z) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  refine ⟨e2 ▸ hb.1 z, ?_⟩
  have := hb.2 z z
  rw [sub_self, norm_zero, mul_zero, Real.exp_zero, mul_one, e3] at this
  exact (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (sq_nonneg _)).trans this

private lemma norm_sq_kerLp (hφ : IsWeight m M φ) (x : Cn n) :
    ‖kerLp hφ x‖ ^ 2 = (fockKernel φ x x).re := by
  rw [← inner_kerLp_kerLp hφ x x]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The normalized kernels at the points of a Riesz basis of multiples of kernels form a Riesz
sequence. -/
theorem exists_riesz_bounds_normKerLp (hφ : IsWeight m M φ) {a : Λ → ℂ}
    (h : IsRieszBasisOfKernels φ Λ a) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ (s : Finset Λ) (e : Λ → ℂ),
      L * ∑ i ∈ s, ‖e i‖ ^ 2 ≤ ‖∑ i ∈ s, e i • normKerLp hφ i‖ ^ 2 ∧
        ‖∑ i ∈ s, e i • normKerLp hφ i‖ ^ 2 ≤ U * ∑ i ∈ s, ‖e i‖ ^ 2 := by
  classical
  obtain ⟨A, B₀, hA, hAB⟩ := h.bounds
  set B : ℝ := max B₀ 1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨c₀, C₀, hc₀, hC₀, hdiag⟩ := exists_diag_bounds hφ
  set E : Cn n → ℝ := fun z ↦ Real.exp (-φ z)
  have hE : ∀ z, 0 < E z := fun z ↦ Real.exp_pos _
  -- the synthesis map in terms of `L²`
  have hnorm : ∀ (s : Finset Λ) (d : Λ → ℂ), ‖∑ i ∈ s, d i • kerLp hφ i‖ ^ 2 =
      ∫ z, ‖∑ i ∈ s, d i * fockKernel φ z i‖ ^ 2 * Real.exp (-2 * φ z) :=
    fun s d ↦ norm_sq_eq_integral_of_ae (coeFn_sum_kerLp hφ s (fun i : Λ ↦ (i : Cn n)) d)
  have hRiesz : ∀ (s : Finset Λ) (c : Λ → ℂ),
      A * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, (c i * a i) • kerLp hφ i‖ ^ 2 ∧
        ‖∑ i ∈ s, (c i * a i) • kerLp hφ i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    intro s c
    set c' : Λ →₀ ℂ := Finsupp.onFinset s (fun i ↦ if i ∈ s then c i else 0)
      (fun i hi ↦ by by_contra h; exact hi (ite_eq_right h)) with hc'
    have hsub : c'.support ⊆ s := Finsupp.support_onFinset_subset
    have hv : ∀ i ∈ s, c' i = c i := fun i hi ↦ by simp [hc', hi]
    have h1 : ∑ i ∈ c'.support, ‖c' i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      rw [Finset.sum_subset hsub fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.1 hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hv i hi]
    have h2 : (fun z ↦ ‖∑ i ∈ c'.support, c' i * (a i * fockKernel φ z i)‖ ^ 2 *
          Real.exp (-2 * φ z)) =
        fun z ↦ ‖∑ i ∈ s, (c i * a i) * fockKernel φ z i‖ ^ 2 * Real.exp (-2 * φ z) := by
      funext z
      rw [Finset.sum_subset hsub fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.1 hi]]
      congr 3
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hv i hi, mul_assoc]
    have := hAB c'
    rw [h1, h2, ← hnorm] at this
    exact ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))⟩
  -- the size of the coefficients
  have ha : ∀ i : Λ, A / C₀ * E i ^ 2 ≤ ‖a i‖ ^ 2 ∧ ‖a i‖ ^ 2 ≤ B / c₀ * E i ^ 2 := by
    intro i
    have h1 := hRiesz {i} fun _ ↦ 1
    simp only [Finset.sum_singleton, norm_one, one_pow, mul_one, one_mul] at h1
    have h2 : ‖a i • kerLp hφ i‖ ^ 2 = ‖a i‖ ^ 2 * (fockKernel φ i i).re := by
      rw [norm_smul, mul_pow, norm_sq_kerLp]
    rw [h2] at h1
    have hd : c₀ ≤ (fockKernel φ i i).re * E i ^ 2 ∧ (fockKernel φ i i).re * E i ^ 2 ≤ C₀ :=
      hdiag i
    have hE2 : 0 < E i ^ 2 := pow_pos (hE i) 2
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hC₀]
      calc A * E i ^ 2 ≤ ‖a i‖ ^ 2 * (fockKernel φ i i).re * E i ^ 2 :=
            mul_le_mul_of_nonneg_right h1.1 hE2.le
        _ = ‖a i‖ ^ 2 * ((fockKernel φ i i).re * E i ^ 2) := by ring
        _ ≤ ‖a i‖ ^ 2 * C₀ := mul_le_mul_of_nonneg_left hd.2 (sq_nonneg _)
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      calc ‖a i‖ ^ 2 * c₀ ≤ ‖a i‖ ^ 2 * ((fockKernel φ i i).re * E i ^ 2) :=
            mul_le_mul_of_nonneg_left hd.1 (sq_nonneg _)
        _ = ‖a i‖ ^ 2 * (fockKernel φ i i).re * E i ^ 2 := by ring
        _ ≤ B * E i ^ 2 := mul_le_mul_of_nonneg_right h1.2 hE2.le
  have ha0 : ∀ i : Λ, a i ≠ 0 := fun i h0 ↦ by
    have := (ha i).1
    rw [h0, norm_zero, zero_pow two_ne_zero] at this
    exact absurd this (not_le.2 (mul_pos (div_pos hA hC₀) (pow_pos (hE _) 2)))
  -- the normalized kernels form a Riesz sequence
  set L : ℝ := A * c₀ / B with hLdef
  set U : ℝ := B * C₀ / A with hUdef
  have hL : 0 < L := div_pos (mul_pos hA hc₀) hB
  have hU : 0 < U := div_pos (mul_pos hB hC₀) hA
  refine ⟨L, U, hL, hU, ?_⟩
  have hframe : ∀ (s : Finset Λ) (e : Λ → ℂ),
      L * ∑ i ∈ s, ‖e i‖ ^ 2 ≤ ‖∑ i ∈ s, e i • normKerLp hφ i‖ ^ 2 ∧
        ‖∑ i ∈ s, e i • normKerLp hφ i‖ ^ 2 ≤ U * ∑ i ∈ s, ‖e i‖ ^ 2 := by
    intro s e
    set c : Λ → ℂ := fun i ↦ e i * (E i : ℂ) / a i with hc
    have h1 : ∑ i ∈ s, e i • normKerLp hφ i = ∑ i ∈ s, (c i * a i) • kerLp hφ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [normKerLp, smul_smul, hc]
      simp only [div_mul_cancel₀ _ (ha0 i)]
      rfl
    have h2 : ∀ i : Λ, c₀ / B * ‖e i‖ ^ 2 ≤ ‖c i‖ ^ 2 ∧ ‖c i‖ ^ 2 ≤ C₀ / A * ‖e i‖ ^ 2 := by
      intro i
      have hai : 0 < ‖a i‖ ^ 2 := pow_pos (norm_pos_iff.2 (ha0 i)) 2
      have hci : ‖c i‖ ^ 2 = ‖e i‖ ^ 2 * E i ^ 2 / ‖a i‖ ^ 2 := by
        rw [hc]
        simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hE _).le]
        rw [div_pow, mul_pow]
      rw [hci, le_div_iff₀ hai, div_le_iff₀ hai]
      constructor
      · calc c₀ / B * ‖e i‖ ^ 2 * ‖a i‖ ^ 2 ≤ c₀ / B * ‖e i‖ ^ 2 * (B / c₀ * E i ^ 2) :=
              mul_le_mul_of_nonneg_left (ha i).2 (by positivity)
          _ = ‖e i‖ ^ 2 * E i ^ 2 := by field_simp
      · calc ‖e i‖ ^ 2 * E i ^ 2 = C₀ / A * ‖e i‖ ^ 2 * (A / C₀ * E i ^ 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (ha i).1 (by positivity)
    rw [h1]
    constructor
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ (h2 i).1) hA.le).trans (hRiesz s c).1)
      rw [← Finset.mul_sum, hLdef]; ring
    · refine (hRiesz s c).2.trans ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ (h2 i).2) hB.le).trans (le_of_eq ?_))
      rw [← Finset.mul_sum, hUdef]; ring
  exact hframe

/-- A set whose normalized kernels satisfy the upper bound of a Riesz sequence is relatively
separated. -/
theorem isRelativelySeparated_of_normKerLp_bound (hφ : IsWeight m M φ) {U : ℝ} (hU : 0 ≤ U)
    (hbessel : ∀ (s : Finset Λ) (e : Λ → ℂ),
      ‖∑ i ∈ s, e i • normKerLp hφ i‖ ^ 2 ≤ U * ∑ i ∈ s, ‖e i‖ ^ 2) :
    IsRelativelySeparated Λ := by
  classical
  obtain ⟨c₀, C₀, hc₀, _, hdiag⟩ := exists_diag_bounds hφ
  obtain ⟨c₁, C₁, hc₁, hC₁, hker⟩ := exists_kernel_bounds n hφ.pos M
  have hb := hker φ hφ
  set E : Cn n → ℝ := fun z ↦ Real.exp (-φ z)
  have hE : ∀ z, 0 < E z := fun z ↦ Real.exp_pos _
  have hkx : ∀ x : Cn n, ‖normKerLp hφ x‖ ^ 2 ≤ C₀ := by
    intro x
    rw [normKerLp, norm_smul, mul_pow, norm_sq_kerLp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact (hdiag x).2
  set V : ℝ := (volume (ball (0 : Cn n) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set η : ℝ := c₀ / (2 * (C₁ * V + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hmod⟩ := exists_abs_sub_le n M hη0
  have hnear : ∀ x z : Cn n, dist x z ≤ δ → c₀ / 2 ≤ ‖normKernel φ z x‖ := by
    intro x z hxz
    set f : Cn n → ℂ := fun w ↦ fockKernel φ w x * (E x : ℂ) with hf
    have hfn : ∀ w, ‖f w‖ * Real.exp (-φ w) = ‖normKernel φ w x‖ := by
      intro w
      simp only [hf, normKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hE _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [mul_assoc, sub_eq_add_neg, Real.exp_add, mul_comm (E x)]
    have hfx : c₀ ≤ ‖f x‖ * Real.exp (-φ x) := by
      rw [hf]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hE _).le]
      rw [mul_assoc, ← sq]
      exact (hdiag x).1.trans
        (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (sq_nonneg _))
    have hint : ∫⁻ w in ball x 1, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ≤
        ENNReal.ofReal (C₁ * V) := by
      refine (setLIntegral_mono measurable_const fun w _ ↦ ENNReal.ofReal_le_ofReal
        (show ‖f w‖ * Real.exp (-φ w) ≤ C₁ from ?_)).trans ?_
      · rw [hfn, normKernel, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (hb.2 w x).trans (mul_le_of_le_one_right hC₁.le (Real.exp_le_one_iff.2
          (by nlinarith [norm_nonneg (w - x)])))
      · rw [setLIntegral_const, Measure.addHaar_ball_center, ENNReal.ofReal_mul hC₁.le, hV,
          ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have h1 := (hmod m φ hφ f ((differentiable_fockKernel hφ x).mul_const _) x z hxz).trans
      (mul_le_mul' le_rfl hint)
    rw [← ENNReal.ofReal_mul hη0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : η * (C₁ * V) ≤ c₀ / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hC₁.le hV0, hc₀.le]
    rw [← hfn]
    linarith [(le_abs_self _).trans (h1.trans h2)]
  -- the number of points near a given point
  obtain ⟨N, hN⟩ := exists_nat_ge (U * C₀ / (c₀ / 2) ^ 2)
  have hcount : ∀ x : Cn n, (Λ ∩ ball x δ).encard ≤ N := by
    intro x
    by_contra! hcon
    obtain ⟨t, ht, htc⟩ := exists_subset_encard_eq (show ((N + 1 : ℕ) : ℕ∞) ≤
      (Λ ∩ ball x δ).encard by
        rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt hcon)
    have htf : t.Finite := finite_of_encard_eq_coe htc
    set s : Finset Λ := htf.toFinset.subtype (· ∈ Λ) with hs
    have hsc : s.card = N + 1 := by
      rw [hs, Finset.card_subtype, Finset.filter_true_of_mem fun y hy ↦
        (ht (htf.mem_toFinset.1 hy)).1]
      rw [htf.encard_eq_coe_toFinset_card] at htc
      exact_mod_cast htc
    have h1 : (s.card : ℝ) * (c₀ / 2) ^ 2 ≤ U * C₀ := by
      have h2 : ∑ i ∈ s, (c₀ / 2) ^ 2 ≤
          ∑ i ∈ s, ‖inner ℂ (normKerLp hφ i) (normKerLp hφ x)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (by positivity) ?_ 2
        rw [inner_normKerLp]
        have hi' : (i : Cn n) ∈ t := htf.mem_toFinset.1 (Finset.mem_subtype.1 hi)
        refine hnear x i ?_
        rw [dist_comm]
        exact (mem_ball.1 (ht hi').2).le
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2.trans ((sum_sq_inner_le hU hbessel _ s).trans (mul_le_mul_of_nonneg_left (hkx x) hU))
    have h3 : (s.card : ℝ) ≤ N :=
      ((le_div_iff₀ (by positivity)).2 h1).trans hN
    rw [hsc] at h3
    exact absurd (Nat.cast_le.1 h3) (Nat.not_succ_le_self N)
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_closedBall (0 : Cn n) 1).finite_cover_balls hδ
  refine ⟨htf.toFinset.card * N, fun x ↦ ?_⟩
  have hsub : Λ ∩ ball x 1 ⊆ ⋃ e ∈ htf.toFinset, Λ ∩ ball (x + e) δ := by
    rintro y ⟨hy, hyx⟩
    have : y - x ∈ closedBall (0 : Cn n) 1 := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hyx).le
    obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 (hcov this)
    refine mem_iUnion₂.2 ⟨e, htf.mem_toFinset.2 he, hy, ?_⟩
    rw [mem_ball, dist_eq_norm] at hye ⊢
    rwa [sub_add_eq_sub_sub]
  refine (encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (N : ℕ∞) fun e _ ↦ hcount _).trans_eq ?_
  rw [nsmul_eq_mul, Nat.cast_mul]

/-- A complete system of kernels whose normalizations form a Riesz sequence is indexed by a
sampling set for `A²_φ`. -/
private lemma isSamplingSeq_two_of_riesz_bounds (hφ : IsWeight m M φ) {a : Λ → ℂ}
    (h : IsRieszBasisOfKernels φ Λ a) {L U : ℝ} (hL : 0 < L)
    (hU : 0 < U)
    (hframe : ∀ (s : Finset Λ) (e : Λ → ℂ),
      L * ∑ i ∈ s, ‖e i‖ ^ 2 ≤ ‖∑ i ∈ s, e i • normKerLp hφ i‖ ^ 2 ∧
        ‖∑ i ∈ s, e i • normKerLp hφ i‖ ^ 2 ≤ U * ∑ i ∈ s, ‖e i‖ ^ 2) :
    IsSamplingSeq φ 2 Λ := by
  classical
  have hcomp := h.complete
  set E : Cn n → ℝ := fun z ↦ Real.exp (-φ z)
  have hE : ∀ z, 0 < E z := fun z ↦ Real.exp_pos _
  refine ⟨(max (Real.sqrt (1 / L)) (Real.sqrt U)).toNNReal, fun f hf ↦ ?_⟩
  have hfL := memLp_two_of_memFock hφ.continuous hf
  set g := hfL.toLp _ with hg
  have hga : g =ᵐ[volume] fun z ↦ f z * (Real.exp (-φ z) : ℂ) := hfL.coeFn_toLp
  have hco : ∀ i : Λ, ‖inner ℂ (normKerLp hφ i) g‖ = ‖f i‖ * Real.exp (-φ i) := by
    intro i
    simp only [normKerLp, inner_smul_left, Complex.conj_ofReal]
    rw [inner_kerLp hφ hf hga, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hE _).le,
      mul_comm]
  have hbes : ∀ s : Finset Λ, ∑ i ∈ s, ‖inner ℂ (normKerLp hφ i) g‖ ^ 2 ≤ U * ‖g‖ ^ 2 :=
    sum_sq_inner_le (k := fun i : Λ ↦ normKerLp hφ i) hU.le (fun s e ↦ (hframe s e).2) g
  have hsum : Summable fun i : Λ ↦ ‖inner ℂ (normKerLp hφ i) g‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ by positivity) hbes
  set T : ℝ := ∑' i : Λ, ‖inner ℂ (normKerLp hφ i) g‖ ^ 2 with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun _ ↦ by positivity
  have hTU : T ≤ U * ‖g‖ ^ 2 := hsum.tsum_le_of_sum_le hbes
  -- completeness
  have hmemV : ∀ i : Λ, normKerLp hφ i ∈ fockSubmodule φ := by
    intro i
    exact (fockSubmodule φ).smul_mem _ ⟨fun z ↦ fockKernel φ z i,
      differentiable_fockKernel hφ i, coeFn_kerLp hφ i⟩
  set W := (Submodule.span ℂ (range fun i : Λ ↦ normKerLp hφ i)).topologicalClosure
  have hWV : W ≤ fockSubmodule φ :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (range_subset_iff.2 hmemV)) (isClosed_fockSubmodule hφ)
  have hgW : g ∈ W := by
    have : CompleteSpace W :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    obtain ⟨y, hy, z, hz, hyz⟩ := W.exists_add_mem_mem_orthogonal g
    have hgV : g ∈ fockSubmodule φ := ⟨f, hf.1, hga⟩
    have hzV : z ∈ fockSubmodule φ := by
      have : z = g - y := by rw [hyz, add_sub_cancel_left]
      rw [this]
      exact sub_mem hgV (hWV hy)
    obtain ⟨u, hu, huz⟩ := hzV
    have huF : MemFock φ 2 u :=
      memFock_two_of_memLp hφ.continuous hu ((Lp.memLp z).ae_eq huz)
    have hu0 : u = 0 := by
      refine hcomp u huF fun i ↦ ?_
      have h1 : inner ℂ (kerLp hφ i) z = 0 := by
        have h2 := Submodule.inner_right_of_mem_orthogonal
          (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))) hz
        simp only [normKerLp, inner_smul_left, Complex.conj_ofReal] at h2
        exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 (hE _).ne')
      rw [inner_kerLp hφ huF huz] at h1
      have h3 := (isReproducingKernel_fockKernel hφ).reproduces u huF i
      have e : (fun w ↦ u w * conj (a i * fockKernel φ w i) * (Real.exp (-2 * φ w) : ℂ)) =
          fun w ↦ conj (a i) * (u w * conj (fockKernel φ w i) * (Real.exp (-2 * φ w) : ℂ)) := by
        funext w
        rw [map_mul]; ring
      rw [e, integral_const_mul, ← h3, h1, mul_zero]
    have hz0 : z = 0 := by
      refine Lp.ext (huz.trans ?_)
      rw [hu0]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Cn n))] with w _
      simp
    rw [hyz, hz0, add_zero]
    exact hy
  have hLT : L * ‖g‖ ^ 2 ≤ T :=
    sq_le_of_mem_closure (k := fun i : Λ ↦ normKerLp hφ i) hL (fun s e ↦ (hframe s e).1) hsum hgW
  have hfn : fockNorm φ 2 f = ENNReal.ofReal ‖g‖ := by
    rw [fockNorm_eq_eLpNorm hφ.continuous hf.1.continuous, ofReal_norm, hg, Lp.eNorm_toLp]
  have hsn : seqNorm φ 2 Λ f = ENNReal.ofReal (Real.sqrt T) := by
    have h1 : ∀ i : Λ, ENNReal.ofReal (‖f i‖ * Real.exp (-φ i)) ^ (2 : ℝ) =
        ENNReal.ofReal (‖inner ℂ (normKerLp hφ i) g‖ ^ 2) := by
      intro i
      rw [← hco, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    rw [seqNorm, ite_eq_right ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, tsum_congr h1,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, ← hT,
      ENNReal.ofReal_rpow_of_nonneg hT0 (by norm_num), Real.sqrt_eq_rpow]
  have hcoe : ∀ x : ℝ, (x.toNNReal : ℝ≥0∞) = ENNReal.ofReal x := fun _ ↦ rfl
  have hC : 0 ≤ max (Real.sqrt (1 / L)) (Real.sqrt U) :=
    le_max_of_le_left (Real.sqrt_nonneg _)
  rw [hfn, hsn, hcoe, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hC]
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖g‖ ≤ Real.sqrt (1 / L) * Real.sqrt T := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [one_div_mul_eq_div, le_div_iff₀ hL, mul_comm]
      exact hLT
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.sqrt T ≤ Real.sqrt U * ‖g‖ := by
      refine (Real.sqrt_le_sqrt hTU).trans_eq ?_
      rw [Real.sqrt_mul hU.le, Real.sqrt_sq (norm_nonneg _)]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- The set of a Riesz basis of multiples of reproducing kernels of `A²_φ` is a sampling set and an
interpolating set for `A²_φ`. -/
theorem isSamplingSeq_and_isInterpolatingSeq_of_isRieszBasisOfKernels (hφ : IsWeight m M φ)
    {a : Λ → ℂ} (h : IsRieszBasisOfKernels φ Λ a) :
    IsSamplingSeq φ 2 Λ ∧ IsInterpolatingSeq φ 2 Λ := by
  obtain ⟨L, U, hL, hU, hframe⟩ := exists_riesz_bounds_normKerLp hφ h
  have hrel := isRelativelySeparated_of_normKerLp_bound hφ hU.le fun s e ↦ (hframe s e).2
  refine ⟨isSamplingSeq_two_of_riesz_bounds hφ h hL hU hframe,
    isInterpolatingSeq_of_gram hφ hrel hL (fun c ↦ ?_) one_le_two⟩
  have h1 := (hframe c.support c).1
  have h2 : ‖∑ i ∈ c.support, c i • normKerLp hφ i‖ ^ 2 = (∑ x ∈ c.support, ∑ y ∈ c.support,
      conj (c x) * normKernel φ x y * c y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    refine congrArg Complex.re (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_normKerLp]
    ring
  exact h1.trans_eq h2

end SD
