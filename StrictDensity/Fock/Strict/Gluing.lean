/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Strict.Envelope

/-!
# Gluing sparse peak functions

If `Λ` is interpolating and peak functions that vanish on `Λ` are centred at a sparse family of
points, `Λ` together with these points is interpolating: the matrix of the values of the peak
functions is a small perturbation of the identity of `ℓ^∞`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-- The system `β + K β = b` has a bounded solution if the rows of `K` have sums at most `1/2`
and `b` is bounded. -/
private theorem exists_lp_infty_add_tsum_eq {P : Type*} {K : P → P → ℂ}
    (hrow : ∀ p' : P, ∑' p : P, ‖K p' p‖ₑ ≤ 2⁻¹) {b : P → ℂ} {S : ℝ} (hbb : ∀ p, ‖b p‖ ≤ S) :
    ∃ β : lp (fun _ : P ↦ ℂ) ∞, (∀ p', Summable fun p ↦ K p' p * β p) ∧
      ∀ p', β p' + ∑' p, K p' p * β p = b p' := by
  have hterm : ∀ (β : lp (fun _ : P ↦ ℂ) ∞) (p' : P),
      Summable (fun p ↦ K p' p * β p) ∧ ‖∑' p, K p' p * β p‖ ≤ 2⁻¹ * ‖β‖ := by
    intro β p'
    have h1 : ∑' p, ‖K p' p * β p‖ₑ ≤ 2⁻¹ * ‖β‖ₑ := by
      refine (tsum_le_tsum fun p ↦ ?_).trans
        (ENNReal.tsum_mul_right.le.trans (mul_le_mul' (hrow p') le_rfl))
      rw [eNorm_mul]
      refine mul_le_mul' le_rfl ?_
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero β p)
    have h2 : (2⁻¹ : ℝ≥0∞) * ‖β‖ₑ = ENNReal.ofReal (2⁻¹ * ‖β‖) := by
      rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [h2] at h1
    have h3 : Summable fun p ↦ ‖K p' p * β p‖ := by
      have := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
      simpa only [toReal_eNorm] using this
    refine ⟨h3.of_norm, ?_⟩
    have h4 := (eNorm_tsum_le_tsum_eNorm (f := fun p ↦ K p' p * β p)).trans h1
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have hmem : ∀ β : lp (fun _ : P ↦ ℂ) ∞,
      Memℓp (fun p' ↦ b p' - ∑' p, K p' p * β p) ∞ := by
    intro β
    refine memℓp_infty ⟨S + 2⁻¹ * ‖β‖, ?_⟩
    rintro _ ⟨p', rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hbb p') (hterm β p').2)
  let Φ : lp (fun _ : P ↦ ℂ) ∞ → lp (fun _ : P ↦ ℂ) ∞ := fun β ↦ ⟨_, hmem β⟩
  have hΦ : ContractingWith 2⁻¹ Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun β γ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_ofNat]
    refine lp.norm_le_of_forall_le (by positivity) fun p' ↦ ?_
    have h1 : (Φ β - Φ γ : lp (fun _ : P ↦ ℂ) ∞) p' = -∑' p, K p' p * (β - γ : lp _ ∞) p := by
      have h2 : ∑' p, K p' p * (β - γ : lp (fun _ : P ↦ ℂ) ∞) p =
          (∑' p, K p' p * β p) - ∑' p, K p' p * γ p := by
        rw [← (hterm β p').1.tsum_sub (hterm γ p').1]
        exact tsum_congr fun p ↦ by rw [lp.coeFn_sub, Pi.sub_apply, mul_sub]
      rw [h2, lp.coeFn_sub, Pi.sub_apply]
      change (b p' - ∑' p, K p' p * β p) - (b p' - ∑' p, K p' p * γ p) = _
      ring
    rw [h1, norm_neg]
    exact (hterm (β - γ) p').2
  set β : lp (fun _ : P ↦ ℂ) ∞ := ContractingWith.fixedPoint Φ hΦ
  refine ⟨β, fun p' ↦ (hterm β p').1, fun p' ↦ ?_⟩
  have h1 : Φ β = β := hΦ.fixedPoint_isFixedPt
  have h2 : b p' - ∑' p, K p' p * β p = β p' :=
    congrFun (congrArg (fun x : lp (fun _ : P ↦ ℂ) ∞ ↦ (x : P → ℂ)) h1) p'
  rw [← h2]
  ring

/-- An interpolating set remains interpolating after adding the centres of a family of peak
functions that vanish on it and whose off-diagonal values have small row sums. -/
theorem isInterpolatingSeq_union_of_peaks {P : Type*} {y : P → Cn n} {N : ℕ} (hysep : IsRelSep N y)
    (hφ : Continuous φ) (h : IsInterpolatingSeq φ ∞ Λ) {U : Cn n → ℝ≥0∞} (hU : amalgamNorm U < ∞)
    {f : P → Cn n → ℂ} (hfd : ∀ p, Differentiable ℂ (f p)) (hf0 : ∀ p, ∀ a ∈ Λ, f p a = 0)
    (hfq : ∀ p, f p (y p) * (Real.exp (-φ (y p)) : ℂ) = 1)
    (hfU : ∀ p z, ENNReal.ofReal (‖f p z‖ * Real.exp (-φ z)) ≤ U (z - y p))
    (hsmall : open scoped Classical in ∀ p' : P,
      ∑' p : P, ‖if p = p' then 0 else f p (y p') * (Real.exp (-φ (y p')) : ℂ)‖ₑ ≤ 2⁻¹) :
    IsInterpolatingSeq φ ∞ (Λ ∪ range y) := by
  classical
  obtain ⟨Ct, hCt⟩ := exists_tsum_le (Cn n)
  set Θ : Cn n → ℝ≥0∞ := fun x ↦ U (-x) with hΘdef
  have hΘ : amalgamNorm Θ < ∞ := by rwa [amalgamNorm_comp_neg]
  intro a ha
  -- the matrix of the values of the peak functions
  set e : Cn n → ℂ := fun z ↦ (Real.exp (-φ z) : ℂ) with he
  set K : P → P → ℂ := fun p' p ↦ if p = p' then 0 else f p (y p') * e (y p') with hK
  have hrow : ∀ p' : P, ∑' p : P, ‖K p' p‖ₑ ≤ 2⁻¹ := hsmall
  set B : ℝ≥0∞ := Ct * N * amalgamNorm Θ 
  have hMbound : ∀ z, ∑' p : P, U (z - y p) ≤ B := by
    intro z
    have := hCt Θ N y hysep z
    simpa only [hΘdef, neg_sub] using this
  have hBtop : B ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top N)) hΘ).ne
  -- interpolation on `Λ`
  have haΛ : seqNorm φ ∞ Λ a < ∞ := by
    refine lt_of_le_of_lt ?_ ha
    simp only [seqNorm, ite_true]
    exact biSup_mono fun x hx ↦ Or.inl hx
  obtain ⟨g, hg, hga⟩ := h a haΛ
  obtain ⟨Sg, _, hSg⟩ := exists_le_of_memFock_top hg
  obtain ⟨Sa, _, hSa⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ p : P, ‖a (y p)‖ * Real.exp (-φ (y p)) ≤ S := by
    refine ⟨(seqNorm φ ∞ (Λ ∪ range y) a).toReal, ENNReal.toReal_nonneg, fun p ↦ ?_⟩
    refine (ENNReal.ofReal_le_iff_le_toReal ha.ne).1 ?_
    simp only [seqNorm, ite_true]
    exact le_iSup₂ (f := fun s (_ : s ∈ Λ ∪ range y) ↦ ENNReal.ofReal (‖a s‖ * Real.exp (-φ s)))
      (y p) (Or.inr (mem_range_self p))
  have hne : ∀ z, ‖e z‖ = Real.exp (-φ z) := fun z ↦ by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  set b : P → ℂ := fun p ↦ (a (y p) - g (y p)) * e (y p) with hb
  have hbb : ∀ p : P, ‖b p‖ ≤ Sa + Sg := by
    intro p
    rw [hb]
    simp only [sub_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hne]
    exact add_le_add (hSa p) (hSg _)
  obtain ⟨β, hsumK, hfix⟩ := exists_lp_infty_add_tsum_eq hrow hbb
  -- the solution
  have hβn : ∀ p, ‖β p‖ ≤ (‖β‖₊ : ℝ) := fun p ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero β p
  obtain ⟨_, hsd, hsb⟩ := exists_tsum_envelope (y := y) (N := N) hysep hφ hβn
    (fun p : P ↦ hfd p) hU (fun p z ↦ hfU p z)
  set F : Cn n → ℂ := fun z ↦ g z + ∑' p : P, β p * f p z with hF
  have hFd : Differentiable ℂ F := hg.1.add hsd
  have hFm : MemFock φ ∞ F := by
    refine (memFock_top_of_le hFd (S := Sg + ‖β‖ * B.toReal) fun z ↦ ?_).1
    have h1 : ‖∑' p : P, β p * f p z‖ * Real.exp (-φ z) ≤ ‖β‖ * B.toReal := by
      have h2 : ∑' p : P, ‖β p‖ₑ * U (z - y p) ≤ ‖β‖ₑ * B := by
        refine (tsum_le_tsum fun p ↦ mul_le_mul' ?_ le_rfl).trans
          (ENNReal.tsum_mul_left.le.trans (mul_le_mul' le_rfl (hMbound z)))
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero β p)
      have h3 := (hsb z).trans h2
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hBtop, ← ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      exact h3
    calc ‖F z‖ * Real.exp (-φ z)
        ≤ (‖g z‖ + ‖∑' p : P, β p * f p z‖) * Real.exp (-φ z) :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
      _ = ‖g z‖ * Real.exp (-φ z) + ‖∑' p : P, β p * f p z‖ * Real.exp (-φ z) := add_mul _ _ _
      _ ≤ _ := add_le_add (hSg z) h1
  refine ⟨F, hFm, fun s hs ↦ ?_⟩
  rcases hs with hs | ⟨p', rfl⟩
  · have : ∑' p : P, β p * f p s = 0 := by simp [hf0 _ s hs]
    rw [hF]
    simp only [this, add_zero, hga s hs]
  · have he0 : e (y p') ≠ 0 := by
      rw [he]
      exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h1 : (∑' p : P, β p * f p (y p')) * e (y p') = b p' := by
      rw [← hfix p', ← tsum_mul_right]
      have h2 : ∀ p : P, β p * f p (y p') * e (y p') =
          (if p = p' then β p' else 0) + K p' p * β p := by
        intro p
        by_cases hpp : p = p'
        · subst hpp
          simp only [hK, ite_true, zero_mul, add_zero]
          rw [mul_assoc, he, hfq, mul_one]
        · simp only [hK, ite_eq_right hpp, zero_add]
          ring
      rw [tsum_congr h2, Summable.tsum_add _ (hsumK p'), tsum_ite_eq]
      exact (hasSum_ite_eq p' (β p')).summable
    have h3 : (∑' x : P, β x * f x (y p')) = a (y p') - g (y p') :=
      mul_right_cancel₀ he0 h1
    rw [hF]
    simp only [h3]
    ring

end SD
