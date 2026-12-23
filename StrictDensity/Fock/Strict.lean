/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.Strict.Peak
public import StrictDensity.Fock.Strict.Gluing
public import StrictDensity.Fock.Strict.Riesz

/-!
# Strict density inequalities

Theorem 1.2 and Corollary 1.3. The proof in the paper dilates the set, which is not justified for
weights that are not homogeneous. Here the set does not move: sampling and interpolation are
stable under dilations of the *weight*, which allows one to remove a relatively dense set of points
from a sampling set, and to add one to an interpolating set.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ} {Λ : Set (Cn n)}

/-! ## Stability under dilations of the weight -/

/-- Sampling is stable under small dilations of the weight. -/
theorem eventually_isSamplingSeq_const_mul (hφ : IsWeight m M φ) (h : IsSamplingSeq φ ∞ Λ) :
    ∀ᶠ t : ℝ in 𝓝 1, IsSamplingSeq (fun z ↦ t * φ z) ∞ Λ := by
  by_contra hcon
  obtain ⟨t, ht, hP⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually
    (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨k, ζ, H, ψ, Γ, hk, hH, hψ, hlim, hconv, hnu⟩ :=
    exists_limit_not_uniqueness (φ := fun j z ↦ t j * φ z) (Λ := fun _ ↦ Λ)
      (fun j ↦ isWeight_const_mul_of_mem hφ (hP j).2) (fun j ↦ (hP j).1)
  refine hnu ((isSamplingSeq_iff_forall_isWeakLimit hφ le_top fun h ↦ absurd rfl h).1 h ψ Γ
    ⟨ζ, fun j z ↦ (((t (k j))⁻¹ : ℝ) : ℂ) * H j z, fun j ↦ (hH j).const_mul _, ?_, hconv⟩)
  have hs : Tendsto (fun j ↦ (t (k j))⁻¹) atTop (𝓝 1) := by
    simpa using (ht.comp hk.tendsto_atTop).inv₀ one_ne_zero
  have h1 := tendstoLocallyUniformly_const_mul hψ.continuous hlim hs
  have e : (fun j z ↦ (t (k j))⁻¹ * (t (k j) * φ (z - ζ j) + (H j z).re)) =
      fun j z ↦ φ (z - ζ j) + ((((t (k j))⁻¹ : ℝ) : ℂ) * H j z).re := by
    funext j z
    have : t (k j) ≠ 0 := (lt_of_lt_of_le (by norm_num) (hP (k j)).2.1).ne'
    rw [Complex.re_ofReal_mul, mul_add, inv_mul_cancel_left₀ this]
  rw [e] at h1
  simpa only [one_mul] using h1

/-- Interpolation is stable under small dilations of the weight. -/
theorem eventually_isInterpolatingSeq_const_mul (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ ∞ Λ) :
    ∀ᶠ t : ℝ in 𝓝 1, IsInterpolatingSeq (fun z ↦ t * φ z) ∞ Λ := by
  by_contra hcon
  obtain ⟨t, ht, hP⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually
    (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
  have hw : ∀ j, IsWeight (m / 2) (2 * max M 0) fun z ↦ t j * φ z :=
    fun j ↦ isWeight_const_mul_of_mem hφ (hP j).2
  have hsep : IsSeparated Λ := isSeparated_of_isInterpolatingSeq hφ le_top h
  obtain ⟨δ, hδ, hsepδ⟩ := id hsep
  have hc : ∀ j : ℕ, ∃ c : Λ → ℂ, lpNorm ∞ c = 1 ∧
      ∀ z ∈ Λ, ‖∑' a : Λ, c a * normKernel (fun z ↦ t j * φ z) z a‖ ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    by_contra hno
    refine (hP j).1 (isInterpolatingSeq_of_boundedBelow (hw j) hsep
      (ε := 1 / ((j : ℝ) + 1)) (by positivity) fun c hc ↦ ?_)
    by_contra! hlt
    exact hno ⟨c, hc, fun z hz ↦ (hlt z hz).le⟩
  choose c hc1 hc2 using hc
  obtain ⟨k, a, H, ψ, Γ, c', hk, -, hH, hψ, hlim, hconv, -, hc', hc'0, h0, -⟩ :=
    exists_limit_dependent hw (Λ := fun _ ↦ Λ) hδ (fun _ ↦ hsepδ) hc1
      (ε := fun j ↦ 1 / ((j : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat hc2
  have hweak : IsWeakLimit φ Λ ψ Γ := by
    refine ⟨fun j ↦ -a j, fun j z ↦ (((t (k j))⁻¹ : ℝ) : ℂ) * H j z,
      fun j ↦ (hH j).const_mul _, ?_, by simpa only [← sub_eq_add_neg] using hconv⟩
    have hs : Tendsto (fun j ↦ (t (k j))⁻¹) atTop (𝓝 1) := by
      simpa using (ht.comp hk.tendsto_atTop).inv₀ one_ne_zero
    have h1 := tendstoLocallyUniformly_const_mul hψ.continuous hlim hs
    have e : (fun j z ↦ (t (k j))⁻¹ * (t (k j) * φ (z + a j) + (H j z).re)) =
        fun j z ↦ φ (z - -a j) + ((((t (k j))⁻¹ : ℝ) : ℂ) * H j z).re := by
      funext j z
      have : t (k j) ≠ 0 := (lt_of_lt_of_le (by norm_num) (hP (k j)).2.1).ne'
      rw [Complex.re_ofReal_mul, mul_add, inv_mul_cancel_left₀ this, sub_neg_eq_add]
    rw [e] at h1
    simpa only [one_mul] using h1
  exact hc'0 (eq_zero_of_isInterpolatingSeq hψ (hweak.isInterpolatingSeq hφ le_top h) hc' h0)

/-- There is an entire function of linear growth that vanishes on a given set with at most one
point and whose zeros have dense complement. -/
private theorem exists_vanishing_dense_ne_zero [NeZero n] {S : Set (Cn n)} (hS : S.Subsingleton) :
    ∃ (q : Cn n → ℂ) (g : Cn n), Differentiable ℂ q ∧ (∀ z ∈ S, q z = 0) ∧
      (∀ z, ‖q z‖ ≤ ‖z - g‖ + 1) ∧ Dense {z | q z ≠ 0} := by
  let e₀ : Cn n := EuclideanSpace.single (0 : Fin n) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rcases S.eq_empty_or_nonempty with hemp | ⟨g, hg⟩
  · refine ⟨fun _ ↦ 1, 0, differentiable_const _, by simp [hemp], fun z ↦ ?_, ?_⟩
    · simp
    · simp
  · refine ⟨fun z ↦ z 0 - g 0, g, ?_, fun z hz ↦ ?_, fun z ↦ ?_, ?_⟩
    · exact (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin n)).differentiable.sub_const _
    · simp [hS hz hg]
    · exact (PiLp.norm_apply_le (z - g) 0).trans (le_add_of_nonneg_right zero_le_one)
    · rw [Metric.dense_iff]
      intro w r hr
      by_cases hw : w 0 - g 0 = 0
      · refine ⟨w + ((r / 2 : ℝ) : ℂ) • e₀, ?_, ?_⟩
        · rw [mem_ball, dist_self_add_left, norm_smul, he₀, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          linarith
        · have : (w + ((r / 2 : ℝ) : ℂ) • e₀) 0 - g 0 = ((r / 2 : ℝ) : ℂ) := by
            simp [e₀]
            linear_combination hw
          change (w + ((r / 2 : ℝ) : ℂ) • e₀) 0 - g 0 ≠ 0
          rw [this]
          exact Complex.ofReal_ne_zero.2 (by positivity)
      · exact ⟨w, mem_ball_self hr, hw⟩

/-- If `Γ` is a uniqueness set for `(1 + ε) ψ`, then every product `q f` of a function `q` of
linear growth and `f ∈ A^∞_ψ` that vanishes on `Γ` is zero: multiply by a kernel of `ε ψ`. -/
private theorem mul_eq_zero_of_isUniquenessSet {ψ : Cn n → ℝ} (hψ : IsWeight m M ψ) {ε : ℝ}
    (hε : 0 < ε) {Γ : Set (Cn n)} (huniq : IsUniquenessSet (fun z ↦ (1 + ε) * ψ z) Γ)
    {q f : Cn n → ℂ} {g : Cn n} (hq : Differentiable ℂ q) (hqg : ∀ z, ‖q z‖ ≤ ‖z - g‖ + 1)
    (hf : MemFock ψ ∞ f) (h0 : ∀ z ∈ Γ, q z * f z = 0) (w : Cn n) : q w * f w = 0 := by
  have w2 := IsWeight_const_mul hψ hε
  obtain ⟨c, C, hc, hC, hker⟩ := exists_kernel_bounds n (mul_pos hε hψ.pos) (ε * M)
  have hb := hker _ w2
  obtain ⟨S, hS, hfS⟩ := exists_le_of_memFock_top hf
  set F : Cn n → ℂ := fun z ↦ q z * f z * fockKernel (fun x ↦ ε * ψ x) z w with hF
  have hFd : Differentiable ℂ F := (hq.mul hf.1).mul (differentiable_fockKernel w2 w)
  have hFΓ : ∀ z ∈ Γ, F z = 0 := fun z hz ↦ by simp only [hF, h0 z hz, zero_mul]
  have hFm : MemFock (fun z ↦ (1 + ε) * ψ z) ∞ F := by
    refine (memFock_top_of_le hFd
      (S := (1 / c + ‖w - g‖ + 1) * S * C * Real.exp (ε * ψ w)) fun z ↦ ?_).1
    have hexp : Real.exp (-((1 + ε) * ψ z)) = Real.exp (-ψ z) *
        Real.exp (-(ε * ψ z) - ε * ψ w) * Real.exp (ε * ψ w) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h1 : ‖q z‖ * Real.exp (-c * ‖z - w‖) ≤ 1 / c + ‖w - g‖ + 1 := by
      have hle : Real.exp (-c * ‖z - w‖) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (z - w)])
      have h2 : ‖z - w‖ * Real.exp (-c * ‖z - w‖) ≤ 1 / c := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
          one_div_mul_eq_div, le_div_iff₀ hc]
        have := Real.add_one_le_exp (c * ‖z - w‖)
        linarith
      have h3 : ‖q z‖ ≤ ‖z - w‖ + (‖w - g‖ + 1) := by
        have := norm_sub_le_norm_sub_add_norm_sub z w g
        linarith [hqg z]
      calc ‖q z‖ * Real.exp (-c * ‖z - w‖)
          ≤ (‖z - w‖ + (‖w - g‖ + 1)) * Real.exp (-c * ‖z - w‖) := by gcongr
        _ = ‖z - w‖ * Real.exp (-c * ‖z - w‖) +
            (‖w - g‖ + 1) * Real.exp (-c * ‖z - w‖) := by ring
        _ ≤ 1 / c + (‖w - g‖ + 1) * 1 := by gcongr
        _ = 1 / c + ‖w - g‖ + 1 := by ring
    calc ‖F z‖ * Real.exp (-((1 + ε) * ψ z))
        = ‖q z‖ * (‖f z‖ * Real.exp (-ψ z)) *
            (‖fockKernel (fun x ↦ ε * ψ x) z w‖ * Real.exp (-(ε * ψ z) - ε * ψ w)) *
            Real.exp (ε * ψ w) := by
          rw [hF, hexp]; simp only [norm_mul]; ring
      _ ≤ ‖q z‖ * S * (C * Real.exp (-c * ‖z - w‖)) * Real.exp (ε * ψ w) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hb.2 z w) (by positivity)
            (by positivity)) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (hfS z) (norm_nonneg _)
      _ = (‖q z‖ * Real.exp (-c * ‖z - w‖)) * S * C * Real.exp (ε * ψ w) := by ring
      _ ≤ _ := by gcongr
  have hF0 : F w = 0 := congrFun (huniq F hFm hFΓ) w
  have hK : fockKernel (fun x ↦ ε * ψ x) w w ≠ 0 := by
    intro h0
    have := hb.1 w
    rw [h0] at this
    simp at this
    linarith
  exact (mul_eq_zero.1 hF0).resolve_right hK

/-- A sampling set remains sampling after removing a sufficiently sparse set of points. -/
theorem exists_isSamplingSeq_diff [NeZero n] (hφ : IsWeight m M φ)
    (hΛ : IsRelativelySeparated Λ) (h : IsSamplingSeq φ ∞ Λ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Λ' ⊆ Λ, (∀ a ∈ Λ', ∀ b ∈ Λ', a ≠ b → R ≤ dist a b) →
      IsSamplingSeq φ ∞ (Λ \ Λ') := by
  by_contra hcon
  push Not at hcon
  choose L _ hLsep hLns using fun j : ℕ ↦ hcon ((j : ℝ) + 1) (by positivity)
  obtain ⟨k, ζ, H, ψ, Γ', hk, hH, hψ, hlim, hconv, hnu⟩ :=
    exists_limit_not_uniqueness (φ := fun _ ↦ φ) (Λ := fun j ↦ Λ \ L j) (fun _ ↦ hφ) hLns
  obtain ⟨f, hf, hf0, hfne⟩ : ∃ f : Cn n → ℂ, MemFock ψ ∞ f ∧ (∀ z ∈ Γ', f z = 0) ∧ f ≠ 0 := by
    simpa only [IsUniquenessSet, not_forall, exists_prop] using hnu
  obtain ⟨l, Γ, hl, -, hΓ⟩ := exists_subseq_weakConv fun j ↦ (fun a ↦ a + ζ j) '' Λ
  obtain ⟨l', Γ'', hl', hcl, hΓ''⟩ :=
    exists_subseq_weakConv fun j ↦ (fun a ↦ a + ζ (l j)) '' L (k (l j))
  set σ : ℕ → ℕ := fun j ↦ l (l' j)
  have hσ : StrictMono σ := hl.comp hl'
  have hsing : Γ''.Subsingleton := by
    intro a ha b hb
    by_contra hab
    obtain ⟨J, hJ⟩ := exists_nat_ge (dist a b + 1)
    have hsh : StrictMono fun j : ℕ ↦ j + J := fun _ _ h ↦ Nat.add_lt_add_right h J
    have := (hΓ''.subseq hsh).le_dist (δ := J) (fun j x hx y hy hxy ↦ by
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      rw [dist_add_right]
      refine le_trans ?_ (hLsep _ x' hx' y' hy' fun e ↦ hxy (by rw [e]))
      have h1 : J ≤ k (σ (j + J)) :=
        le_trans (Nat.le_add_left J j) (le_trans (hσ.id_le _) (hk.id_le _))
      have h2 : (J : ℝ) ≤ (k (σ (j + J)) : ℝ) := by exact_mod_cast h1
      exact h2.trans (le_add_of_nonneg_right zero_le_one)) a ha b hb hab
    linarith
  have hsub : Γ ⊆ closure Γ' ∪ Γ'' := by
    intro g hg
    obtain ⟨x, hx, hxg⟩ := (hΓ.subseq hl').exists_tendsto hg
    by_cases hfr : ∃ᶠ j in atTop, x j ∈ (fun a ↦ a + ζ (σ j)) '' L (k (σ j))
    · exact Or.inr (hcl.closure_eq ▸ hΓ''.mem_closure hfr hxg)
    · refine Or.inl ((hconv.subseq hσ).mem_closure (Eventually.frequently ?_) hxg)
      filter_upwards [hx, not_frequently.1 hfr] with j hj hj'
      obtain ⟨a, ha, hax⟩ := hj
      exact ⟨a, ⟨ha, fun haL ↦ hj' ⟨a, haL, hax⟩⟩, hax⟩
  have hweak : IsWeakLimit φ Λ ψ Γ :=
    ⟨fun j ↦ ζ (σ j), fun j ↦ H (σ j), fun j ↦ hH _,
      tendstoLocallyUniformly_subseq hlim hσ.tendsto_atTop, hΓ.subseq hl'⟩
  -- a function that vanishes on the exceptional point and is nonzero on a dense set
  obtain ⟨q, g, hq, hq0, hqg, hqd⟩ := exists_vanishing_dense_ne_zero hsing
  -- `Γ` is a uniqueness set for a slightly larger weight
  obtain ⟨ε, hε, hsε⟩ : ∃ ε : ℝ, 0 < ε ∧ IsSamplingSeq (fun z ↦ (1 + ε) * φ z) ∞ Λ := by
    obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1
      (eventually_isSamplingSeq_const_mul hφ h)
    refine ⟨η / 2, half_pos hη, h' ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  have w1 := IsWeight_const_mul hφ (t := 1 + ε) (by positivity)
  have hweak' : IsWeakLimit (fun z ↦ (1 + ε) * φ z) Λ (fun z ↦ (1 + ε) * ψ z) Γ := by
    obtain ⟨ζ', H', hH', hlim', hconv'⟩ := hweak
    refine ⟨ζ', fun j z ↦ ((1 + ε : ℝ) : ℂ) * H' j z, fun j ↦ (hH' j).const_mul _, ?_, hconv'⟩
    have h1 := tendstoLocallyUniformly_const_mul hψ.continuous hlim'
      (tendsto_const_nhds (x := 1 + ε))
    have e : (fun j z ↦ (1 + ε) * (φ (z - ζ' j) + (H' j z).re)) =
        fun j z ↦ (1 + ε) * φ (z - ζ' j) + (((1 + ε : ℝ) : ℂ) * H' j z).re := by
      funext j z
      rw [Complex.re_ofReal_mul, mul_add]
    rwa [e] at h1
  have huniq : IsUniquenessSet (fun z ↦ (1 + ε) * ψ z) Γ :=
    (isSamplingSeq_iff_forall_isWeakLimit w1 le_top fun _ ↦ hΛ).1 hsε _ _ hweak'
  have hqfΓ : ∀ z ∈ Γ, q z * f z = 0 := by
    intro z hz
    rcases hsub hz with h1 | h1
    · have : f z = 0 := closure_minimal (fun x hx ↦ hf0 x hx)
        (isClosed_singleton.preimage hf.1.continuous) h1
      rw [this, mul_zero]
    · rw [hq0 z h1, zero_mul]
  have key := mul_eq_zero_of_isUniquenessSet hψ hε huniq hq hqg hf hqfΓ
  refine hfne (Continuous.ext_on hqd hf.1.continuous continuous_const fun w hw ↦ ?_)
  exact (mul_eq_zero.1 (key w)).resolve_left hw

/-! ## Adding points to an interpolating set -/

/-- Near every point of `ℂⁿ` there is a point `q` and a function that vanishes on the
interpolating set `Λ`, equals `e^{φ(q)}` at `q` and has an envelope centred at `q`, with constants
that do not depend on the point. -/
theorem exists_peak_functions [NeZero n] (hφ : IsWeight m M φ) (h : IsInterpolatingSeq φ ∞ Λ) :
    ∃ (ρ : ℝ) (U : Cn n → ℝ≥0∞), 0 ≤ ρ ∧ amalgamNorm U < ∞ ∧
      ∀ p : Cn n, ∃ (q : Cn n) (f : Cn n → ℂ), ‖q - p‖ ≤ ρ + 1 ∧ Differentiable ℂ f ∧
        (∀ a ∈ Λ, f a = 0) ∧ f q * (Real.exp (-φ q) : ℂ) = 1 ∧
        ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ U (z - q) := by
  obtain ⟨ε, hε, hε1, h₁⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      IsInterpolatingSeq (fun z ↦ (1 - ε) * φ z) ∞ Λ := by
    obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1
      (eventually_isInterpolatingSeq_const_mul hφ h)
    have h0 : 0 < min (η / 2) (1 / 2) := lt_min (half_pos hη) (by norm_num)
    refine ⟨min (η / 2) (1 / 2), h0, (min_le_right _ _).trans_lt (by norm_num), h' ?_⟩
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos h0]
    exact (min_le_left _ _).trans_lt (half_lt_self hη)
  obtain ⟨ρ, U₂, hρ0, hU₂, hfar⟩ := exists_peak_far hφ h
  obtain ⟨U₁, hU₁, hnear⟩ := exists_peak_near hφ hε hε1 h₁ ρ
  refine ⟨ρ, fun x ↦ U₁ x + U₂ x, hρ0,
    (amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hU₁, hU₂⟩), fun p ↦ ?_⟩
  by_cases hcase : ∃ a ∈ Λ, ‖a - p‖ ≤ ρ
  · obtain ⟨q, f, hq, hfd, hf0, hfq, hfU⟩ := hnear p hcase
    exact ⟨q, f, hq, hfd, hf0, hfq, fun z ↦ (hfU z).trans le_self_add⟩
  · push Not at hcase
    obtain ⟨f, hfd, hf0, hfq, hfU⟩ := hfar p hcase
    refine ⟨p, f, ?_, hfd, hf0, hfq, fun z ↦ (hfU z).trans le_add_self⟩
    rw [sub_self, norm_zero]
    linarith

/-- An interpolating set remains interpolating after adding a suitable relatively dense set. -/
theorem exists_isInterpolatingSeq_union [NeZero n] (hφ : IsWeight m M φ)
    (h : IsInterpolatingSeq φ ∞ Λ) :
    ∃ Λ' : Set (Cn n), Disjoint Λ Λ' ∧ IsRelativelyDense Λ' ∧ IsInterpolatingSeq φ ∞ (Λ ∪ Λ') := by
  classical
  obtain ⟨ρ, U, hρ, hU, hpk⟩ := exists_peak_functions hφ h
  choose q f hqp hfd hf0 hfq hfU using hpk
  obtain ⟨N, hN⟩ := exists_encard_le_of_le_dist (E := Cn n) one_pos
  obtain ⟨Ci, hCi⟩ := exists_tsum_indicator_le (Cn n)
  set Θ : Cn n → ℝ≥0∞ := fun x ↦ U (-x) with hΘdef
  have hΘ : amalgamNorm Θ < ∞ := by rwa [amalgamNorm_comp_neg]
  -- the tail of the envelope is small
  obtain ⟨R, hR⟩ : ∃ R : ℝ,
      (Ci : ℝ≥0∞) * N * ∫⁻ x in {x : Cn n | R ≤ ‖x‖}, sup1 Θ x ≤ 2⁻¹ := by
    have h1 := ENNReal.Tendsto.const_mul (a := (Ci : ℝ≥0∞) * N) (tendsto_setLIntegral_sup1_tail hΘ)
      (Or.inr (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top N)).ne)
    rw [mul_zero] at h1
    obtain ⟨R, hR⟩ := (h1.eventually_le_const (by norm_num : (0 : ℝ≥0∞) < 2⁻¹)).exists
    refine ⟨R + 1, le_trans (mul_le_mul' le_rfl (lintegral_mono_set fun x hx ↦ ?_)) hR⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact lt_of_lt_of_le (lt_add_one R) hx
  set T : ℝ := max R 0 + 2 * ρ + 3 
  have hT0 : 0 < T := by positivity
  obtain ⟨P, -, hPsep, hPnet⟩ := exists_separated_net (univ : Set (Cn n)) hT0
  have hfar : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → T - 2 * ρ - 2 ≤ ‖q p - q p'‖ := by
    intro p hp p' hp' hne
    have h1 := hPsep p hp p' hp' hne
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub p (q p) p'
    have h3 := norm_sub_le_norm_sub_add_norm_sub (q p) (q p') p'
    rw [norm_sub_rev p (q p)] at h2
    linarith [hqp p, hqp p']
  have hfar1 : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 ≤ ‖q p - q p'‖ := by
    intro p hp p' hp' hne
    have := hfar p hp p' hp' hne
    have := le_max_right R 0
    linarith
  set y : P → Cn n := fun p ↦ q p with hy
  have hysep : IsRelSep N y := by
    have hinj : Function.Injective y := by
      intro a b hab
      by_contra hne
      have h1 := hfar1 a a.property b b.property fun e ↦ hne (Subtype.ext e)
      have h2 : q a = q b := hab
      rw [h2, sub_self, norm_zero] at h1
      linarith
    intro z
    refine (encard_le_encard_of_injOn (t := range y ∩ ball z 1) (f := y)
      (fun a ha ↦ ⟨mem_range_self a, ha⟩) hinj.injOn).trans (hN _ (fun a ha b hb hab ↦ ?_) z)
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    rw [dist_eq_norm]
    exact hfar1 a' a'.property b' b'.property fun e ↦ hab (by rw [Subtype.ext e])
  -- `Λ'`
  have hdisj : ∀ p, q p ∉ Λ := by
    intro p hp
    have := hfq p
    rw [hf0 p _ hp, zero_mul] at this
    exact zero_ne_one this
  have hrange : range y = q '' P := by
    rw [image_eq_range]
  have hsmall : ∀ p' : P, ∑' p : P,
      ‖if p = p' then 0 else f p (y p') * (Real.exp (-φ (y p')) : ℂ)‖ₑ ≤ 2⁻¹ := by
    intro p'
    set S : Set (Cn n) := {x | T - 2 * ρ - 2 ≤ ‖x‖}
    have h1 : ∀ p : P, ‖if p = p' then 0 else f p (y p') * (Real.exp (-φ (y p')) : ℂ)‖ₑ ≤
        S.indicator Θ (y p - y p') := by
      intro p
      by_cases hpp : p = p'
      · simp [hpp]
      have hmem : y p - y p' ∈ S :=
        hfar p p.property p' p'.property fun h ↦ hpp (Subtype.ext h)
      rw [indicator_of_mem hmem, ite_eq_right hpp]
      simp only [hΘdef, neg_sub, hy]
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hfU p (q p')
    refine (tsum_le_tsum h1).trans ((hCi Θ N y hysep S (y p')).trans (le_trans ?_ hR))
    refine mul_le_mul' le_rfl (lintegral_mono_set fun x hx ↦ ?_)
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
    have h2 := norm_le_norm_add_norm_sub' z x
    rw [← dist_eq_norm, dist_comm] at h2
    change T - 2 * ρ - 2 ≤ ‖z‖ at hz
    change R ≤ ‖x‖
    have := le_max_left R 0
    linarith
  refine ⟨q '' P, ?_, ?_, ?_⟩
  · rw [Set.disjoint_right]
    rintro _ ⟨p, -, rfl⟩
    exact hdisj p
  · refine ⟨T + ρ + 1, by positivity, fun x ↦ ?_⟩
    obtain ⟨p, hp, hxp⟩ := hPnet x (mem_univ x)
    refine ⟨q p, mem_image_of_mem q hp, ?_⟩
    have h1 := hqp p
    rw [← dist_eq_norm, dist_comm] at h1
    linarith [dist_triangle x p (q p)]
  rw [← hrange]
  exact isInterpolatingSeq_union_of_peaks hysep hφ.continuous h hU (fun p : P ↦ hfd p)
    (fun p : P ↦ hf0 p) (fun p : P ↦ hfq p) (fun p z ↦ hfU p z) (fun p' ↦ by convert hsmall p')

/-- A relatively dense set of new points increases both densities. -/
theorem exists_add_le_density [NeZero n] (hφ : IsWeight m M φ) {Λ' : Set (Cn n)}
    (hd : Disjoint Λ Λ') (hΛ' : IsRelativelyDense Λ') :
    ∃ c : ℝ≥0, 0 < c ∧ lowerDensity φ Λ + c ≤ lowerDensity φ (Λ ∪ Λ') ∧
      upperDensity φ Λ + c ≤ upperDensity φ (Λ ∪ Λ') := by
  obtain ⟨R, hR, hdense⟩ := hΛ'
  obtain ⟨c₀, C₀, hc₀, hmass⟩ := exists_bergmanMass_bounds n hφ.pos M
  have hmφ := hmass φ hφ
  set d : ℕ := Module.finrank ℝ (Cn n)
  set V : ℝ≥0∞ := volume (ball (0 : Cn n) 1)
  have hvol : ∀ (z : Cn n) (r : ℝ), 0 < r → volume (ball z r) = ENNReal.ofReal (r ^ d) * V :=
    fun z r hr ↦ Measure.addHaar_ball_of_pos volume z hr
  set D : ℝ≥0∞ := C₀ * ENNReal.ofReal (2 ^ d) * volume (ball (0 : Cn n) R) with hD
  have hDt : D ≠ ∞ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    ENNReal.ofReal_lt_top) measure_ball_lt_top).ne
  -- every ball contains many points of `Λ'`
  have hcount : ∀ (z : Cn n) (r : ℝ), 2 * R ≤ r →
      bergmanMass φ z r ≤ D * ((Λ' ∩ ball z r).encard : ℝ≥0∞) := by
    intro z r hr
    have hr0 : 0 < r := by linarith
    have hcov : ball z (r / 2) ⊆ ⋃ a ∈ Λ' ∩ ball z r, ball a R := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := hdense x
      refine mem_iUnion₂.2 ⟨a, ⟨ha, ?_⟩, hxa⟩
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle a x z, dist_comm a x]
    have h1 : volume (ball z (r / 2)) ≤
        volume (ball (0 : Cn n) R) * ((Λ' ∩ ball z r).encard : ℝ≥0∞) := by
      by_cases hfin : (Λ' ∩ ball z r).Finite
      · refine (measure_mono hcov).trans ?_
        rw [show (⋃ a ∈ Λ' ∩ ball z r, ball a R) = ⋃ a ∈ hfin.toFinset, ball a R by simp]
        refine (measure_biUnion_finset_le _ _).trans_eq ?_
        rw [Finset.sum_congr rfl fun a _ ↦ Measure.addHaar_ball_center volume a R,
          Finset.sum_const, nsmul_eq_mul, hfin.encard_eq_coe_toFinset_card, mul_comm,
          ENat.toENNReal_coe]
      · rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top,
          ENNReal.mul_top (measure_ball_pos volume _ hR).ne']
        exact le_top
    have h2 : volume (ball z r) = ENNReal.ofReal (2 ^ d) * volume (ball z (r / 2)) := by
      rw [hvol z r hr0, hvol z (r / 2) (half_pos hr0), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_div_cancel₀ _ two_ne_zero]
    calc bergmanMass φ z r ≤ C₀ * volume (ball z r) := (hmφ z r).2
      _ ≤ C₀ * (ENNReal.ofReal (2 ^ d) * (volume (ball (0 : Cn n) R) *
            ((Λ' ∩ ball z r).encard : ℝ≥0∞))) := by
          rw [h2]; gcongr
      _ = D * ((Λ' ∩ ball z r).encard : ℝ≥0∞) := by rw [hD]; ring
  have hD0 : D ≠ 0 := by
    intro h0
    have h1 := hcount 0 (2 * R) le_rfl
    rw [h0, zero_mul, nonpos_iff_eq_zero] at h1
    have h2 := (hmφ 0 (2 * R)).1
    rw [h1, nonpos_iff_eq_zero, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact hc₀.ne' (ENNReal.coe_eq_zero.1 h2)
    · exact (measure_ball_pos volume (0 : Cn n) (by positivity : 0 < 2 * R)).ne' h2
  set c : ℝ≥0 := D⁻¹.toNNReal
  have hcD : (c : ℝ≥0∞) = D⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hD0)
  have hc0 : 0 < c := by
    rw [← ENNReal.coe_pos, hcD]
    exact ENNReal.inv_pos.2 hDt
  have hratio : ∀ (z : Cn n) (r : ℝ), 2 * R ≤ r →
      ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r + c ≤
        (((Λ ∪ Λ') ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r := by
    intro z r hr
    have hr0 : 0 < r := by linarith
    have hm0 : bergmanMass φ z r ≠ 0 := by
      refine (lt_of_lt_of_le ?_ (hmφ z r).1).ne'
      exact ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hc₀.ne') (measure_ball_pos volume z hr0).ne'
    have hmt : bergmanMass φ z r ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top).ne
        (hmφ z r).2
    rw [union_inter_distrib_right,
      encard_union_eq (hd.mono inter_subset_left inter_subset_left), ENat.toENNReal_add,
      ENNReal.add_div, hcD]
    refine add_le_add le_rfl ((ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmt)).2 ?_)
    refine (ENNReal.inv_mul_le_iff hD0 hDt).2 (hcount z r hr)
  refine ⟨c, hc0, ?_, ?_⟩
  · have h1 : lowerDensity φ Λ + c = liminf (fun r : ℝ ↦
        (⨅ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r) + c) atTop :=
      Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ ↦ x + c)
        (fun _ _ h ↦ add_le_add h le_rfl) _ (continuous_id.add continuous_const).continuousAt
    rw [h1]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (2 * R)] with r hr
    rw [ENNReal.iInf_add]
    exact iInf_mono fun z ↦ hratio z r hr
  · have h1 : upperDensity φ Λ + c = limsup (fun r : ℝ ↦
        (⨆ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r) + c) atTop :=
      Monotone.map_limsup_of_continuousAt (f := fun x : ℝ≥0∞ ↦ x + c)
        (fun _ _ h ↦ add_le_add h le_rfl) _ (continuous_id.add continuous_const).continuousAt
    rw [h1]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop (2 * R)] with r hr
    rw [ENNReal.iSup_add]
    exact iSup_mono fun z ↦ hratio z r hr

/-- **Theorem 1.2 (a).** -/
theorem one_lt_lowerDensity [NeZero n] (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsSamplingSeq φ p Λ) : 1 < lowerDensity φ Λ := by
  obtain ⟨Λ₀, hsub, hΛ₀, hs⟩ : ∃ Λ₀ ⊆ Λ, IsRelativelySeparated Λ₀ ∧ IsSamplingSeq φ ∞ Λ₀ := by
    by_cases hp' : p = ∞
    · subst hp'
      obtain ⟨Λ₀, hsub, hsep, hs⟩ := exists_separated_isSamplingSeq_subset hφ h
      exact ⟨Λ₀, hsub, hsep.isRelativelySeparated, hs⟩
    · have hΛ := isRelativelySeparated_of_isSamplingSeq hφ hp hp' h
      exact ⟨Λ, Subset.rfl, hΛ, isSamplingSeq_of_isSamplingSeq hφ hp le_top (fun _ ↦ hΛ) h⟩
  have hmono : lowerDensity φ Λ₀ ≤ lowerDensity φ Λ := by
    refine liminf_le_liminf (Eventually.of_forall fun r ↦ iInf_mono fun z ↦ ?_)
    exact ENNReal.div_le_div_right
      (ENat.toENNReal_le.2 (encard_le_encard (inter_subset_inter_left _ hsub))) _
  obtain ⟨R, hR, hdiff⟩ := exists_isSamplingSeq_diff hφ hΛ₀ hs
  obtain ⟨Λ', hΛ', hsep, hnet⟩ := exists_separated_net Λ₀ hR
  have hdense : IsRelativelyDense Λ' := by
    obtain ⟨R₀, hR₀, h₀⟩ := isRelativelyDense_of_isSamplingSeq hφ le_top hs
    refine ⟨R₀ + R, add_pos hR₀ hR, fun x ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := h₀ x
    obtain ⟨b, hb, hab⟩ := hnet a ha
    exact ⟨b, hb, (dist_triangle x a b).trans_lt (add_lt_add hxa hab)⟩
  have hrel : IsRelativelySeparated (Λ₀ \ Λ') := by
    obtain ⟨N, hN⟩ := hΛ₀
    exact ⟨N, fun x ↦ (encard_le_encard (inter_subset_inter_left _ sdiff_subset)).trans (hN x)⟩
  have h1 : 1 ≤ lowerDensity φ (Λ₀ \ Λ') :=
    one_le_lowerDensity hφ (isSamplingSeq_of_isSamplingSeq hφ le_top one_le_two (fun _ ↦ hrel)
      (hdiff Λ' hΛ' hsep))
  obtain ⟨c, hc, hlow, -⟩ := exists_add_le_density hφ (Λ := Λ₀ \ Λ') disjoint_sdiff_left hdense
  rw [sdiff_union_of_subset hΛ'] at hlow
  refine lt_of_lt_of_le ?_ (hlow.trans hmono)
  refine lt_of_lt_of_le ?_ (add_le_add h1 le_rfl)
  exact ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.coe_ne_zero.2 hc.ne')

/-- **Theorem 1.2 (b).** -/
theorem upperDensity_lt_one [NeZero n] (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsInterpolatingSeq φ p Λ) : upperDensity φ Λ < 1 := by
  obtain ⟨Λ', hd, hdense, hint⟩ := exists_isInterpolatingSeq_union hφ
    (isInterpolatingSeq_of_isInterpolatingSeq hφ hp le_top h)
  have h1 : upperDensity φ (Λ ∪ Λ') ≤ 1 := upperDensity_le_one hφ
    (isInterpolatingSeq_of_isInterpolatingSeq hφ le_top one_le_two hint)
  obtain ⟨c, hc, -, hup⟩ := exists_add_le_density hφ hd hdense
  have h2 := hup.trans h1
  have h3 : upperDensity φ Λ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans h2)
  exact (ENNReal.lt_add_right h3 (ENNReal.coe_ne_zero.2 hc.ne')).trans_le h2

/-- **Corollary 1.3**, first part. -/
theorem not_isSamplingSeq_and_isInterpolatingSeq [NeZero n] (hφ : IsWeight m M φ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) : ¬ (IsSamplingSeq φ p Λ ∧ IsInterpolatingSeq φ q Λ) := by
  rintro ⟨hs, hi⟩
  have h1 := one_lt_lowerDensity hφ hp hs
  have h2 := upperDensity_lt_one hφ hq hi
  have h3 : lowerDensity φ Λ ≤ upperDensity φ Λ :=
    (liminf_le_liminf (Eventually.of_forall fun r ↦
      (iInf_le_iSup : (⨅ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r) ≤
        ⨆ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) / bergmanMass φ z r))).trans liminf_le_limsup
  exact lt_irrefl _ (h1.trans (h3.trans_lt h2))

/-- **Corollary 1.3**, second part. -/
theorem not_isRieszBasisOfKernels [NeZero n] (hφ : IsWeight m M φ) (a : Λ → ℂ) :
    ¬ IsRieszBasisOfKernels φ Λ a := by
  intro h
  obtain ⟨hs, hi⟩ := isSamplingSeq_and_isInterpolatingSeq_of_isRieszBasisOfKernels hφ h
  exact not_isSamplingSeq_and_isInterpolatingSeq hφ one_le_two one_le_two ⟨hs, hi⟩

end SD
