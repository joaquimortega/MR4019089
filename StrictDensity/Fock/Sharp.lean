/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StrictDensity.Fock.WeakLimits
public import StrictDensity.Abstract.Fekete

/-!
# Sharpness of the density conditions

Theorem 1.1: sets which are almost sampling and interpolating, from weak limits of Fekete points.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace SD

open FH

variable {n : ℕ}

variable {m M : ℝ} {φ : Cn n → ℝ}

/-- **Theorem 1.1**, first part, for all exponents. -/
theorem exists_interpolating_and_sampling (hφ : IsWeight m M φ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∃ Λ : Set (Cn n), IsSeparated Λ ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
      IsInterpolatingSeq (fun z ↦ (1 + ε) * φ z) p Λ ∧
        IsSamplingSeq (fun z ↦ (1 - ε) * φ z) p Λ := by
  sorry

/-- **Theorem 1.1**, second part. -/
theorem iInf_upperDensity_eq_one [NeZero n] (hφ : IsWeight m M φ) :
    ⨅ (Λ : Set (Cn n)) (_ : IsSamplingSeq φ 2 Λ), upperDensity φ Λ = 1 := by
  sorry

/-- **Theorem 1.1**, second part. -/
theorem iSup_lowerDensity_eq_one [NeZero n] (hφ : IsWeight m M φ) :
    ⨆ (Λ : Set (Cn n)) (_ : IsInterpolatingSeq φ 2 Λ), lowerDensity φ Λ = 1 := by
  sorry

end SD
