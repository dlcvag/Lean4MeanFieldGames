/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Local bounds and the variation functional for the Riesz representation theorem

Auxiliary results for `LocalVectorRiesz`: a linear functional `L` on `C_c(X, ℝᵐ)` that is
bounded on each compact set has `|L g| ≤ C_K ‖g‖` for `g` supported in `K`. Evans–Gariepy,
revised edition, Theorem 1.38, proof Steps 4 and 5, printed pp. 60–61.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

section Bound

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Local bound for a functional bounded on unit fields supported in a compact set. -/
theorem local_bound (L : C_c(X, EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ)
    (hL : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(X, EuclideanSpace ℝ (Fin m)),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : X → EuclideanSpace ℝ (Fin m)) ⊆ K → L f ≤ C)
    {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C_c(X, EuclideanSpace ℝ (Fin m))) (M : ℝ), 0 ≤ M →
      (∀ x, ‖g x‖ ≤ M) → tsupport (g : X → EuclideanSpace ℝ (Fin m)) ⊆ K → |L g| ≤ C * M := by
  obtain ⟨C, hC⟩ := hL K hK
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have key : ∀ (g : C_c(X, EuclideanSpace ℝ (Fin m))) (M : ℝ), 0 < M →
      (∀ x, ‖g x‖ ≤ M) → tsupport (g : X → EuclideanSpace ℝ (Fin m)) ⊆ K →
      L g ≤ max C 0 * M := by
    intro g M hM hg hK'
    have h1 : L (M⁻¹ • g) ≤ C := by
      apply hC
      · intro x
        simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, norm_smul,
          norm_inv, Real.norm_eq_abs, abs_of_pos hM]
        rw [inv_mul_le_iff₀ hM]; simpa using hg x
      · refine (closure_mono ?_).trans hK'
        intro x hx
        simp only [Function.mem_support, CompactlySupportedContinuousMap.coe_smul] at hx ⊢
        intro h; apply hx; simp [h]
    rw [map_smul, smul_eq_mul] at h1
    have : L g ≤ M * C := by
      have := mul_le_mul_of_nonneg_left h1 hM.le
      rwa [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at this
    calc L g ≤ M * C := this
      _ ≤ M * max C 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hM.le
      _ = max C 0 * M := mul_comm _ _
  intro g M hM hg hK'
  rcases hM.eq_or_lt with h0 | hpos
  · have : g = 0 := by
      apply DFunLike.ext
      intro x
      have := hg x
      rw [← h0] at this
      simpa using this
    simp [this, ← h0]
  · rw [abs_le]
    constructor
    · have := key (-g) M hpos (by simpa using hg) (by simpa using hK')
      rw [map_neg] at this; linarith
    · exact key g M hpos hg hK'

end Bound

end AnalysisBase.FunctionalAnalysis
