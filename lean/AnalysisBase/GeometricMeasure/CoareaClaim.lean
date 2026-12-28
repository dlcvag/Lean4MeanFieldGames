/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaTransport

/-!
# Claim 1 of Case 1 of the coarea formula: the linear algebra

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
proof of Theorem 3.10, Case 1, Claim #1 (pp. 135 to 136). If `Df = M ∘ C`, where `M = q ∘ S_k`
and `C = D(S_k⁻¹ ∘ h)` satisfies `t⁻¹ |v| ≤ |C v| ≤ t |v|`, then `t⁻ᵐ [[M]] ≤ [[Df]] ≤ tᵐ [[M]]`.

The book writes `Df = S ∘ O*`, `M = T ∘ P*` (polar decompositions) and compares the images
`(T⁻¹ S)(B(1)) ⊆ B(t)` and `(S⁻¹ T)(B(1)) ⊆ B(t)`, obtaining the exponent `n`. Here the same two
comparisons are made with the multiplicativity of `normDet` (`LinearMap.normDet_comp`) for
`[[M ∘ C]] = normDet (C* ∘ M*)`, applied to `C*` restricted to the range of `M*` (a space of
dimension at most `m`), and the bounds `normDet_le_pow_of_norm_le`, `pow_le_normDet_of_le_norm`.
This gives the exponent `m` (any exponent that tends to `0` as `t → 1` would do).
-/

set_option linter.unusedSectionVars false

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Module
open scoped ENNReal NNReal

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- If `‖v‖ ≤ t ‖C v‖` for all `v`, the adjoint satisfies the same bound. -/
theorem le_norm_adjoint {C : E →ₗ[ℝ] E} {t : ℝ≥0} (hC : ∀ v, ‖v‖ ≤ t * ‖C v‖) (w : E) :
    ‖w‖ ≤ t * ‖LinearMap.adjoint C w‖ := by
  have hinj : Function.Injective C := by
    intro u v h
    have := hC (u - v)
    rw [map_sub, h, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hinj w
  have h1 : ‖w‖ ^ 2 ≤ ‖LinearMap.adjoint C w‖ * (t * ‖w‖) := by
    rw [← real_inner_self_eq_norm_sq]
    calc inner ℝ w w = inner ℝ w (C u) := by rw [hu]
      _ = inner ℝ (LinearMap.adjoint C w) u := by rw [LinearMap.adjoint_inner_left]
      _ ≤ ‖LinearMap.adjoint C w‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ ‖LinearMap.adjoint C w‖ * (t * ‖w‖) := by
        gcongr
        calc ‖u‖ ≤ t * ‖C u‖ := hC u
          _ = t * ‖w‖ := by rw [hu]
  by_cases h0 : ‖w‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith [mul_pos hp hp]

/-- **Claim #1 of Case 1** (linear algebra). If `‖C v‖ ≤ t ‖v‖` and `‖v‖ ≤ t ‖C v‖`, with `t ≥ 1`,
then `[[M ∘ C]] ≤ tᵐ [[M]]` and `[[M]] ≤ tᵐ [[M ∘ C]]`, where `m = dim F`. -/
theorem jacGE_comp_bounds (M : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] E) {t : ℝ≥0} (ht : 1 ≤ t)
    (hC : ∀ v, ‖C v‖ ≤ t * ‖v‖) (hC' : ∀ v, ‖v‖ ≤ t * ‖C v‖) :
    jacGE (M ∘ₗ C) ≤ (t : ℝ) ^ finrank ℝ F * jacGE M ∧
      jacGE M ≤ (t : ℝ) ^ finrank ℝ F * jacGE (M ∘ₗ C) := by
  simp only [jacGE_eq_normDet_adjoint, LinearMap.adjoint_comp]
  set R := LinearMap.range (LinearMap.adjoint M) with hR
  rw [LinearMap.normDet_comp (LinearMap.adjoint M) (LinearMap.adjoint C)]
  set X := ((LinearMap.adjoint C).domRestrict R).normDet with hX
  set Y := (LinearMap.adjoint M).normDet with hY
  have hY0 : 0 ≤ Y := LinearMap.normDet_nonneg _
  have hr : finrank ℝ R ≤ finrank ℝ F := LinearMap.finrank_range_le _
  have ht0 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hup : X ≤ (t : ℝ) ^ finrank ℝ R :=
    normDet_le_pow_of_norm_le _ (fun w => by
      simpa using norm_adjoint_le hC (w : E))
  have hlo : ((t⁻¹ : ℝ≥0) : ℝ) ^ finrank ℝ R ≤ X :=
    pow_le_normDet_of_le_norm _ (inv_pos.2 ht0) (fun w => by
      have := le_norm_adjoint hC' (w : E)
      simp only [LinearMap.domRestrict_apply]
      rw [NNReal.coe_inv, inv_mul_le_iff₀ (by exact_mod_cast ht0)]
      simpa using this)
  have hpow : (t : ℝ) ^ finrank ℝ R ≤ (t : ℝ) ^ finrank ℝ F := pow_le_pow_right₀ ht1 hr
  have hX0 : 0 ≤ X := LinearMap.normDet_nonneg _
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht0
  have hinv : ((t⁻¹ : ℝ≥0) : ℝ) ^ finrank ℝ R * (t : ℝ) ^ finrank ℝ R = 1 := by
    rw [← mul_pow, NNReal.coe_inv, inv_mul_cancel₀ htpos.ne', one_pow]
  constructor
  · calc X * Y ≤ (t : ℝ) ^ finrank ℝ R * Y := by gcongr
      _ ≤ (t : ℝ) ^ finrank ℝ F * Y := by gcongr
  · calc Y = (((t⁻¹ : ℝ≥0) : ℝ) ^ finrank ℝ R * (t : ℝ) ^ finrank ℝ R) * Y := by rw [hinv, one_mul]
      _ ≤ (X * (t : ℝ) ^ finrank ℝ F) * Y := by gcongr
      _ = (t : ℝ) ^ finrank ℝ F * (X * Y) := by ring

end

end AnalysisBase.GeometricMeasure
