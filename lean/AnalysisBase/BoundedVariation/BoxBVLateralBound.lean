/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVTraces
import AnalysisBase.BoundedVariation.BoxBVLinear

/-!
# The `L¹` bound of the lateral trace of a `HasBoxBV` function

For a nondegenerate box there is a constant `K` such that every `HasBoxBV` function, with spatial
gradient `g`, has lateral witness bounded in `L¹` by `K` times the `L¹` norms of `u` and `g`
(`HasBoxBV.lateral_L1_le`): the trace inequality `W^{1,1}(Ω) → L¹(∂Ω)` of the slices, in the form
of `L¹(0,T; W^{1,1}(Ω)) → L¹((0,T) × ∂Ω)`. Since the class is linear (`HasBoxBV.sub`), the traces
of two `HasBoxBV` functions with the same gradient data converge in `L¹` as soon as the functions
and the gradients do (`HasBoxBV.lateral_L1_sub_le`). This is the passage "`u^n → u` in
`L¹(W^{1,1})` gives the convergence of the traces" of the paper (2208 and `eq:convJ`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.BoxSobolev
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section LateralBound

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}
  {u : ℝ × (Fin (n + 1) → ℝ) → ℝ}
  {g : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {τ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))}
  {u0 uEnd : (Fin (n + 1) → ℝ) → ℝ} {uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ}

/-- **The `L¹` trace inequality for `HasBoxBV`.** -/
theorem HasBoxBV.lateral_L1_le (hlt : ∀ i, a i < b i)
    (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    ∫ z, |uLat z| ∂(boxLateralMeasure a b T) ≤
      (lateralConst a b 1).toReal *
        ((∫ z, |u z| ∂(boxCylinderMeasure a b T)) +
          ∑ i, ∫ z, |g z i| ∂(boxCylinderMeasure a b T)) := by
  obtain ⟨w, hwu, hwg, hwl⟩ := h.uLat_ae_eq_cylTrace_one hlt
  have hK := norm_cylTrace_le hlt T ENNReal.one_ne_top w
  have e1 : ∫ z, |uLat z| ∂(boxLateralMeasure a b T) =
      ‖cylTrace hlt T ENNReal.one_ne_top w‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hwl] with z hz
    rw [hz, Real.norm_eq_abs]
  have e2 : ‖cylValue w‖ = ∫ z, |u z| ∂(boxCylinderMeasure a b T) := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hwu] with z hz
    rw [hz, Real.norm_eq_abs]
  have e3 : ∀ i, ‖cylGradient i w‖ = ∫ z, |g z i| ∂(boxCylinderMeasure a b T) := by
    intro i
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hwg i] with z hz
    rw [hz, Real.norm_eq_abs]
  have hnn : 0 ≤ (∫ z, |u z| ∂(boxCylinderMeasure a b T)) +
      ∑ i, ∫ z, |g z i| ∂(boxCylinderMeasure a b T) :=
    add_nonneg (integral_nonneg fun z => abs_nonneg _)
      (Finset.sum_nonneg fun i _ => integral_nonneg fun z => abs_nonneg _)
  have hw : ‖w‖ ≤ (∫ z, |u z| ∂(boxCylinderMeasure a b T)) +
      ∑ i, ∫ z, |g z i| ∂(boxCylinderMeasure a b T) := by
    rw [norm_cylW1p_le_iff w hnn]
    refine ⟨?_, fun i => ?_⟩
    · rw [e2]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        integral_nonneg fun z => abs_nonneg _)
    · rw [e3 i]
      refine le_add_of_nonneg_of_le (integral_nonneg fun z => abs_nonneg _) ?_
      exact Finset.single_le_sum (f := fun i => ∫ z, |g z i| ∂(boxCylinderMeasure a b T))
        (fun i _ => integral_nonneg fun z => abs_nonneg _) (Finset.mem_univ i)
  rw [e1]
  exact hK.trans (mul_le_mul_of_nonneg_left hw ENNReal.toReal_nonneg)

/-- **Convergence of the lateral traces.** For two `HasBoxBV` functions, the `L¹` distance of the
lateral traces is bounded by `K` times the `L¹` distances of the functions and of the gradients. -/
theorem HasBoxBV.lateral_L1_sub_le (hlt : ∀ i, a i < b i)
    {v : ℝ × (Fin (n + 1) → ℝ) → ℝ} {k : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {σ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))} {v0 vEnd : (Fin (n + 1) → ℝ) → ℝ}
    {vLat : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (h₁ : HasBoxBV a b T u g τ u0 uEnd uLat) (h₂ : HasBoxBV a b T v k σ v0 vEnd vLat) :
    ∫ z, |uLat z - vLat z| ∂(boxLateralMeasure a b T) ≤
      (lateralConst a b 1).toReal *
        ((∫ z, |u z - v z| ∂(boxCylinderMeasure a b T)) +
          ∑ i, ∫ z, |g z i - k z i| ∂(boxCylinderMeasure a b T)) :=
  HasBoxBV.lateral_L1_le hlt (h₁.sub (fun i => (hlt i).le) h₂)

end LateralBound

end

end AnalysisBase.BoundedVariation
