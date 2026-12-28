/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusLipschitz

/-!
# Poincaré–Wirtinger inequality on the torus at the endpoint `p = ∞`

For `u ∈ W^{1,∞}(𝕋^d)` the mean-zero part of the continuous Lipschitz representative of `u`
(`TorusLipschitz.exists_lipschitz_representative`) is bounded by `d * ∑ i, ‖∂ᵢ u‖_{L^∞}`.
The proof does not use density, which fails in `W^{1,∞}`: two points of the unit cell are at
Euclidean distance at most `d`, so the representative differs from any of its values by at most
`d * Lip`, and so from its mean.

* `torus_poincare_top`: the estimate, with the constant `d` of the finite-exponent case.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

/-- Two points of the unit cell `euclideanCell d` are at Euclidean distance at most `d`. -/
private theorem norm_sub_le_of_mem_euclideanCell {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ euclideanCell d) (hy : y ∈ euclideanCell d) :
    ‖x - y‖ ≤ d := by
  have hcoord (i : Fin d) : ‖(x - y) i‖ ^ 2 ≤ 1 := by
    have h1 := hx i
    have h2 := hy i
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h3 : 0 ≤ 1 - (x i - y i) := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : 0 ≤ 1 + (x i - y i) := by linarith [h1.1, h1.2, h2.1, h2.2]
    nlinarith [mul_nonneg h3 h4]
  have hsum : ∑ i, ‖(x - y) i‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
    calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
      _ = d := by simp
      _ ≤ (d : ℝ) ^ 2 := by
        rcases d with _ | n
        · simp
        · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖(x - y) i‖ ^ 2) ≤ √((d : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = d := Real.sqrt_sq (Nat.cast_nonneg d)

/-- **Poincaré–Wirtinger inequality on the torus at `p = ∞`**: for `u ∈ W^{1,∞}(𝕋^d)`, the
essential supremum of `u - ∫ u` is at most `d * ∑ i, ‖∂ᵢ u‖_{L^∞}`. It is proved through the
Lipschitz representative of `u`, since smooth functions are not dense in `W^{1,∞}`. -/
theorem torus_poincare_top {d : ℕ} (u : Torus.W1p d ⊤) :
    eLpNorm (fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d) ⊤
        (torusMeasure d) ≤
      (d : ℝ≥0∞) * ∑ i : Fin d, eLpNorm (Torus.gradient i u) ⊤ (torusMeasure d) := by
  obtain ⟨f, hrep, _, hlip⟩ := TorusLipschitz.exists_lipschitz_representative u
  have hprob : IsProbabilityMeasure (torusMeasure d) := by
    unfold torusMeasure; infer_instance
  have hqz (z : UnitAddTorus (Fin d)) : torusQuotient d (torusSection d z) = z :=
    (cellEquiv d).symm_apply_apply z
  have hK : 0 ≤ ∑ i : Fin d, ‖Torus.gradient i u‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hpt (z w : UnitAddTorus (Fin d)) :
      ‖f z - f w‖ ≤ (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
    have hb := hlip.dist_le_mul (torusSection d z) (torusSection d w)
    have hb' : ‖f z - f w‖ ≤
        (∑ i : Fin d, ‖Torus.gradient i u‖) * ‖torusSection d z - torusSection d w‖ := by
      simpa only [hqz, dist_eq_norm, NNReal.coe_sum, coe_nnnorm] using hb
    refine hb'.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_sub_le_of_mem_euclideanCell (torusSection_mem_cell d z) (torusSection_mem_cell d w))
      hK
  have hint : (∫ y, Torus.value u y ∂torusMeasure d) = ∫ y, f y ∂torusMeasure d :=
    (integral_congr_ae hrep).symm
  have hmean (z : UnitAddTorus (Fin d)) :
      ‖f z - ∫ y, f y ∂torusMeasure d‖ ≤ (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
    have hfi : Integrable f (torusMeasure d) := f.integrable (torusMeasure d)
    have heq : f z - ∫ y, f y ∂torusMeasure d = ∫ w, (f z - f w) ∂torusMeasure d := by
      rw [integral_sub (integrable_const _) hfi, integral_const]
      simp
    rw [heq]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun w => hpt z w)).trans ?_
    rw [probReal_univ, mul_one]
  have hae : ∀ᵐ x ∂torusMeasure d,
      ‖Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d‖ₑ ≤
        ENNReal.ofReal ((d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i u‖) := by
    filter_upwards [hrep] with x hx
    rw [← hx, hint, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmean x)
  have hmeas : AEStronglyMeasurable
      (fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d) (torusMeasure d) :=
    (Lp.aestronglyMeasurable (Torus.value u)).sub aestronglyMeasurable_const
  rw [eLpNorm_exponent_top hmeas]
  refine (eLpNormEssSup_le_of_ae_enorm_bound hae).trans (le_of_eq ?_)
  have hg (i : Fin d) :
      eLpNorm (Torus.gradient i u) ⊤ (torusMeasure d) = ENNReal.ofReal ‖Torus.gradient i u‖ := by
    rw [ofReal_norm, Lp.enorm_def]
  simp_rw [hg]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]

end

end AnalysisBase.Sobolev
