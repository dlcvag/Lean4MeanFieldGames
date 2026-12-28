/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJLocalSpace
import PDEBase.Parabolic.ViscousHJRegularityMap

/-!
# The heat semigroup of a `C¹` datum as a free solution

Fifth file of the packet `TRAN-VISCOUS-HJ-REGULARITY` (plan in `ViscousHJRegularity.lean`).

For `w₀ ∈ C¹(ℝⁿ)` with `w₀` and `Dw₀` bounded, `σ(x, t) = S(t) w₀ (x)` (the semigroup of `ε Δ`,
`heatSemigroupExt ε w₀`) is `C²` in `x` for `t > 0`, `|σ| ≤ A₀`, `‖Dσ‖ ≤ A₁` and
`‖D²σ(t)‖ ≤ c₁ ε^{-1/2} A₁ t^{-1/2}` (the factor `t^{-1/2}`, not bounded, is the reason why `D²`
of the solution of the linearized equation is not bounded near `t = 0` when the datum has only
one derivative).  This is the free solution `σ` of `ViscousHJRegularityLinear.lean`.

## Main declarations

* `SigmaJets`: the hypotheses on `σ` of `LinHyp`, as a separate structure.
* `heat_sigmaJets`: `σ = heatSemigroupExt ε w₀` satisfies them with `A₂ = c₁ ε^{-1/2} A₁`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ}

/-- The hypotheses of `LinHyp` that concern the free solution `σ`. -/
structure SigmaJets (σ : Eucl n × ℝ → ℝ) (A0 A1 A2 : ℝ) : Prop where
  smooth : ∀ t, 0 < t → ContDiff ℝ 2 (fun y => σ (y, t))
  cont0 : ContinuousOn σ (univ ×ˢ Ioi 0)
  cont1 : ContinuousOn (fun p : Eucl n × ℝ => dx1 σ p.1 p.2) (univ ×ˢ Ioi 0)
  cont2 : ContinuousOn (fun p : Eucl n × ℝ => dx2 σ p.1 p.2) (univ ×ˢ Ioi 0)
  bound0 : ∀ y t, 0 < t → ‖σ (y, t)‖ ≤ A0
  bound1 : ∀ y t, 0 < t → ‖dx1 σ y t‖ ≤ A1
  bound2 : ∀ y t, 0 < t → ‖dx2 σ y t‖ ≤ A2 * t ^ (-(1 / 2 : ℝ))

section Heat

variable {ε : ℝ} {w₀ : Eucl n → ℝ} {A0 A1 : ℝ}

/-- The direction `e` of the derivative of the datum: continuous, bounded by `A1 ‖e‖`. -/
theorem datum_dir_cont (hw : ContDiff ℝ 1 w₀) (e : Eucl n) :
    Continuous (fun y => fderiv ℝ w₀ y e) :=
  (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem datum_dir_bound (hb1 : ∀ y, ‖fderiv ℝ w₀ y‖ ≤ A1) (e : Eucl n) (y : Eucl n) :
    ‖fderiv ℝ w₀ y e‖ ≤ A1 * ‖e‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb1 y) (norm_nonneg e))

theorem heat_dx2_apply (hε : 0 < ε) (hw : ContDiff ℝ 1 w₀) (hb0 : ∀ y, ‖w₀ y‖ ≤ A0)
    (hb1 : ∀ y, ‖fderiv ℝ w₀ y‖ ≤ A1) (x : Eucl n) {t : ℝ} (ht : 0 < t) (e e' : Eucl n) :
    dx2 (heatSemigroupExt ε w₀) x t e' e =
      fderiv ℝ (fun z => heatCauchy (fun y => fderiv ℝ w₀ y e) z (ε * t)) x e' := by
  have hσ2 : ContDiff ℝ 2 (fun y => heatSemigroupExt ε w₀ (y, t)) :=
    (contDiffOn_heatSemigroupExt hε hw.continuous hb0).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun y => ht)
  have hG : DifferentiableAt ℝ (fderiv ℝ (fun y => heatSemigroupExt ε w₀ (y, t))) x :=
    ((hσ2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  show fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε w₀ (y, t))) x e' e = _
  rw [fderiv_apply_aux hG e e']
  have hfun : (fun z => fderiv ℝ (fun y => heatSemigroupExt ε w₀ (y, t)) z e) =
      fun z => heatCauchy (fun y => fderiv ℝ w₀ y e) z (ε * t) := by
    funext z
    rw [(sext_fderiv hε hw hb0 hb1 ht.le z).2.1 e, heatSemigroupExt_of_pos ε _ z ht]
  rw [hfun]

/-- **The heat semigroup of a `C¹` datum is a free solution.** -/
theorem heat_sigmaJets (hε : 0 < ε) (hw : ContDiff ℝ 1 w₀) (hb0 : ∀ y, ‖w₀ y‖ ≤ A0)
    (hb1 : ∀ y, ‖fderiv ℝ w₀ y‖ ≤ A1) :
    SigmaJets (heatSemigroupExt ε w₀) A0 A1 (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * A1) := by
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hb1 0)
  have hS := contDiffOn_heatSemigroupExt hε hw.continuous hb0
  have hsub : (univ : Set (Eucl n)) ×ˢ Ioi (0 : ℝ) ⊆ {p : Eucl n × ℝ | 0 < p.2} :=
    fun p hp => hp.2
  refine
    { smooth := fun t ht => ?_
      cont0 := hS.continuousOn.mono hsub
      cont1 := ?_
      cont2 := ?_
      bound0 := fun y t ht => ?_
      bound1 := fun y t ht => ?_
      bound2 := fun y t ht => ?_ }
  · exact hS.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun y => ht)
  · refine continuousOn_clm_apply.mpr fun e => ?_
    have hS' := contDiffOn_heatSemigroupExt hε (datum_dir_cont hw e)
      (fun y => (datum_dir_bound hb1 e y))
    refine (hS'.continuousOn.mono hsub).congr (fun p hp => ?_)
    exact (sext_fderiv hε hw hb0 hb1 hp.2.le p.1).2.1 e
  · refine continuousOn_clm_apply.mpr fun e' => continuousOn_clm_apply.mpr fun e => ?_
    have hmap : ContinuousOn (fun p : Eucl n × ℝ => ((p.1, 0, ε * p.2) : Eucl n × ℝ × ℝ))
        (univ ×ˢ Ioi 0) :=
      (continuous_fst.prodMk (continuous_const.prodMk
        (continuous_const.mul continuous_snd))).continuousOn
    have hmaps : MapsTo (fun p : Eucl n × ℝ => ((p.1, 0, ε * p.2) : Eucl n × ℝ × ℝ))
        (univ ×ˢ Ioi 0) {q : Eucl n × ℝ × ℝ | 0 < q.2.2} := fun p hp => mul_pos hε hp.2
    have hjoint := continuousOn_fderiv_heatCauchy_joint
      (h := fun p : Eucl n × ℝ => fderiv ℝ w₀ p.1 e)
      ((datum_dir_cont hw e).comp continuous_fst) (M := A1 * ‖e‖)
      (fun p => datum_dir_bound hb1 e p.1)
    have h2 := (hjoint.comp hmap hmaps).clm_apply (continuousOn_const (c := e'))
    refine h2.congr (fun p hp => ?_)
    exact heat_dx2_apply hε hw hb0 hb1 p.1 hp.2 e e'
  · rw [heatSemigroupExt_of_pos ε w₀ y ht]
    exact heatCauchy_norm_le hw.continuous hb0 y (mul_pos hε ht)
  · exact (sext_fderiv hε hw hb0 hb1 ht.le y).2.2
  · have hεt : 0 < ε * t := mul_pos hε ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e' => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
    rw [heat_dx2_apply hε hw hb0 hb1 y ht e e']
    obtain ⟨-, hn⟩ := heatCauchy_fderiv_norm_le (datum_dir_cont hw e)
      (fun z => datum_dir_bound hb1 e z) y hεt
    calc ‖fderiv ℝ (fun z => heatCauchy (fun y => fderiv ℝ w₀ y e) z (ε * t)) y e'‖
        ≤ ‖fderiv ℝ (fun z => heatCauchy (fun y => fderiv ℝ w₀ y e) z (ε * t)) y‖ * ‖e'‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 ^ ((n : ℝ) / 2) / √(ε * t) * (A1 * ‖e‖)) * ‖e'‖ :=
          mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ = (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * A1 * t ^ (-(1 / 2 : ℝ))) * ‖e'‖ * ‖e‖ := by
          rw [Real.sqrt_mul hε.le, ← sqrt_inv_eq_rpow hε, ← sqrt_inv_eq_rpow ht]
          have hsε : 0 < √ε := Real.sqrt_pos.mpr hε
          have hst : 0 < √t := Real.sqrt_pos.mpr ht
          field_simp

end Heat

end PDEBase.Parabolic

end
