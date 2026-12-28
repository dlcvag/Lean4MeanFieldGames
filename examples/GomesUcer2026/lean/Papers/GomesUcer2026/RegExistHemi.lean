/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.RegExistSegment

/-!
# Regularized existence, step 5: hemicontinuity of `A_ε`

Gomes and Üçer, hemicontinuity part of the proof of the proposition before `defAepsi` and of
`prop:regularized-solutions` (`main.tex` 1499–1505, 1548). The segment
`(1 - t) u + t v` of two points of `X` is represented by explicit a.e. representatives of the
coordinates of `u_T + x.2` and of the density, and the three integrals of `⟨A_ε[·], w⟩` are
continuous on `[0, 1]` by `RegExistSegment.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Linear

variable {d : ℕ} {T : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]

theorem coe_lin (c c' : ℝ) (m n : CylinderLp d T b) :
    ∀ᵐ z ∂cylinderMeasure d T, (c • m + c' • n) z = c * m z + c' * n z := by
  filter_upwards [Lp.coeFn_add (c • (m : Lp ℝ b (cylinderMeasure d T)))
    (c' • (n : Lp ℝ b (cylinderMeasure d T))),
    Lp.coeFn_smul c (m : Lp ℝ b (cylinderMeasure d T)),
    Lp.coeFn_smul c' (n : Lp ℝ b (cylinderMeasure d T))] with z h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  simp

theorem dt_lin (c c' : ℝ) (u v : SobolevGraph d T g) :
    ∀ᵐ z ∂cylinderMeasure d T, dt (c • u + c' • v) z = c * dt u z + c' * dt v z := by
  filter_upwards [Lp.coeFn_add (c • u.1 (some none)) (c' • v.1 (some none)),
    Lp.coeFn_smul c (u.1 (some none)), Lp.coeFn_smul c' (v.1 (some none))] with z h1 h2 h3
  change ((c • u.1 (some none) + c' • v.1 (some none) : Lp ℝ g (cylinderMeasure d T)) :
    Q d → ℝ) z = _
  rw [h1, Pi.add_apply, h2, h3]
  simp [dt]

theorem dx_lin (c c' : ℝ) (u v : SobolevGraph d T g) :
    ∀ᵐ z ∂cylinderMeasure d T, dx (c • u + c' • v) z = c • dx u z + c' • dx v z := by
  filter_upwards [ae_all_iff.2 fun i : Fin d =>
    Lp.coeFn_add (c • u.1 (some (some i))) (c' • v.1 (some (some i))),
    ae_all_iff.2 fun i : Fin d => Lp.coeFn_smul c (u.1 (some (some i))),
    ae_all_iff.2 fun i : Fin d => Lp.coeFn_smul c' (v.1 (some (some i)))] with z h1 h2 h3
  ext i
  change ((c • u.1 (some (some i)) + c' • v.1 (some (some i)) :
    Lp ℝ g (cylinderMeasure d T)) : Q d → ℝ) z = _
  rw [h1 i, Pi.add_apply, h2 i, h3 i]
  simp [dx]

end Linear

section Hemi

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem liftU_segment (t : ℝ) (u v : CylinderLp d T b × ↥(terminalWeakGraph d T g)) :
    liftU D ((1 - t) • u + t • v) = (1 - t) • liftU D u + t • liftU D v := by
  simp only [liftU, Prod.snd_add, Prod.smul_snd, map_add, map_smul]
  module

/-- **Hemicontinuity of `A_ε`** (`main.tex` 1499–1505, 1548), on all of `X` (in particular on
`𝒦`). -/
theorem regOp_hemicontinuous (ε : ℝ) :
    AnalysisBase.Monotone.IsHemicontinuousOperator
      {x : CylinderLp d T b × ↥(terminalWeakGraph d T g) | 0 ≤ x.1} (regOp D ε) := by
  intro u _ v _ w
  set μ := cylinderMeasure d T with hμ
  set ν := toSob d T g w.2 with hν
  have hγ := D.gamma_gt_one
  set U₀ := liftU D u with hU₀
  set U₁ := liftU D v with hU₁
  have hp₀ := memLp_dx D U₀
  have hp₁ := memLp_dx D U₁
  have ha₀ := memLp_dt D U₀
  have ha₁ := memLp_dt D U₁
  have hm₀ := memLp_m D u.1
  have hm₁ := memLp_m D v.1
  have hη := memLp_m D w.1
  have hs := memLp_dt D ν
  have hq := memLp_dx D ν
  have c1 := continuousOn_hj_segment D hp₀ hp₁ ha₀ ha₁ hm₀ hm₁ hη
  have c2 := continuousOn_transport_segment D hp₀ hp₁ hm₀ hm₁ hs hq
  have c3 := continuousOn_regularizer_segment D hp₀ hp₁ ha₀ ha₁ hs hq
  set F1 : ℝ → Q d → ℝ := fun t z =>
    (((1 - t) * dt U₀ z + t * dt U₁ z) - D.H z ((1 - t) • dx U₀ z + t • dx U₁ z)
      (Real.toNNReal ((1 - t) * (u.1 : Q d → ℝ) z + t * (v.1 : Q d → ℝ) z))) *
        (w.1 : Q d → ℝ) z with hF1
  set F2 : ℝ → Q d → ℝ := fun t z =>
    ((1 - t) * (u.1 : Q d → ℝ) z + t * (v.1 : Q d → ℝ) z) *
      (-(dt ν z) + inner ℝ (D.G z ((1 - t) • dx U₀ z + t • dx U₁ z)
        (Real.toNNReal ((1 - t) * (u.1 : Q d → ℝ) z + t * (v.1 : Q d → ℝ) z))) (dx ν z))
    with hF2
  set F3 : ℝ → Q d → ℝ := fun t z =>
    inner ℝ (‖(1 - t) • dx U₀ z + t • dx U₁ z‖ ^ (gamma α β - 2) •
        ((1 - t) • dx U₀ z + t • dx U₁ z)) (dx ν z) +
      |(1 - t) * dt U₀ z + t * dt U₁ z| ^ (gamma α β - 2) *
        ((1 - t) * dt U₀ z + t * dt U₁ z) * dt ν z with hF3
  have hcont : ContinuousOn (fun t : ℝ => (∫ z, F1 t z ∂μ) + (∫ z, F2 t z ∂μ) -
      boundary D ν + ε * ∫ z, F3 t z ∂μ) (Icc 0 1) :=
    ((c1.add c2).sub continuousOn_const).add (continuousOn_const.mul c3)
  refine hcont.congr (fun t _ => ?_)
  have hx1 : ((1 - t) • u + t • v).1 = (1 - t) • u.1 + t • v.1 := rfl
  rw [regOp_apply, liftU_segment, hx1]
  have hm := coe_lin (1 - t) t u.1 v.1
  have hdt := dt_lin (1 - t) t U₀ U₁
  have hdx := dx_lin (1 - t) t U₀ U₁
  have i1 : (∫ z, hj D ((1 - t) • u.1 + t • v.1) ((1 - t) • U₀ + t • U₁) z * w.1 z ∂μ) =
      ∫ z, F1 t z ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hm, hdt, hdx] with z h1 h2 h3
    simp only [hF1, hj, h1, h2, h3]
  have i2 : (∫ z, transport D ((1 - t) • u.1 + t • v.1) ((1 - t) • U₀ + t • U₁) ν z ∂μ) =
      ∫ z, F2 t z ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hm, hdt, hdx] with z h1 h2 h3
    simp only [hF2, transport, h1, h3]
  have i3 : (∫ z, regularizer (gamma α β) ((1 - t) • U₀ + t • U₁) ν z ∂μ) =
      ∫ z, F3 t z ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hm, hdt, hdx] with z h1 h2 h3
    simp only [hF3, regularizer, h2, h3]
  simp only [form]
  rw [i1, i2, i3]

end Hemi

end

end Papers.GomesUcer2026
