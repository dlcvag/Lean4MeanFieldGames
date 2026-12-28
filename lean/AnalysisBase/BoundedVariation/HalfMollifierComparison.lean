/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfKernelTrace
import AnalysisBase.BoundedVariation.HalfMollifierTerminal
import AnalysisBase.BoundedVariation.HalfMollifierWeakSpace

/-!
# The comparison term of the trace estimate as a torus mollification

The trace estimate `halfMollify_halfKernel_trace_bound` compares `υ_{ξ,τ}(0,x)` with
`∫_𝕋 a · φ_x(0,·)`, `φ_x = shiftTest Φ (0,x)` the periodization of the primitive of the half kernel.
Here this term is identified with the mollification `ζ̄_ξ * a` of the trace (`torusMollify`),
`main.tex` 2336–2371.

* `integral_lift_mul_eq`: the purely spatial unfolding
  `∫_{ℝᵈ} ã G = ∫_𝕋 a · periodize G`;
* `profile_zero`: `Ψ(0) = 1`;
* `integral_trace_comparison`: `∫_𝕋 a φ_x(0,·) = torusMollify ζ̄ ξ a x`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- **The spatial unfolding.** For `a` integrable on the torus and a smooth `G` on `ℝᵈ`, bounded and
vanishing for `‖y‖ > R`: `∫_{ℝᵈ} ã G = ∫_𝕋 a · (periodizeX (G ∘ snd))(0, section x)`, where `ã` is
the lift `y ↦ a [y]`. -/
theorem integral_lift_mul_eq {a : UnitAddTorus (Fin d) → ℝ} (ha : Integrable a (torusMeasure d))
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : ContDiff ℝ ∞ G) {R C : ℝ}
    (hR : ∀ y, R < ‖y‖ → G y = 0) (hC : ∀ y, ‖G y‖ ≤ C) :
    ∫ y, a (torusQuotient d y) * G y =
      ∫ x, a x * periodizeX (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.2) (0, torusSection d x)
        ∂torusMeasure d := by
  set G' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => G p.2 with hG'
  have hG'd : ContDiff ℝ ∞ G' := hG.comp contDiff_snd
  have hmain := integral_periodicLift_mul_eq (d := d) (I := Ioo 0 1) (f := fun z => a z.2)
    measurableSet_Ioo (by simpa [cylinderMeasure] using integrable_comp_snd_cyl ha 1) hG'd
    (R := R) (C := C) (fun p hp => hR _ hp) (fun p => hC _)
  have hvol : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Ioo 0 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod volume := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hL : ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
      periodicLift (fun z : ℝ × UnitAddTorus (Fin d) => a z.2) p * G' p =
      ∫ y, a (torusQuotient d y) * G y := by
    rw [hvol]
    have := integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (fun _ => (1 : ℝ))
      (fun y => a (torusQuotient d y) * G y)
    simpa [periodicLift, hG', Real.volume_Ioo] using this
  have hP : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin d)),
      periodizeX G' (t, y) = periodizeX G' (0, y) := by
    intro t y; simp [periodizeX, hG']
  have hRr : ∫ z, (fun z : ℝ × UnitAddTorus (Fin d) => a z.2) z *
      periodizeX G' (cylinderSection d z) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (torusMeasure d)) =
      ∫ x, a x * periodizeX G' (0, torusSection d x) ∂torusMeasure d := by
    have := integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := torusMeasure d)
      (fun _ => (1 : ℝ)) (fun x => a x * periodizeX G' (0, torusSection d x))
    have h1 : ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
    rw [h1, one_mul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [cylinderSection, one_mul]
    rw [hP]
  rw [← hL, hmain, hRr]

/-- `Ψ(0) = ∫ ζ̂ = 1`. -/
theorem profile_zero {ζt : ℝ → ℝ} (hζts : Function.support ζt ⊆ Ioo 0 1)
    (hζ1 : ∫ r, ζt r = 1) : profile ζt 0 = 1 := by
  unfold profile
  have h : ∫ r in Ioc (0 : ℝ) 1, ζt r = ∫ r, ζt r := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_
    by_contra h
    exact hr (Ioo_subset_Ioc_self (hζts h))
  rw [intervalIntegral.integral_of_le zero_le_one, h, hζ1]

/-- **The comparison term of the trace estimate is the torus mollification of the trace**
(`main.tex` 2336–2371): with `φ_x = shiftTest Φ (0,x)`, `Φ = halfPrimitive`,
`∫_𝕋 a φ_x(0,·) = ∫ ã(x + y) ξ^{-d} ζ̄(y/ξ) dy`. -/
theorem integral_trace_comparison {a : UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (torusMeasure d))
    {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {Mx : ℝ} {τ ξ : ℝ}
    (hζt : ContDiff ℝ ∞ ζt) (hζx : ContDiff ℝ ∞ ζx) (hζts : Function.support ζt ⊆ Ioo 0 1)
    (hζxs : Function.support ζx ⊆ Metric.closedBall 0 1) (hζt1 : ∫ r, ζt r = 1)
    (hζx0 : ∀ y, 0 ≤ ζx y) (hMx : ∀ y, ζx y ≤ Mx) (hξ : 0 < ξ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, a y * (shiftTest (contDiff_halfPrimitive (τ := τ) (ξ := ξ) hζt hζx)
        (R := ξ) (fun _ hp => halfPrimitive_eq_zero_far hζxs hξ hp) (0, x)).toCylinder (0, y)
        ∂torusMeasure d = torusMollify ζx ξ a x := by
  set B : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • y) with hB
  have hBd : ContDiff ℝ ∞ B := contDiff_const.mul (hζx.comp (contDiff_id.const_smul ξ⁻¹))
  have hBs : ∀ y, ξ < ‖y‖ → B y = 0 := by
    intro y hy
    have : ζx (ξ⁻¹ • y) = 0 := by
      by_contra h
      have := mem_closedBall_zero_iff.1 (hζxs h)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hξ.le, inv_mul_le_iff₀ hξ, mul_one] at this
      exact absurd hy (not_lt.2 this)
    simp [hB, this]
  set G : EuclideanSpace ℝ (Fin d) → ℝ := fun y => B (y - x) with hG
  have hGd : ContDiff ℝ ∞ G := hBd.comp (contDiff_id.sub contDiff_const)
  have hGs : ∀ y, ξ + ‖x‖ < ‖y‖ → G y = 0 := by
    intro y hy
    refine hBs _ ?_
    have h1 := norm_sub_norm_le y x
    linarith
  have hGb : ∀ y, ‖G y‖ ≤ (ξ ^ d)⁻¹ * Mx := by
    intro y
    simp only [hG, hB]
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (pow_pos hξ d).le) (hζx0 _))]
    exact mul_le_mul_of_nonneg_left (hMx _) (inv_nonneg.2 (pow_pos hξ d).le)
  have hunf := integral_lift_mul_eq ha hGd hGs hGb
  have hφ : ∀ y : UnitAddTorus (Fin d),
      (shiftTest (contDiff_halfPrimitive (τ := τ) (ξ := ξ) hζt hζx)
        (R := ξ) (fun _ hp => halfPrimitive_eq_zero_far hζxs hξ hp) (0, x)).toCylinder (0, y) =
      periodizeX (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.2) (0, torusSection d y) := by
    intro y
    simp only [C1PeriodicTest.toCylinder, Function.comp, shiftTest, cylinderSection]
    rw [periodizeX, periodizeX]
    refine tsum_congr fun n => ?_
    have hp0 := profile_zero hζts hζt1
    simp only [halfPrimitive, Prod.fst_sub, Prod.snd_sub, sub_self, zero_div, hp0, one_mul, hG, hB]
  rw [integral_congr_ae (Eventually.of_forall fun y => by rw [hφ y]), ← hunf]
  unfold torusMollify
  rw [← integral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) _ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [hG, hB]

end

end AnalysisBase.BoundedVariation
