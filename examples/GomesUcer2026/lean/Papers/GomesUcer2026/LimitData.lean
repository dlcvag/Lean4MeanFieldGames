/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.LimitBounds
import AnalysisBase.BoundedVariation.CylinderSobolevBridge

/-!
# The data of one regularized solution for the compactness argument (`main.tex` 2047-2068)

For a Sobolev graph element `u` of exponent `γ`: its spatial gradient as an `L^α` class `dxL`, the
negative part of `u_t` as an `L^{β′}` class `negL`, the positive part of the initial trace as an
`L^{β′}` class `posInitL`; and the facts that `u` has anisotropic BV structure with time measure
`u_t dz` (`bv_of_sobolev`, from `sobolev_to_anisotropic`) and that the total variation of the time
measure and the `L¹` norm of the initial trace are bounded by the uniform bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Data

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem ofReal_alpha_le_gamma : ENNReal.ofReal α ≤ g := by
  have := D.hg
  rw [this]
  exact ENNReal.ofReal_le_ofReal (by
    have := bp_gt_one D.hβ
    unfold gamma
    nlinarith [D.hα])

theorem ofReal_bp_le_gamma : ENNReal.ofReal (bp β) ≤ g := by
  have := D.hg
  rw [this]
  exact ENNReal.ofReal_le_ofReal (gamma_gt D.hα D.hβ).le

theorem memLp_dx_alpha (u : SobolevGraph d T g) :
    MemLp (dx u) (ENNReal.ofReal α) (cylinderMeasure d T) := by
  refine (memLp_piLp_iff.2 fun i => ?_)
  exact (Lp.memLp (u.1 (some (some i)))).mono_exponent (ofReal_alpha_le_gamma D)

theorem memLp_neg_dt (u : SobolevGraph d T g) :
    MemLp (fun z => max (-dt u z) 0) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
  ((Lp.memLp (u.1 (some none))).mono_exponent (ofReal_bp_le_gamma D)).neg.pos_part

theorem memLp_pos_init (u : SobolevGraph d T g) :
    MemLp (fun x => max (initialTrace D.hT g u x) 0) (ENNReal.ofReal (bp β))
      (torusMeasure d) :=
  ((Lp.memLp (initialTrace D.hT g u)).mono_exponent (ofReal_bp_le_gamma D)).pos_part

/-- The spatial gradient as an `L^α` class. -/
def dxL (u : SobolevGraph d T g) : Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T) :=
  (memLp_dx_alpha D u).toLp (dx u)

/-- The negative part of the time derivative as an `L^{β′}` class. -/
def negL (u : SobolevGraph d T g) : CylinderLp d T (ENNReal.ofReal (bp β)) :=
  (memLp_neg_dt D u).toLp _

/-- The positive part of the initial trace as an `L^{β′}` class. -/
def posInitL (u : SobolevGraph d T g) : Lp ℝ (ENNReal.ofReal (bp β)) (torusMeasure d) :=
  (memLp_pos_init D u).toLp _

theorem dxL_ae (u : SobolevGraph d T g) : dxL D u =ᵐ[cylinderMeasure d T] dx u :=
  MemLp.coeFn_toLp _

theorem negL_ae (u : SobolevGraph d T g) :
    negL D u =ᵐ[cylinderMeasure d T] fun z => max (-dt u z) 0 :=
  MemLp.coeFn_toLp _

theorem posInitL_ae (u : SobolevGraph d T g) :
    posInitL D u =ᵐ[torusMeasure d] fun x => max (initialTrace D.hT g u x) 0 :=
  MemLp.coeFn_toLp _

omit D in
/-- `HasAnisotropicBV` does not depend on the representative of the gradient. -/
theorem hasAnisotropicBV_congr_grad {u : Q d → ℝ} {g₁ g₂ : Q d → E d}
    {τ : SignedMeasure (Q d)} (h : HasAnisotropicBV T u g₁ τ)
    (hg : g₁ =ᵐ[cylinderMeasure d T] g₂) : HasAnisotropicBV T u g₂ τ := by
  obtain ⟨hT, hu, hgi, hτ, htest, hspace⟩ := h
  refine ⟨hT, hu, hgi.congr hg, hτ, htest, fun i => ?_⟩
  refine (hasWeakSpaceDeriv_congr (ae_eq_refl u) ?_).mp (hspace i)
  filter_upwards [hg] with z hz
  rw [hz]

include D in
/-- A Sobolev graph element is anisotropic BV with time measure `u_t dz`. -/
theorem bv_of_sobolev (u : SobolevGraph d T g) :
    HasAnisotropicBV T (val u) (dxL D u) ((cylinderMeasure d T).withDensityᵥ (dt u)) :=
  hasAnisotropicBV_congr_grad (sobolev_to_anisotropic D.hT g u).1 (dxL_ae D u).symm

theorem traces_of_sobolev (u : SobolevGraph d T g) :
    HasTimeTraces T (val u) (initialTrace D.hT g u) (terminalTrace D.hT g u) :=
  (sobolev_to_anisotropic D.hT g u).2

omit D in
theorem variation_withDensity_toReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ((μ.withDensityᵥ f).variation univ).toReal = ∫ x, |f x| ∂μ := by
  rw [Measure.variation_withDensityᵥ hf, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

end Data

end

end Papers.GomesUcer2026
