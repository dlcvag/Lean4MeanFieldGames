/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyTest

/-!
# The comparison pair of `variational-ineq-epsi` as elements of the Sobolev graph

For `ρ` continuous on the closed cylinder and `φ` a periodic `C¹` test: `ρL ∈ L^β`, `φS` in the
Sobolev graph, the functions `h = φ_t - H(Dφ, ρ) ∈ L^{β′}` and `k = ρ D_pH(Dφ, ρ) ∈ L^{α′}`, and
the integrability and the decomposition of the three integrals of `⟨A_ε[ρ, φ], (ρ - m, φ - u)⟩`
against a solution `(m, u)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Pair

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

section Basic

variable {ρ : Q d → ℝ}

theorem memLp_top_of_cont (hρc : ContinuousOn ρ (closedQ d T)) :
    MemLp ρ ⊤ (cylinderMeasure d T) := by
  obtain ⟨K₁, hK₁⟩ := isCompact_closedQ.exists_bound_of_continuousOn hρc
  refine memLp_top_of_bound (aesm_of_continuousOn hρc) K₁ ?_
  filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
  exact hK₁ z hz

/-- `ρ` as an element of `L^b`. -/
def rhoL (hρc : ContinuousOn ρ (closedQ d T)) : CylinderLp d T b :=
  ((memLp_top_of_cont hρc).mono_exponent le_top).toLp ρ

theorem rhoL_ae (hρc : ContinuousOn ρ (closedQ d T)) :
    (rhoL (b := b) hρc : Q d → ℝ) =ᵐ[cylinderMeasure d T] ρ :=
  MemLp.coeFn_toLp _

theorem rhoL_nonneg (hρc : ContinuousOn ρ (closedQ d T)) (hρ0 : ∀ z ∈ closedQ d T, 0 ≤ ρ z) :
    0 ≤ (rhoL (b := b) hρc) := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [rhoL_ae (b := b) hρc, ae_mem_closedQ (d := d) (T := T)] with z h1 h2
  rw [h1]; exact hρ0 z h2

end Basic

/-- The test `φ` as an element of the Sobolev graph. -/
def phiS (φ : C1PeriodicTest d) : SobolevGraph d T g := c1SobolevGraph D.hT.le g φ

theorem phiS_dt (φ : C1PeriodicTest d) :
    dt (phiS D φ) =ᵐ[cylinderMeasure d T] φ.timeDeriv :=
  MemLp.coeFn_toLp ((φ.timeDeriv_memLp_top T).mono_exponent le_top)

theorem phiS_dx (φ : C1PeriodicTest d) :
    ∀ᵐ z ∂cylinderMeasure d T, dx (phiS D φ) z = testGradient φ z := by
  have h := ae_all_iff.2 fun i : Fin d =>
    (MemLp.coeFn_toLp ((φ.spaceDeriv_memLp_top T i).mono_exponent le_top) :
      ((c1SobolevGraph D.hT.le g φ).1 (some (some i)) : Q d → ℝ) =ᵐ[cylinderMeasure d T]
        φ.spaceDeriv i)
  filter_upwards [h] with z hz
  ext i
  exact hz i

theorem phiS_terminal (φ : C1PeriodicTest d) (hφT : ∀ x, φ.toCylinder (T, x) = terminalValue D x) :
    ∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g (phiS D φ) x = terminalValue D x := by
  have h := sliceTrace_c1 D.hT g (right_mem_Icc.mpr D.hT.le) φ
  change (terminalTrace D.hT g (c1SobolevGraph D.hT.le g φ) : _ → ℝ) =ᵐ[_] _
  rw [show terminalTrace D.hT g (c1SobolevGraph D.hT.le g φ) = _ from h]
  filter_upwards [MemLp.coeFn_toLp ((φ.slice_memLp_top T).mono_exponent le_top)] with x hx
  rw [hx, hφT]

theorem phiS_initial (φ : C1PeriodicTest d) :
    ∀ᵐ x ∂torusMeasure d, initialTrace D.hT g (phiS D φ) x = φ.toCylinder (0, x) := by
  have h := sliceTrace_c1 D.hT g (left_mem_Icc.mpr D.hT.le) φ
  change (initialTrace D.hT g (c1SobolevGraph D.hT.le g φ) : _ → ℝ) =ᵐ[_] _
  rw [show initialTrace D.hT g (c1SobolevGraph D.hT.le g φ) = _ from h]
  exact MemLp.coeFn_toLp _

section Functions

variable {ρ : Q d → ℝ} {φ : C1PeriodicTest d}

/-- The paper's `υ_t - H(t,x,Dυ,μ)`. -/
def hfun (ρ : Q d → ℝ) (φ : C1PeriodicTest d) (z : Q d) : ℝ :=
  φ.timeDeriv z - D.H z (testGradient φ z) (Real.toNNReal (ρ z))

/-- The paper's `μ D_pH(t,x,Dυ,μ)`. -/
def kfun (ρ : Q d → ℝ) (φ : C1PeriodicTest d) (z : Q d) : E d :=
  ρ z • D.G z (testGradient φ z) (Real.toNNReal (ρ z))

theorem aesm_toNNReal (hρc : ContinuousOn ρ (closedQ d T)) :
    AEStronglyMeasurable (fun z => Real.toNNReal (ρ z)) (cylinderMeasure d T) :=
  continuous_real_toNNReal.comp_aestronglyMeasurable (aesm_of_continuousOn hρc)

theorem aesm_testGradient (φ : C1PeriodicTest d) :
    AEStronglyMeasurable (testGradient φ) (cylinderMeasure d T) :=
  (memLp_top_testGradient φ).aestronglyMeasurable

include D in
theorem memLp_hfun (hρc : ContinuousOn ρ (closedQ d T)) :
    MemLp (hfun D ρ φ) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  obtain ⟨K, hK0, hK⟩ := exists_test_bound (T := T) hρc φ
  have hq : MemLp φ.timeDeriv (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    (φ.timeDeriv_memLp_top T).mono_exponent le_top
  refine hq.sub (memLp_H_comp D hK0 (aesm_testGradient φ) (aesm_toNNReal hρc) ?_ ?_)
  · filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
    exact (hK z hz).2.2
  · filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
    rw [Real.coe_toNNReal', max_le_iff]
    exact ⟨((le_abs_self _).trans (hK z hz).1), hK0⟩

include D in
theorem memLp_kfun (hρc : ContinuousOn ρ (closedQ d T)) :
    MemLp (kfun D ρ φ) (ENNReal.ofReal α.conjExponent) (cylinderMeasure d T) := by
  obtain ⟨K, hK0, hK⟩ := exists_test_bound (T := T) hρc φ
  have hG := memLp_G_comp D hK0 (aesm_testGradient φ) (aesm_toNNReal hρc) (p := testGradient φ)
    (m := fun z => Real.toNNReal (ρ z)) (by
      filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
      exact (hK z hz).2.2) (by
      filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
      rw [Real.coe_toNNReal', max_le_iff]
      exact ⟨((le_abs_self _).trans (hK z hz).1), hK0⟩)
  refine MemLp.mono' (hG.norm.const_mul K) ?_ ?_
  · exact (aesm_of_continuousOn hρc).smul (aesm_G_comp D (aesm_testGradient φ) (aesm_toNNReal hρc))
  · filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
    simp only [kfun, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK z hz).1 (norm_nonneg _)

/-- `⟨f, w⟩` is integrable for `f ∈ L^{α′}` and `w ∈ L^α`. -/
theorem integrable_inner_of_memLp {f w : Q d → E d}
    (hf : MemLp f (ENNReal.ofReal α.conjExponent) (cylinderMeasure d T))
    (hw : MemLp w (ENNReal.ofReal α) (cylinderMeasure d T)) (hα : 1 < α) :
    Integrable (fun z => inner ℝ (f z) (w z)) (cylinderMeasure d T) := by
  have hcj : (ENNReal.ofReal α.conjExponent).HolderConjugate (ENNReal.ofReal α) :=
    (Real.HolderConjugate.conjExponent hα).symm.ennrealOfReal
  have h1 : Integrable (fun z => ‖f z‖ * ‖w z‖) (cylinderMeasure d T) :=
    hf.norm.integrable_mul hw.norm
  refine Integrable.mono' h1 (hf.aestronglyMeasurable.inner hw.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _

end Functions

end Pair

end

end Papers.GomesUcer2026
