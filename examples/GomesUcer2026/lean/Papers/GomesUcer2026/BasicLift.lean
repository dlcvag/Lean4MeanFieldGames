/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicSetup

/-!
# The terminal datum as an element of the Sobolev graph

The paper takes `φ = u_ε - u_T` in the transport equation (`main.tex` line 1632), viewing `u_T`
as a function of `(t,x)` independent of `t`. Here this is `liftT D`, the embedding
`c1SobolevGraph` of the time-independent test `D.uT`; we collect its value, derivative and trace
properties, and the bounds on `u_T` and `Du_T`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGreen

namespace Papers.GomesUcer2026

noncomputable section

/-- A continuous function of `(t, x)` is bounded on the closed time interval and the whole
torus. -/
theorem exists_bound_comp_cylinderSection {d : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x : UnitAddTorus (Fin d),
      |f (cylinderSection d (t, x))| ≤ K := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact : IsCompact ((WithLp.toLp 2) '' K) :=
    hK.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hcompact).bddAbove_image hf.norm.continuousOn
  refine ⟨C, fun t ht x => ?_⟩
  have := hC ⟨cylinderSection d (t, x), ⟨ht, ?_⟩, rfl⟩
  · simpa using this
  · refine ⟨WithLp.ofLp (torusSection d x), ?_, rfl⟩
    exact fun i _ => ⟨(torusSection_mem_cell d x i).1.le, (torusSection_mem_cell d x i).2⟩

section Lift

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- The terminal datum, viewed as a time-independent element of the Sobolev graph. -/
def liftT : SobolevGraph d T g := c1SobolevGraph D.hT.le g D.uT

/-- The spatial gradient of the terminal datum. -/
def dxT (z : Q d) : E d := WithLp.toLp 2 (fun i => D.uT.spaceDeriv i z)

theorem liftT_val : val (liftT D) =ᵐ[cylinderMeasure d T] D.uT.toCylinder :=
  MemLp.coeFn_toLp ((D.uT.toCylinder_memLp_top T).mono_exponent le_top)

theorem liftT_dt : dt (liftT D) =ᵐ[cylinderMeasure d T] D.uT.timeDeriv :=
  MemLp.coeFn_toLp ((D.uT.timeDeriv_memLp_top T).mono_exponent le_top)

theorem liftT_dx : ∀ᵐ z ∂cylinderMeasure d T, dx (liftT D) z = dxT D z := by
  have h := ae_all_iff.2 fun i : Fin d =>
    (MemLp.coeFn_toLp ((D.uT.spaceDeriv_memLp_top T i).mono_exponent le_top) :
      ((c1SobolevGraph D.hT.le g D.uT).1 (some (some i)) : Q d → ℝ) =ᵐ[cylinderMeasure d T]
        D.uT.spaceDeriv i)
  filter_upwards [h] with z hz
  ext i
  exact hz i

theorem timeDeriv_eq_zero (z : Q d) : D.uT.timeDeriv z = 0 := by
  obtain ⟨t, x⟩ := z
  have h1 := D.uT.hasDerivAt_time x t
  have hfun : (fun s => D.uT.toCylinder (s, x)) = fun _ => D.uT.toCylinder (0, x) := by
    funext s
    simp only [C1PeriodicTest.toCylinder, Function.comp, cylinderSection]
    exact D.uT_timeIndependent s _
  rw [hfun] at h1
  exact h1.unique (hasDerivAt_const t _)

theorem liftT_dt_zero : ∀ᵐ z ∂cylinderMeasure d T, dt (liftT D) z = 0 := by
  filter_upwards [liftT_dt D] with z hz
  rw [hz, timeDeriv_eq_zero]

theorem terminalTrace_liftT :
    ∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g (liftT D) x = terminalValue D x := by
  have h := sliceTrace_c1 D.hT g (right_mem_Icc.mpr D.hT.le) D.uT
  change (terminalTrace D.hT g (c1SobolevGraph D.hT.le g D.uT) : _ → ℝ) =ᵐ[_] _
  rw [show terminalTrace D.hT g (c1SobolevGraph D.hT.le g D.uT) = _ from h]
  exact MemLp.coeFn_toLp _

theorem initialTrace_liftT :
    ∀ᵐ x ∂torusMeasure d, initialTrace D.hT g (liftT D) x = D.uT.toCylinder (0, x) := by
  have h := sliceTrace_c1 D.hT g (left_mem_Icc.mpr D.hT.le) D.uT
  change (initialTrace D.hT g (c1SobolevGraph D.hT.le g D.uT) : _ → ℝ) =ᵐ[_] _
  rw [show initialTrace D.hT g (c1SobolevGraph D.hT.le g D.uT) = _ from h]
  exact MemLp.coeFn_toLp _

/-- `u - u_T` has zero terminal trace. -/
theorem terminalTrace_sub_liftT {u : SobolevGraph d T g}
    (hu : ∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g u x = terminalValue D x) :
    terminalTrace D.hT g (u - liftT D) = 0 := by
  rw [map_sub]
  refine sub_eq_zero.2 (Lp.ext ?_)
  filter_upwards [hu, terminalTrace_liftT D] with x h1 h2
  rw [h1, h2]

theorem exists_bound_dxT : ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂cylinderMeasure d T, ‖dxT D z‖ ≤ K := by
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p =>
    ‖(WithLp.toLp 2 (fun i => fderiv ℝ D.uT p (0, EuclideanSpace.single i 1)) : E d)‖
  have hF : Continuous F := by
    refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    exact (D.uT.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨K, hK⟩ := exists_bound_comp_cylinderSection (T := T) hF
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht] with z hz
  have := hK z.1 ⟨hz.1.le, hz.2.le⟩ z.2
  refine le_trans ?_ (le_max_left K 0)
  have e : dxT D z = WithLp.toLp 2 (fun i => fderiv ℝ D.uT (cylinderSection d z)
      (0, EuclideanSpace.single i 1)) := rfl
  have e2 : cylinderSection d (z.1, z.2) = cylinderSection d z := rfl
  rw [e2] at this
  rw [e]
  exact (le_abs_self _).trans (by simpa [F] using this)

theorem exists_bound_uT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : UnitAddTorus (Fin d), |terminalValue D x| ≤ K := by
  obtain ⟨K, hK⟩ := exists_bound_comp_cylinderSection (T := T) D.uT.contDiff.continuous
  refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
  exact (hK T ⟨D.hT.le, le_rfl⟩ x).trans (le_max_left _ _)

theorem exists_bound_m₀ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |D.m₀ x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := UnitAddTorus (Fin d))).exists_bound_of_continuousOn
    D.m₀_continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have h := hM x (mem_univ x)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

end Lift

end

end Papers.GomesUcer2026
