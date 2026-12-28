/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyOperator

/-!
# The finite-integral variational inequality, and the comparison functions of `main.tex` 2070-2108

`FiniteVI` is the plan's finite-integral subclass of Definition `def.weak.sol` (the conclusion of
`minty_limit`). Here also: the comparison pair `(μ, υ) = (ρ, φ)` with `ρ` continuous on the closed
cylinder and `φ` a periodic `C¹` test, as elements `ρL` of `L^β` and `φS` of the Sobolev graph;
its bounds; and the functions `h = φ_t - H(Dφ, ρ)` and `k = ρ D_pH(Dφ, ρ)`, with
`h ∈ L^{β′}` and `k ∈ L^{α′}`.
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

/-- The closed cylinder `[0,T] × 𝕋^d`. -/
def closedQ (d : ℕ) (T : ℝ) : Set (Q d) := Icc 0 T ×ˢ univ

/-- The spatial gradient of a periodic `C¹` test, as a vector field on the cylinder. -/
def testGradient {d : ℕ} (φ : C1PeriodicTest d) (z : Q d) : E d :=
  WithLp.toLp 2 (fun i => φ.spaceDeriv i z)

/-- The finite-integral subclass of the paper's variational inequality (Definition `def.weak.sol`),
with continuous nonnegative densities `ρ` having the initial value `m₀` and periodic `C¹`
comparison functions with terminal value `uT`. -/
def FiniteVI {d : ℕ} (T : ℝ) (H : Q d → E d → ℝ≥0 → ℝ) (G : Q d → E d → ℝ≥0 → E d)
    (m₀ uT : UnitAddTorus (Fin d) → ℝ) (m u : Q d → ℝ) (g : Q d → E d)
    (τ : SignedMeasure (Q d)) (a b : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable m (cylinderMeasure d T) ∧
    (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) ∧
    HasAnisotropicBV T u g τ ∧ HasTimeTraces T u a b ∧
    ∀ (ρ : Q d → ℝ) (φ : C1PeriodicTest d),
      ContinuousOn ρ (closedQ d T) →
      (∀ z ∈ closedQ d T, 0 ≤ ρ z) →
      (∀ x, ρ (0, x) = m₀ x) →
      (∀ x, φ.toCylinder (T, x) = uT x) →
      let F := fun z => (ρ z - m z) *
          (φ.timeDeriv z - H z (testGradient φ z) (Real.toNNReal (ρ z))) +
        ρ z * inner ℝ (G z (testGradient φ z) (Real.toNNReal (ρ z)))
          (testGradient φ z - g z)
      Integrable F (cylinderMeasure d T) ∧ τ.Integrable ρ ∧
      Integrable (fun z => ρ z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      Integrable (fun x => m₀ x * (φ.toCylinder (0, x) - a x)) (torusMeasure d) ∧
      Integrable (fun x => ρ (T, x) * (uT x - b x)) (torusMeasure d) ∧
      0 ≤ (∫ z, F z ∂cylinderMeasure d T) + (∫ᵛ z, ρ z ∂•τ) -
        (∫ z, ρ z * φ.timeDeriv z ∂cylinderMeasure d T) -
        (∫ x, m₀ x * (φ.toCylinder (0, x) - a x) ∂torusMeasure d) +
        (∫ x, ρ (T, x) * (uT x - b x) ∂torusMeasure d)

section Test

variable {d : ℕ} {T : ℝ}

theorem ae_mem_closedQ : ∀ᵐ z ∂cylinderMeasure d T, z ∈ closedQ d T := by
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht] with z hz
  exact ⟨⟨hz.1.le, hz.2.le⟩, mem_univ _⟩

theorem isCompact_closedQ : IsCompact (closedQ d T) :=
  isCompact_Icc.prod isCompact_univ

/-- A function continuous on the closed cylinder is a.e. strongly measurable. -/
theorem aesm_of_continuousOn {f : Q d → ℝ} (hf : ContinuousOn f (closedQ d T)) :
    AEStronglyMeasurable f (cylinderMeasure d T) := by
  have hmeas : MeasurableSet (closedQ d T) := measurableSet_Icc.prod MeasurableSet.univ
  have h := hf.aestronglyMeasurable hmeas (μ := cylinderMeasure d T)
  rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_closedQ] at h

/-- Bounds for the comparison functions on the closed cylinder. -/
theorem exists_test_bound {ρ : Q d → ℝ} (hρc : ContinuousOn ρ (closedQ d T))
    (φ : C1PeriodicTest d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closedQ d T,
      |ρ z| ≤ K ∧ |φ.timeDeriv z| ≤ K ∧ ‖testGradient φ z‖ ≤ K := by
  obtain ⟨K₁, hK₁⟩ := isCompact_closedQ.exists_bound_of_continuousOn hρc
  have hc1 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ φ q (1, 0) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc2 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      ‖(WithLp.toLp 2 (fun i => fderiv ℝ φ q (0, EuclideanSpace.single i 1)) : E d)‖ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun i => (φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const) |>.norm
  obtain ⟨K₂, hK₂⟩ := exists_bound_comp_cylinderSection (T := T) hc1
  obtain ⟨K₃, hK₃⟩ := exists_bound_comp_cylinderSection (T := T) hc2
  refine ⟨max 0 (max K₁ (max K₂ K₃)), le_max_left _ _, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · have := hK₁ z hz
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_of_le_right (le_max_left _ _))
  · obtain ⟨t, x⟩ := z
    have := hK₂ t hz.1 x
    exact this.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · obtain ⟨t, x⟩ := z
    have := hK₃ t hz.1 x
    rw [abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

theorem memLp_top_testGradient (φ : C1PeriodicTest d) :
    MemLp (testGradient φ) ⊤ (cylinderMeasure d T) :=
  memLp_piLp_iff.2 fun i => φ.spaceDeriv_memLp_top T i

end Test

end

end Papers.GomesUcer2026
