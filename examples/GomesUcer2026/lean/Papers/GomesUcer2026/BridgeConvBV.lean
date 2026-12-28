/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderMeasure
import AnalysisBase.BoundedVariation.CylinderTimeGreen
import Papers.GomesUcer2026.BridgeBV
import Papers.GomesUcer2026.Spec.Definitions

/-!
# BV on the cylinder: from the challenge's `IsBVCylinder` to the library's notions

The Challenge-to-Lean direction of `BridgeBV.lean`: `IsBVCylinder T u Du ν u0 uEnd` gives
`HasAnisotropicBV` and `HasTimeTraces` for the restrictions through the section `u ∘ cylSecIco`,
`toLp ∘ Du ∘ cylSecIco`, `u0 ∘ cubeSecIco`, `uEnd ∘ cubeSecIco` and `signedToTorus d ν`.

* **Tests.** Every library test is a challenge test: `exists_chalTest_eq φ : ∃ ψ, chalTest ψ = φ`
  (`ψ(t,y) = φ(t, toLp y)`), so no approximation is needed.
* The weak derivatives and the interior time identity are the challenge's `weak_gradient` and
  `green` (the boundary terms vanish for interior tests).
* **Traces.** The library has averaged `L¹` traces `a₀`, `b₀` of every `u` with the anisotropic BV
  structure, with the full Green formula (`bv_time_trace_green`). The challenge's full Green
  formula (`green`, for tests not vanishing at the faces) says that `u0`, `uEnd` satisfy the same
  formula; subtracting and testing with `H(t) ψ(x)`, `H(t) = t/T` and `1 - t/T`, gives
  `∫ (b₀ - uEnd) ψ = 0 = ∫ (a₀ - u0) ψ` for all smooth periodic `ψ`, so the traces agree almost
  everywhere (`ae_eq_zero_of_integral_smoothPeriodic`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic

variable {d : ℕ}

/-- Every library test is a challenge test, the same function read in coordinates. -/
theorem exists_chalTest_eq (φ : C1PeriodicTest d) : ∃ ψ : TestFunction d, chalTest ψ = φ := by
  refine ⟨⟨fun p => φ.toFun (p.1, WithLp.toLp 2 p.2), ?_, ?_⟩, ?_⟩
  · exact φ.contDiff.comp (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
      (eqCube d).symm).contDiff
  · intro k t x
    exact (periodic_pi_iff fun y => φ.toFun (t, WithLp.toLp 2 y)).1 (φ.periodic t) k x
  · cases φ
    rfl

/-- A signed measure carried by the open cylinder integrates every library test. -/
theorem signed_integrable_test {T : ℝ} {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (φ : C1PeriodicTest d) : τ.Integrable φ.toCylinder := by
  obtain ⟨M, -, hM⟩ := test_bound φ T
  have hvar : ∀ᵐ z ∂τ.variation, z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    mem_ae_iff.mpr hτ
  refine integrable_of_bounded_signed τ (measurable_toCylinder φ).aestronglyMeasurable
    (M := M) ?_
  filter_upwards [hvar] with z hz
  rw [Real.norm_eq_abs]
  exact hM z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2

/-- Integrals over the cell cylinder of a challenge-side integrand, as integrals over the torus
cylinder of the same integrand read through the section. -/
theorem integral_cell_eq {T : ℝ} (f : ℝ × (Fin d → ℝ) → ℝ) :
    (∫ z, f z ∂cylMeasure T d) = ∫ w, f (cylSecIco d w) ∂cylinderMeasure d T :=
  (cylSecIco_integral (T := T) f).symm

/-- **The Green formula of the challenge, on the torus cylinder**, for every library test. -/
theorem green_torus_of_chal {T : ℝ} {u : STField d} {Du : STGradient d}
    {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d}
    (h : IsBVCylinder T u Du ν u0 uEnd) (φ : C1PeriodicTest d)
    (hI : (signedToTorus d ν).Integrable φ.toCylinder) :
    (∫ w, u (cylSecIco d w) * φ.timeDeriv w ∂cylinderMeasure d T) +
        (∫ᵛ w, φ.toCylinder w ∂•(signedToTorus d ν)) =
      (∫ x, uEnd (cubeSecIco d x) * φ.toCylinder (T, x) ∂torusMeasure d) -
        ∫ x, u0 (cubeSecIco d x) * φ.toCylinder (0, x) ∂torusMeasure d := by
  have hcar : CarriedByCell T ν := h.timeDeriv_carried
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  obtain ⟨ψ, rfl⟩ := exists_chalTest_eq φ
  have hg := h.green ψ
  rw [← hνeq] at hg
  have eT : (∫ z, u z * ψ.timeDeriv z ∂cylMeasure T d) =
      ∫ w, u (cylSecIco d w) * (chalTest ψ).timeDeriv w ∂cylinderMeasure d T := by
    rw [integral_cell_eq (T := T) (fun z => u z * ψ.timeDeriv z)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [chalTest_timeDeriv]
  have eS : integralSigned (signedToCube d (signedToTorus d ν)) ψ.toFun =
      ∫ᵛ w, (chalTest ψ).toCylinder w ∂•(signedToTorus d ν) := by
    have hfun : (chalTest ψ).toCylinder = fun w => ψ.toFun (cylSecIco d w) :=
      funext (chalTest_toCylinder ψ)
    rw [integral_signed_eq_jordan _ hI]
    unfold integralSigned signedToCube
    rw [jordan_integral_map _ (measurableEmbedding_cylSecIco d) ψ.toFun, hfun]
  have eB : ∀ (s : ℝ) (c : Field d),
      (∫ x, c x * ψ.toFun (s, x) ∂cubeMeasure d) =
        ∫ x, c (cubeSecIco d x) * (chalTest ψ).toCylinder (s, x) ∂torusMeasure d := by
    intro s c
    rw [← cubeQ_integral (fun x => c (cubeSecIco d x) * (chalTest ψ).toCylinder (s, x))]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cubeIco d)] with x hx
    have h1 : (chalTest ψ).toCylinder (s, cubeQ d x) = ψ.toFun (s, x) :=
      chalTest_toCylinder_cylQ ψ (s, x)
    rw [h1, cubeSecIco_cubeQ_of_mem hx]
  rw [← eT, eS.symm]
  rw [eB T uEnd, eB 0 u0] at hg
  linarith

/-- The traces are integrable against a bounded test slice. -/
theorem integrable_trace_mul {T : ℝ} (hT : 0 < T) {b : UnitAddTorus (Fin d) → ℝ}
    (hb : Integrable b (torusMeasure d)) (φ : C1PeriodicTest d) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Integrable (fun x => b x * φ.toCylinder (s, x)) (torusMeasure d) := by
  obtain ⟨M, -, hM⟩ := test_bound φ T
  exact hb.mul_bdd (measurable_slice φ s).aestronglyMeasurable (c := M)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM s hs x)

/-- **`IsBVCylinder ⇒ HasAnisotropicBV`**, for the restrictions through the section. -/
theorem hasAnisotropicBV_of_chal {T : ℝ} (hT : 0 < T) {u : STField d} {Du : STGradient d}
    {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d}
    (h : IsBVCylinder T u Du ν u0 uEnd) :
    HasAnisotropicBV T (fun w => u (cylSecIco d w))
      (fun w => WithLp.toLp 2 (fun i => Du (cylSecIco d w) i)) (signedToTorus d ν) := by
  have hcar : CarriedByCell T ν := h.timeDeriv_carried
  have hτ := variation_signedToTorus_eq_zero hcar
  have hu : Integrable (fun w => u (cylSecIco d w)) (cylinderMeasure d T) :=
    (cylSecIco_integrable_iff (T := T) u).2 h.function_integrable
  have hgi : ∀ i, Integrable (fun w => Du (cylSecIco d w) i) (cylinderMeasure d T) := fun i =>
    (cylSecIco_integrable_iff (T := T) (fun z => Du z i)).2 (h.gradient_integrable i)
  refine ⟨hT, hu, ?_, hτ, ?_, fun i => ⟨hu, hgi i, fun φ => ?_⟩⟩
  · exact memLp_one_iff_integrable.1 (memLp_piLp_iff.2 fun i => memLp_one_iff_integrable.2 (hgi i))
  · intro φ hφ
    have hI := signed_integrable_test hτ φ
    have hG := green_torus_of_chal h φ hI
    have hb0 : φ.toCylinder (T, 0) = 0 := hφ.2 _
    have hb : (∫ x, uEnd (cubeSecIco d x) * φ.toCylinder (T, x) ∂torusMeasure d) = 0 := by
      have : (fun x => uEnd (cubeSecIco d x) * φ.toCylinder (T, x)) = fun _ => 0 := by
        funext x
        have : φ.toCylinder (T, x) = 0 := hφ.2 (torusSection d x)
        rw [this, mul_zero]
      rw [this]; simp
    have ha : (∫ x, u0 (cubeSecIco d x) * φ.toCylinder (0, x) ∂torusMeasure d) = 0 := by
      have : (fun x => u0 (cubeSecIco d x) * φ.toCylinder (0, x)) = fun _ => 0 := by
        funext x
        have : φ.toCylinder (0, x) = 0 := hφ.1 (torusSection d x)
        rw [this, mul_zero]
      rw [this]; simp
    refine ⟨hI, integrable_mul_test hu (φ.timeDeriv_memLp_top T), ?_⟩
    rw [hb, ha] at hG
    linarith
  · obtain ⟨ψ, rfl⟩ := exists_chalTest_eq φ
    have hw := h.weak_gradient ψ i
    have e1 : (∫ z, Du z i * ψ.toFun z ∂cylMeasure T d) =
        ∫ w, Du (cylSecIco d w) i * (chalTest ψ).toCylinder w ∂cylinderMeasure d T := by
      rw [integral_cell_eq (T := T) (fun z => Du z i * ψ.toFun z)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [chalTest_toCylinder]
    have e2 : (∫ z, u z * ψ.spaceGradient z i ∂cylMeasure T d) =
        ∫ w, u (cylSecIco d w) * (chalTest ψ).spaceDeriv i w ∂cylinderMeasure d T := by
      rw [integral_cell_eq (T := T) (fun z => u z * ψ.spaceGradient z i)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [chalTest_spaceDeriv]
    rw [e1, e2] at hw
    exact hw

/-- **`IsBVCylinder ⇒ HasTimeTraces`**, for the restrictions through the section. -/
theorem hasTimeTraces_of_chal {T : ℝ} (hT : 0 < T) {u : STField d} {Du : STGradient d}
    {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d}
    (h : IsBVCylinder T u Du ν u0 uEnd) :
    HasTimeTraces T (fun w => u (cylSecIco d w)) (fun x => u0 (cubeSecIco d x))
      (fun x => uEnd (cubeSecIco d x)) := by
  have hBV := hasAnisotropicBV_of_chal hT h
  have hτ := variation_signedToTorus_eq_zero (h.timeDeriv_carried : CarriedByCell T ν)
  obtain ⟨a₀, b₀, htr, -, hgreen⟩ := bv_time_trace_green _ _ _ hBV
  have ha_int : Integrable (fun x => u0 (cubeSecIco d x)) (torusMeasure d) :=
    (cubeSecIco_integrable_iff u0).2 h.initialTrace_integrable
  have hb_int : Integrable (fun x => uEnd (cubeSecIco d x)) (torusMeasure d) :=
    (cubeSecIco_integrable_iff uEnd).2 h.terminalTrace_integrable
  obtain ⟨-, hu', ha₀, hb₀, hal, hbl⟩ := htr
  have key : ∀ φ : C1PeriodicTest d,
      (∫ x, (b₀ x - uEnd (cubeSecIco d x)) * φ.toCylinder (T, x) ∂torusMeasure d) -
        ∫ x, (a₀ x - u0 (cubeSecIco d x)) * φ.toCylinder (0, x) ∂torusMeasure d = 0 := by
    intro φ
    obtain ⟨hI, -, hbΦ, haΦ, hG⟩ := hgreen φ
    have hG' := green_torus_of_chal h φ hI
    have hb2 := integrable_trace_mul hT hb_int φ (s := T) ⟨hT.le, le_rfl⟩
    have ha2 := integrable_trace_mul hT ha_int φ (s := 0) ⟨le_rfl, hT.le⟩
    simp only [sub_mul]
    rw [integral_sub hbΦ hb2, integral_sub haΦ ha2]
    linarith
  have hbae : b₀ =ᵐ[torusMeasure d] fun x => uEnd (cubeSecIco d x) := by
    have hz := ae_eq_zero_of_integral_smoothPeriodic (hb₀.sub hb_int) (fun ψ => by
      have := key (C1PeriodicTest.separated (fun t => t / T) (contDiff_id.div_const T) ψ)
      simpa [div_self hT.ne'] using this)
    filter_upwards [hz] with x hx
    exact sub_eq_zero.1 hx
  have haae : a₀ =ᵐ[torusMeasure d] fun x => u0 (cubeSecIco d x) := by
    have hz := ae_eq_zero_of_integral_smoothPeriodic (ha₀.sub ha_int) (fun ψ => by
      have := key (C1PeriodicTest.separated (fun t => 1 - t / T)
        (contDiff_const.sub (contDiff_id.div_const T)) ψ)
      simpa [div_self hT.ne'] using this)
    filter_upwards [hz] with x hx
    exact sub_eq_zero.1 hx
  refine ⟨hT, hu', ha_int, hb_int, hal.congr fun r => ?_, hbl.congr fun r => ?_⟩
  · congr 1
    refine setIntegral_congr_fun (measurableSet_Ioo (a := (0:ℝ)) (b := r)) fun t _ => ?_
    refine integral_congr_ae ?_
    filter_upwards [haae] with x hx
    simp only [hx]
  · congr 1
    refine setIntegral_congr_fun (measurableSet_Ioo (a := T - r) (b := T)) fun t _ => ?_
    refine integral_congr_ae ?_
    filter_upwards [hbae] with x hx
    simp only [hx]

end

end Papers.GomesUcer2026
