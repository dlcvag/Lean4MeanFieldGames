/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.StrongIsWeak
import Papers.GomesUcer2026.BridgeMaxToLean
import Papers.GomesUcer2026.BridgeVI

/-!
# MFG-solutions are VI-solutions, on the cube model

Lemma `strong.is.weak` of the paper for the definitions of the challenge, under Assumptions 1
and 2 and the bounds `integrability.further.m`, `.du`, `.ut` and `.mdu`.

* `variational_congr`: the variational inequality depends on `m`, `Du` and the traces only through
  their values almost everywhere on the cylinder and the cube;
* `isVISolution_of_isMFGSolution`: the lemma, carried over from `strong_is_weak_cyl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-- `IsVISolution` does not depend on the representatives of `m`, `Du` and the traces. -/
theorem variational_congr {T : ℝ} {H : SpaceTime d → Point d → ℝ → ℝ}
    {DpH : SpaceTime d → Point d → ℝ → Point d} {m₀ uT : Field d} {m m' u u' : STField d}
    {Du Du' : STGradient d} {ν : SignedMeasure (SpaceTime d)} {u0 u0' uEnd uEnd' : Field d}
    (h : IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd)
    (hbv : IsBVCylinder T u' Du' ν u0' uEnd')
    (hm : m =ᵐ[cylMeasure T d] m') (hDu : Du =ᵐ[cylMeasure T d] Du')
    (h0 : u0 =ᵐ[cubeMeasure d] u0') (hT : uEnd =ᵐ[cubeMeasure d] uEnd') :
    IsVISolution T H DpH m₀ uT m' u' Du' ν u0' uEnd' := by
  refine ⟨h.density_integrable.congr hm, ?_, hbv, fun μ υ hp => ?_⟩
  · filter_upwards [h.density_nonneg, hm] with z h1 h2
    rwa [← h2]
  obtain ⟨h1, h2, h3⟩ := h.variational μ υ hp
  have he : viIntegrand H DpH m Du μ υ =ᵐ[cylMeasure T d] viIntegrand H DpH m' Du' μ υ := by
    filter_upwards [hm, hDu] with z e1 e2
    simp only [viIntegrand, e1, e2]
  refine ⟨h1.congr he, h2.congr ?_, fun hi => ?_⟩
  · filter_upwards [he] with z hz
    rw [hz]
  · have h4 := h3 (hi.congr he.symm)
    have e1 : (∫ x, m₀ x * (υ (0, x) - u0 x) ∂cubeMeasure d) =
        ∫ x, m₀ x * (υ (0, x) - u0' x) ∂cubeMeasure d :=
      integral_congr_ae (h0.mono fun x hx => by simp only [hx])
    have e2 : (∫ x, μ (T, x) * (uT x - uEnd x) ∂cubeMeasure d) =
        ∫ x, μ (T, x) * (uT x - uEnd' x) ∂cubeMeasure d :=
      integral_congr_ae (hT.mono fun x hx => by simp only [hx])
    rwa [integral_congr_ae he, e1, e2] at h4

/-- **Lemma `strong.is.weak` for the definitions of the challenge**: an MFG-solution with the
first four integrability bounds is a VI-solution, with the same derivative data. -/
theorem isVISolution_of_isMFGSolution {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : Field d)
    (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
    (hpow : HypothesisPowerGrowth T Hc DpH)
    {m u : STField d} {Du : STGradient d} {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d}
    (hsol : IsMFGSolution T Hc DpH m₀ uT m u Du ν u0 uEnd)
    (hreg : SolutionRegularity T hpow.α hpow.β m Du ν) :
    IsVISolution T Hc DpH m₀ uT m u Du ν u0 uEnd := by
  have hg1 : 1 < gamma hpow.α hpow.β := by
    have := bp_gt_one hpow.hβ
    unfold gamma
    nlinarith [hpow.hα]
  have : Fact (1 ≤ ENNReal.ofReal hpow.β) := ⟨ENNReal.one_le_ofReal.2 hpow.hβ.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (gamma hpow.α hpow.β)) := ⟨ENNReal.one_le_ofReal.2 hg1.le⟩
  have hcar : CarriedByCell T ν := hsol.value_bv.timeDeriv_carried
  have hα0 : 0 ≤ hpow.α := by linarith [hpow.hα]
  have h1 := isMFGSolutionCyl_of_chal Hc DpH m₀ uT hset hmon hpow hsol
  have h4 := fourBounds_of_chal hα0 hcar hsol.density_nonneg hreg
  have h := isVISolution_of_lean Hc DpH m₀ uT hset hmon hpow (strong_is_weak_cyl _ h1 h4)
  rw [signedToCube_signedToTorus hcar] at h
  have hz : ∀ᵐ z ∂cylMeasure T d, cylSecIco d (cylQ d z) = z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_cubeIco d))] with z hz
    exact cylSecIco_cylQ_of_mem hz
  have hx : ∀ᵐ x ∂cubeMeasure d, cubeSecIco d (cubeQ d x) = x := by
    filter_upwards [ae_restrict_mem (measurableSet_cubeIco d)] with x hx
    exact cubeSecIco_cubeQ_of_mem hx
  refine variational_congr h hsol.value_bv ?_ ?_ ?_ ?_
  · filter_upwards [hz] with z h'
    exact congrArg m h'
  · filter_upwards [hz] with z h'
    exact congrArg Du h'
  · filter_upwards [hx] with x h'
    exact congrArg u0 h'
  · filter_upwards [hx] with x h'
    exact congrArg uEnd h'

end

end Papers.GomesUcer2026
