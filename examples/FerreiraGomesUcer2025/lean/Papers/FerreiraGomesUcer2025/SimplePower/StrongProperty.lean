/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthVariational
import Papers.FerreiraGomesUcer2025.SimplePower.Regularized

/-!
# Strong solution properties of the simple-power variational inequality

Nonnegative density tests give the Hamilton–Jacobi inequality; removing the density
gives complementarity. Both signs of a Sobolev test give the transport equation.
The unregularized case satisfies the challenge's predicates through the cube bridge.
Testing zero and twice the solution yields the energy identity, with integrability
of every term. These consequences of the variational inequality hold for every real
regularization parameter, and hence in particular for nonnegative parameters.

The proofs apply the library theorems of
`MFG.Weak.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian StationaryMFGChallenge.Solutions.Strong
open AnalysisBase.Domains

namespace Papers.FerreiraGomesUcer2025.SimplePower

private instance cubeMeasure_finite_strong (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩


noncomputable section

section

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

/-- A variational solution has nonpositive Hamilton–Jacobi residual almost everywhere. -/
theorem hjb_inequality_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x ≤ 0 :=
  MFG.Weak.PowerGrowth.hjb_inequality_of_vi hmon.toLib hpow.toLib hV hw hvi

/-- The density times the Hamilton–Jacobi residual is integrable and vanishes. -/
theorem hjb_complementarity_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    let f : Field d := fun x => densityRep hpow w x * (valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x)
    Integrable f (cubeMeasure d) ∧ (∀ᵐ x ∂cubeMeasure d, f x = 0) ∧
      (∫ x, f x ∂cubeMeasure d) = 0 :=
  MFG.Weak.PowerGrowth.hjb_complementarity_of_vi hmon.toLib hpow.toLib hV hw hvi

/-- The Hamilton–Jacobi residual vanishes almost everywhere on positive density. -/
theorem hjb_eq_of_density_pos_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hpow w x → valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x = 0 :=
  MFG.Weak.PowerGrowth.hjb_eq_of_density_pos_of_vi hmon.toLib hpow.toLib hV hw hvi

/-- Every Sobolev test satisfies the integrable regularized transport identity. -/
theorem transport_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hpow.α hpow.β))) :
    let f : Field d := fun x =>
      (densityRep hpow w x - 1) * valueRep hpow (0, ν) x +
        dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow (0, ν) x)
    Integrable f (cubeMeasure d) ∧
      (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizerIso
          (gammaBar_gt_one hpow.hα hpow.hβ) w.2 ν = 0 :=
  MFG.Weak.PowerGrowth.transport_of_vi hmon.toLib hpow.toLib hV hw hvi ν

/-- At zero regularization the representatives satisfy the exact challenge predicates. -/
theorem strongSolution_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ A hmon hpow hV w (v - w)) :
    SolutionRegularity hpow.α hpow.β (densityRep hpow w) (valueRep hpow w)
      (gradientRep hpow w) ∧
    IsStrongSolution_HJB V H (gradientRep hpow w) (densityRep hpow w) (valueRep hpow w) ∧
    IsStrongSolution_Transport (JsimpleExt DpH) (gradientRep hpow w) (densityRep hpow w) := by
  have hvi₀ : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV 0 w (v - w) := by
    simpa [regularizedOperator] using hvi
  refine ⟨solutionRegularity_representatives hpow hw, ⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hext_eq_coe_Hfin hmon hpow,
      hjb_inequality_of_vi hmon hpow hV hw hvi₀] with x he hx
    rw [he]
    exact WithTop.coe_le_coe.mpr (by linarith)
  · filter_upwards [hext_eq_coe_Hfin hmon hpow,
      hjb_eq_of_density_pos_of_vi hmon hpow hV hw hvi₀] with x he hx
    intro hm
    rw [he]
    exact congrArg (fun r : ℝ => (r : WithTop ℝ)) (by linarith [hx hm])
  · let := (ofReal_gammaBar_holderConjugate hpow.hα hpow.hβ).symm
    exact (memLp_JsimpleExt hmon.toRegularityH hpow
      (memLp_densityRep hpow w) (memLp_gradientRep hpow w)).integrable
        (ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal (gammaBar hpow.α hpow.β)))
  · intro φ
    obtain ⟨ψ, hψ, hDψ⟩ := exists_smoothPeriodic_of_cube (φ : Field d) φ.smooth φ.periodic
    let ν := AnalysisBase.Sobolev.Torus.ofSmooth
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) ψ
    have hψT : ψ.toTorus = cubeToTorus (φ : Field d) := by
      funext x
      change ψ (torusSection d x) = φ (WithLp.ofLp (torusSection d x))
      simpa only [WithLp.toLp_ofLp] using hψ (WithLp.ofLp (torusSection d x))
    have hDψT (i : Fin d) : ψ.derivToTorus i =
        cubeToTorus (fun x => φ.gradient x i) := by
      funext x
      change partialDeriv i ψ (torusSection d x) =
        φ.gradient (WithLp.ofLp (torusSection d x)) i
      simpa only [WithLp.toLp_ofLp, StationaryMFGChallenge.Periodic.SmoothPeriodic.gradient]
        using hDψ i (WithLp.ofLp (torusSection d x))
    have hv : valueRep hpow (0, ν) =ᵐ[cubeMeasure d] (φ : Field d) := by
      apply (cubeToTorus_ae_eq_iff _ _).mp
      rw [cubeToTorus_valueRep]
      simpa only [hψT] using AnalysisBase.Sobolev.Torus.value_ofSmooth
        (ENNReal.ofReal (gammaBar hpow.α hpow.β)) ψ
    have hgrad (i : Fin d) : (fun x => gradientRep hpow (0, ν) x i) =ᵐ[cubeMeasure d]
        (fun x => φ.gradient x i) := by
      apply (cubeToTorus_ae_eq_iff _ _).mp
      rw [cubeToTorus_gradientRep]
      simpa only [hDψT] using AnalysisBase.Sobolev.Torus.gradient_ofSmooth
        (ENNReal.ofReal (gammaBar hpow.α hpow.β)) ψ i
    have hg : gradientRep hpow (0, ν) =ᵐ[cubeMeasure d] φ.gradient := by
      filter_upwards [ae_all_iff.mpr hgrad] with x hx
      exact funext hx
    have ht := (transport_of_vi hmon hpow hV hw hvi₀ ν).2
    simp only [zero_mul, add_zero] at ht
    calc
      _ = ∫ x, (densityRep hpow w x - 1) * valueRep hpow (0, ν) x +
          dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
            (gradientRep hpow (0, ν) x) ∂cubeMeasure d := by
        apply integral_congr_ae
        filter_upwards [hv, hg] with x hv hg
        rw [hv, hg]
      _ = 0 := ht

/-- Each of the four terms in the energy identity is integrable for every admissible pair. -/
theorem integrable_energy_terms (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    Integrable (valueRep hpow w) (cubeMeasure d) ∧
    Integrable (fun x => densityRep hpow w x *
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x)) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow w x)) (cubeMeasure d) ∧
    Integrable (fun x => V x * densityRep hpow w x) (cubeMeasure d) :=
  MFG.Weak.PowerGrowth.integrable_energy_terms hmon.toLib hpow.toLib hV hw

/-- The finite energy integral plus the value-function regularizer energy is zero. -/
theorem energy_identity_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    let f : Field d := fun x => -valueRep hpow w x - densityRep hpow w x *
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) +
      dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow w x) + V x * densityRep hpow w x
    Integrable f (cubeMeasure d) ∧
      0 = (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizerIso
          (gammaBar_gt_one hpow.hα hpow.hβ) w.2 w.2 :=
  MFG.Weak.PowerGrowth.energy_identity_of_vi hmon.toLib hpow.toLib hV hw hvi

end

end

end Papers.FerreiraGomesUcer2025.SimplePower
