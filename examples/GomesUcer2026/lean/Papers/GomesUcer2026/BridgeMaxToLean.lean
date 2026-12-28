/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.BridgeMaxCongr
import Papers.GomesUcer2026.BridgeConvMFG
import Papers.GomesUcer2026.BridgeConvBV
import Papers.GomesUcer2026.BridgeConvReg
import Papers.GomesUcer2026.BridgeConvHJ
import Papers.GomesUcer2026.BridgeVI
import Papers.GomesUcer2026.MaximalDefs

/-!
# The classes, Challenge to Lean

For the data `D = Data.ofChallenge ..` and the restrictions through the section
(`m ∘ cylSecIco`, `u ∘ cylSecIco`, `toLp ∘ Du ∘ cylSecIco`, `signedToTorus ν`,
`u0 ∘ cubeSecIco`, `uEnd ∘ cubeSecIco`):

* `isMFGSolutionCyl_of_chal`: `IsMFGSolution ⇒ IsMFGSolutionCyl`, the converse of
  `isMFGSolution_of_lean`, field by field;
* `valueClass_to_lean`: `u ∈ 𝒰(m)` gives `u ∘ cylSecIco ∈ 𝒰_Lean(m ∘ cylSecIco)`;
* `subsolution_to_lean`: `u ∈ 𝒮(m)` gives `u ∘ cylSecIco ∈ 𝒮_Lean(m ∘ cylSecIco)`, for `m ≥ 0`
  almost everywhere.

Piece of `docs/proposals/GU-BRIDGE-4.md`, Section 3.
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

section Dict

variable {T : ℝ} {ν : SignedMeasure (SpaceTime d)}

/-- The density of `signedToTorus ν` against the cylinder measure, read through the section, is
the density `timeDerivAC ν` of `ν` against Lebesgue measure. -/
theorem rnDeriv_signedToTorus_dict (hcar : CarriedByCell T ν) :
    ∀ᵐ w ∂cylinderMeasure d T, (signedToTorus d ν).rnDeriv (cylinderMeasure d T) w =
      timeDerivAC ν (cylSecIco d w) := by
  have hτ := variation_signedToTorus_eq_zero hcar
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  have h := rnDeriv_signedToCube (T := T) (signedToTorus d ν) hτ
  rw [hνeq] at h
  filter_upwards [h] with w hw
  exact hw.symm

/-- The singular part of `signedToTorus ν` is nonnegative if that of `ν` is. -/
theorem singularPartNonneg_signedToTorus (hcar : CarriedByCell T ν) (h : SingularPartNonneg ν) :
    ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ (signedToTorus d ν).singularPart (cylinderMeasure d T) A := by
  have hτ := variation_signedToTorus_eq_zero hcar
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  have h' := (singularPartNonneg_signedToCube_iff (T := T) (signedToTorus d ν) hτ).1
  rw [hνeq] at h'
  exact h' h

end Dict

section ToLean

variable {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
  (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
  (hpow : HypothesisPowerGrowth T Hc DpH)
  [Fact (1 ≤ ENNReal.ofReal hpow.β)] [Fact (1 ≤ ENNReal.ofReal (gamma hpow.α hpow.β))]

include hset hmon in
/-- **`IsMFGSolution ⇒ IsMFGSolutionCyl`**, the converse of `isMFGSolution_of_lean`. -/
theorem isMFGSolutionCyl_of_chal {m u : STField d} {Du : STGradient d}
    {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d}
    (hsol : IsMFGSolution T Hc DpH m₀ uT m u Du ν u0 uEnd) :
    IsMFGSolutionCyl (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow)
      (fun w => m (cylSecIco d w)) (fun w => u (cylSecIco d w))
      (fun w => WithLp.toLp 2 (fun i => Du (cylSecIco d w) i)) (signedToTorus d ν)
      (fun x => u0 (cubeSecIco d x)) (fun x => uEnd (cubeSecIco d x)) := by
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow with hD
  have hT : 0 < T := hset.horizon_pos
  have hbv := hsol.value_bv
  have hcar : CarriedByCell T ν := hbv.timeDeriv_carried
  set τ := signedToTorus d ν with hτdef
  set μ' := cylinderMeasure d T with hμ'
  have hm0 : ∀ᵐ w ∂μ', 0 ≤ m (cylSecIco d w) :=
    (cylSecIco_ae_iff (T := T) (fun z => 0 ≤ m z)).2 hsol.density_nonneg
  have hrn : ∀ᵐ w ∂μ', τ.rnDeriv μ' w = timeDerivAC ν (cylSecIco d w) :=
    rnDeriv_signedToTorus_dict hcar
  have hres : ∀ᵐ w ∂μ', -(τ.rnDeriv μ' w) + D.H w (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))
        (Real.toNNReal (m (cylSecIco d w))) =
      -(timeDerivAC ν (cylSecIco d w)) + Hc (cylSecIco d w) (Du (cylSecIco d w))
        (m (cylSecIco d w)) := by
    filter_upwards [hrn, hm0] with w h1 h2
    rw [h1, ofChallenge_H_apply Hc DpH m₀ uT hset hmon hpow w _ h2]
  have hflux : ∀ᵐ w ∂μ', D.G w (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))
        (Real.toNNReal (m (cylSecIco d w))) =
      WithLp.toLp 2 (DpH (cylSecIco d w) (Du (cylSecIco d w)) (m (cylSecIco d w))) := by
    filter_upwards [hm0] with w h2
    exact ofChallenge_G_apply Hc DpH m₀ uT hset hmon hpow w _ h2
  refine ⟨(cylSecIco_integrable_iff (T := T) m).2 hsol.density_integrable, hm0,
    hasAnisotropicBV_of_chal hT hbv, hasTimeTraces_of_chal hT hbv, ?_, ?_,
    singularPartNonneg_signedToTorus hcar hsol.hj_singular_nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · -- flux
    refine integrable_piLp_iff.2 fun i => ?_
    have h2 := (cylSecIco_integrable_iff (T := T)
      (fun z => m z * DpH z (Du z) (m z) i)).2 (hsol.flux_integrable i)
    refine h2.congr ?_
    filter_upwards [hflux] with w hw
    change m (cylSecIco d w) * DpH (cylSecIco d w) (Du (cylSecIco d w)) (m (cylSecIco d w)) i =
      (m (cylSecIco d w) • D.G w (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))
        (Real.toNNReal (m (cylSecIco d w)))) i
    rw [hw]
    simp
  · -- energy integrability
    have h2 := (cylSecIco_integrable_iff (T := T) (fun z => m z * (timeDerivAC ν z -
        DpH z (Du z) (m z) ⬝ Du z))).2 hsol.energy_integrable
    refine h2.congr ?_
    filter_upwards [hrn, hflux] with w h1 h3
    change m (cylSecIco d w) * (timeDerivAC ν (cylSecIco d w) -
        DpH (cylSecIco d w) (Du (cylSecIco d w)) (m (cylSecIco d w)) ⬝ Du (cylSecIco d w)) =
      m (cylSecIco d w) * (τ.rnDeriv μ' w -
      inner ℝ (D.G w (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))
        (Real.toNNReal (m (cylSecIco d w)))) (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i)))
    rw [h1, h3, dotProduct_eq_inner]
  · -- hj_le
    have h := (cylSecIco_ae_iff (T := T)
      (fun z => -(timeDerivAC ν z) + Hc z (Du z) (m z) ≤ 0)).2 hsol.hj_le
    filter_upwards [hres, h] with w h1 h2
    rw [h1]
    exact h2
  · -- hj_eq
    have h := (cylSecIco_ae_iff (T := T)
      (fun z => 0 < m z → -(timeDerivAC ν z) + Hc z (Du z) (m z) = 0)).2 hsol.hj_eq
    filter_upwards [hres, h] with w h1 h2 hpos
    rw [h1]
    exact h2 hpos
  · -- transport
    intro φ hφ
    obtain ⟨ψ, rfl⟩ := exists_chalTest_eq φ
    have hvan : ∀ x, ψ (T, x) = 0 := fun x => by
      have h1 := chalTest_toCylinder_cylQ ψ (T, x)
      rw [← h1]
      exact hφ _
    have h := hsol.transport ψ hvan
    have eL : (∫ z, m z * (-(ψ.timeDeriv z) + DpH z (Du z) (m z) ⬝ ψ.spaceGradient z)
        ∂cylMeasure T d) = ∫ w, m (cylSecIco d w) * (-((chalTest ψ).timeDeriv w) +
          inner ℝ (D.G w (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))
            (Real.toNNReal (m (cylSecIco d w)))) (testGradient (chalTest ψ) w)) ∂μ' := by
      rw [integral_cell_eq (T := T)
        (fun z => m z * (-(ψ.timeDeriv z) + DpH z (Du z) (m z) ⬝ ψ.spaceGradient z))]
      refine integral_congr_ae ?_
      filter_upwards [hflux] with w hw
      rw [hw, testGradient_chalTest, chalTest_timeDeriv, ← dotProduct_eq_inner]
    have eR : (∫ x, m₀ x * ψ.toFun (0, x) ∂cubeMeasure d) =
        ∫ x, D.m₀ x * (chalTest ψ).toCylinder (0, x) ∂torusMeasure d := by
      rw [← cubeQ_integral (fun x => D.m₀ x * (chalTest ψ).toCylinder (0, x))]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_cubeIco d)] with x hx
      have h1 : (chalTest ψ).toCylinder (0, cubeQ d x) = ψ.toFun (0, x) :=
        chalTest_toCylinder_cylQ ψ (0, x)
      change _ = m₀ (cubeSecIco d (cubeQ d x)) * (chalTest ψ).toCylinder (0, cubeQ d x)
      rw [h1, cubeSecIco_cubeQ_of_mem hx]
    rw [← eL, ← eR]
    exact h
  · -- terminal_le
    have h := (cubeSecIco_ae_iff (fun x => uEnd x ≤ uT x)).2 hsol.terminal_le
    filter_upwards [h] with x hx
    rw [terminalValue_ofChallenge]
    exact hx
  · -- energy_ineq
    have h := hsol.energy_ineq
    set ψT : TestFunction d := ⟨fun p => uT p.2, hset.terminal_contDiff.comp contDiff_snd,
      fun k t x => hset.terminal_periodic k x⟩ with hψT
    have hch : chalTest ψT = D.uT := rfl
    have eL : (∫ x, m₀ x * (uT x - u0 x) ∂cubeMeasure d) =
        ∫ x, D.m₀ x * (terminalValue D x - u0 (cubeSecIco d x)) ∂torusMeasure d := by
      rw [← cubeQ_integral (fun x => D.m₀ x * (terminalValue D x - u0 (cubeSecIco d x)))]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_cubeIco d)] with x hx
      have h2 : terminalValue D (cubeQ d x) = uT x := by
        rw [terminalValue_ofChallenge, cubeSecIco_cubeQ_of_mem hx]
      change _ = m₀ (cubeSecIco d (cubeQ d x)) *
        (terminalValue D (cubeQ d x) - u0 (cubeSecIco d (cubeQ d x)))
      rw [h2, cubeSecIco_cubeQ_of_mem hx]
    have eR : (∫ w, m (cylSecIco d w) * (τ.rnDeriv μ' w +
        inner ℝ (D.G w (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))
          (Real.toNNReal (m (cylSecIco d w)))) (testGradient D.uT w -
            WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))) ∂μ') =
        ∫ z, m z * (timeDerivAC ν z + DpH z (Du z) (m z) ⬝
          (classicalGradient uT z.2 - Du z)) ∂cylMeasure T d := by
      rw [integral_cell_eq (T := T) (fun z => m z * (timeDerivAC ν z + DpH z (Du z) (m z) ⬝
          (classicalGradient uT z.2 - Du z)))]
      refine integral_congr_ae ?_
      filter_upwards [hrn, hflux] with w h1 h3
      have hg : testGradient D.uT w - (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i) : E d) =
          WithLp.toLp 2 (classicalGradient uT (cylSecIco d w).2 - Du (cylSecIco d w)) := by
        rw [← hch, testGradient_chalTest]
        ext i
        simp only [PiLp.sub_apply, Pi.sub_apply]
        rw [spaceGradient_timeIndep hset.terminal_contDiff ψT (fun p => rfl)]
      rw [h1, h3, hg, ← dotProduct_eq_inner]
    rw [← eL, eR]
    exact h

end ToLean

end

end Papers.GomesUcer2026
