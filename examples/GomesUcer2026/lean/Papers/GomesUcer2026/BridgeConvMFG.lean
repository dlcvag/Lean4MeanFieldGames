/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderRn
import Papers.GomesUcer2026.BridgeConvVI
import Papers.GomesUcer2026.StrongDefs
import Papers.GomesUcer2026.Spec.Definitions

/-!
# `IsMFGSolutionCyl ⇒ IsMFGSolution`

The conclusion of the second theorem, from the library's cylinder notion to the challenge's, for
the original challenge functions `m u Du ν u0 uEnd` and their restrictions through the section
(`m ∘ cylSecIco`, ..., `signedToTorus d ν`). The challenge's `value_bv` is the hypothesis
`IsVISolution.value_bv` itself. Everything else is a dictionary between the two models:

* the pointwise dictionary for the data `Data.ofChallenge` at a torus point `w` with
  `m (cylSecIco w) ≥ 0`: `G = toLp ∘ DpH`, `H = Hc`, `inner = dotProduct`
  (`ofChallenge_G_apply`, `ofChallenge_H_apply`);
* the density `timeDerivAC ν` of `ν` against `volume` read through the section is the density of
  `signedToTorus d ν` against the cylinder measure (`rnDeriv_signedToCube`), and the singular
  parts have the same sign (`singularPartNonneg_signedToCube_iff`);
* the integrals over the cell cylinder are the integrals over the torus cylinder of the
  integrand read through the section (`integral_cell_eq`), and over the cube those over the
  torus (`cubeQ_integral`);
* the spatial gradient of the terminal datum: the lift `D.uT` of `uT` has
  `testGradient D.uT w = toLp (classicalGradient uT (cubeSecIco w.2))`.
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

section Dictionary

variable {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
  (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : Field d)
  (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
  (hpow : HypothesisPowerGrowth T Hc DpH)

theorem ofChallenge_G_apply (w : Q d) (p : Fin d → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).G w (WithLp.toLp 2 p) (Real.toNNReal x) =
      WithLp.toLp 2 (DpH (cylSecIco d w) p x) := by
  change WithLp.toLp 2 (DpH (cylSecIco d w) _ _) = _
  rw [Real.coe_toNNReal _ hx]

theorem ofChallenge_H_apply (w : Q d) (p : Fin d → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).H w (WithLp.toLp 2 p) (Real.toNNReal x) =
      Hc (cylSecIco d w) p x := by
  change Hc (cylSecIco d w) _ _ = _
  rw [Real.coe_toNNReal _ hx]

end Dictionary

/-- The spatial gradient of a time-independent test function is the classical gradient of its
profile. -/
theorem spaceGradient_timeIndep {uT : Field d} (hc : ContDiff ℝ 1 uT) (ψ : TestFunction d)
    (hψ : ∀ p, ψ.toFun p = uT p.2) (z : SpaceTime d) (i : Fin d) :
    ψ.spaceGradient z i = classicalGradient uT z.2 i := by
  have hfun : ψ.toFun = fun p => uT p.2 := funext hψ
  have hd : DifferentiableAt ℝ uT z.2 := (hc.differentiable (by decide)) z.2
  have h1 : HasFDerivAt (fun p : SpaceTime d => uT p.2)
      ((fderiv ℝ uT z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Point d))) z :=
    hd.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Point d) (p := z))
  unfold TestFunction.spaceGradient classicalGradient
  rw [hfun, h1.fderiv]
  rfl

theorem testGradient_chalTest (ψ : TestFunction d) (w : Q d) :
    testGradient (chalTest ψ) w = WithLp.toLp 2 (ψ.spaceGradient (cylSecIco d w)) := by
  unfold testGradient
  congr 1
  funext i
  exact chalTest_spaceDeriv ψ i w

/-- **`IsMFGSolutionCyl ⇒ IsMFGSolution`**, for the original challenge functions, given that
`(m,u)` is a VI-solution (which supplies `value_bv`, hence the carrying of `ν` by the cell). -/
theorem isMFGSolution_of_lean {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : Field d)
    (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
    (hpow : HypothesisPowerGrowth T Hc DpH)
    [Fact (1 ≤ ENNReal.ofReal hpow.β)] [Fact (1 ≤ ENNReal.ofReal (gamma hpow.α hpow.β))]
    {m u : STField d} {Du : STGradient d} {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d}
    (hbv : IsBVCylinder T u Du ν u0 uEnd)
    (hsol : IsMFGSolutionCyl (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow)
      (fun w => m (cylSecIco d w)) (fun w => u (cylSecIco d w))
      (fun w => WithLp.toLp 2 (fun i => Du (cylSecIco d w) i)) (signedToTorus d ν)
      (fun x => u0 (cubeSecIco d x)) (fun x => uEnd (cubeSecIco d x))) :
    IsMFGSolution T Hc DpH m₀ uT m u Du ν u0 uEnd := by
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow with hD
  have hT : 0 < T := hset.horizon_pos
  have hcar : CarriedByCell T ν := hbv.timeDeriv_carried
  have hτ := variation_signedToTorus_eq_zero hcar
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  set τ := signedToTorus d ν with hτdef
  set μ' := cylinderMeasure d T with hμ'
  have hm0 : ∀ᵐ w ∂μ', 0 ≤ m (cylSecIco d w) := hsol.density_nonneg
  have hrn : ∀ᵐ w ∂μ', τ.rnDeriv μ' w = timeDerivAC ν (cylSecIco d w) := by
    have h := rnDeriv_signedToCube (T := T) τ hτ
    rw [hνeq] at h
    filter_upwards [h] with w hw
    exact hw.symm
  have hsing : ∀ A : Set (SpaceTime d), MeasurableSet A →
      0 ≤ ν.singularPart (volume : Measure (SpaceTime d)) A := by
    have h := (singularPartNonneg_signedToCube_iff (T := T) τ hτ).2 hsol.hj_singular_nonneg
    rw [hνeq] at h
    exact h
  -- the energy integrand and the Hamilton-Jacobi residual, pointwise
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
  refine ⟨(cylSecIco_integrable_iff (T := T) m).1 hsol.density_integrable,
    (cylSecIco_ae_iff (T := T) (fun z => 0 ≤ m z)).1 hm0, hbv, ?_, ?_, hsing, ?_, ?_, ?_, ?_, ?_⟩
  · -- flux
    intro i
    have h1 := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).integrable_comp hsol.flux_integrable
    have h2 : Integrable (fun w => (fun z => m z * DpH z (Du z) (m z) i) (cylSecIco d w)) μ' := by
      refine h1.congr ?_
      filter_upwards [hflux] with w hw
      change (m (cylSecIco d w) • D.G w (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))
        (Real.toNNReal (m (cylSecIco d w)))) i =
          m (cylSecIco d w) * DpH (cylSecIco d w) (Du (cylSecIco d w)) (m (cylSecIco d w)) i
      rw [hw]
      simp
    exact (cylSecIco_integrable_iff (T := T) (fun z => m z * DpH z (Du z) (m z) i)).1 h2
  · -- energy integrability
    have h2 : Integrable (fun w => (fun z => m z * (timeDerivAC ν z -
        DpH z (Du z) (m z) ⬝ Du z)) (cylSecIco d w)) μ' := by
      refine hsol.energy_integrable.congr ?_
      filter_upwards [hrn, hflux] with w h1 h3
      rw [h1, h3, dotProduct_eq_inner]
    exact (cylSecIco_integrable_iff (T := T) (fun z => m z * (timeDerivAC ν z -
        DpH z (Du z) (m z) ⬝ Du z))).1 h2
  · -- hj_le
    refine (cylSecIco_ae_iff (T := T)
      (fun z => -(timeDerivAC ν z) + Hc z (Du z) (m z) ≤ 0)).1 ?_
    filter_upwards [hres, hsol.hj_le] with w h1 h2
    rw [← h1]
    exact h2
  · -- hj_eq
    refine (cylSecIco_ae_iff (T := T)
      (fun z => 0 < m z → -(timeDerivAC ν z) + Hc z (Du z) (m z) = 0)).1 ?_
    filter_upwards [hres, hsol.hj_eq] with w h1 h2 hpos
    rw [← h1]
    exact h2 hpos
  · -- transport
    intro φ hφ
    have hvan : ∀ x, (chalTest φ).toCylinder (T, x) = 0 := fun x => by
      rw [chalTest_toCylinder]
      exact hφ _
    have h := hsol.transport (chalTest φ) hvan
    have eL : (∫ z, m z * (-(φ.timeDeriv z) + DpH z (Du z) (m z) ⬝ φ.spaceGradient z)
        ∂cylMeasure T d) = ∫ w, m (cylSecIco d w) * (-((chalTest φ).timeDeriv w) +
          inner ℝ (D.G w (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i))
            (Real.toNNReal (m (cylSecIco d w)))) (testGradient (chalTest φ) w)) ∂μ' := by
      rw [integral_cell_eq (T := T)
        (fun z => m z * (-(φ.timeDeriv z) + DpH z (Du z) (m z) ⬝ φ.spaceGradient z))]
      refine integral_congr_ae ?_
      filter_upwards [hflux] with w hw
      rw [hw, testGradient_chalTest, chalTest_timeDeriv, ← dotProduct_eq_inner]
    have eR : (∫ x, m₀ x * φ.toFun (0, x) ∂cubeMeasure d) =
        ∫ x, D.m₀ x * (chalTest φ).toCylinder (0, x) ∂torusMeasure d := by
      rw [← cubeQ_integral (fun x => D.m₀ x * (chalTest φ).toCylinder (0, x))]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_cubeIco d)] with x hx
      have h1 : (chalTest φ).toCylinder (0, cubeQ d x) = φ.toFun (0, x) :=
        chalTest_toCylinder_cylQ φ (0, x)
      change _ = m₀ (cubeSecIco d (cubeQ d x)) * (chalTest φ).toCylinder (0, cubeQ d x)
      rw [h1, cubeSecIco_cubeQ_of_mem hx]
    rw [eL, eR]
    exact h
  · -- terminal_le
    have h := (cubeQ_ae_iff (fun x => uEnd (cubeSecIco d x) ≤ terminalValue D x)).2
      hsol.terminal_le
    filter_upwards [h, ae_restrict_mem (measurableSet_cubeIco d)] with x hx hxm
    rw [terminalValue_ofChallenge, cubeSecIco_cubeQ_of_mem hxm] at hx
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
    rw [eL]
    rw [eR] at h
    exact h

end

end Papers.GomesUcer2026
