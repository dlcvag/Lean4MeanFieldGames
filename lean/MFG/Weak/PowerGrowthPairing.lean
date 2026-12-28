/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthSpace
import MFG.Systems.PowerGrowthBoundary
import AnalysisBase.Spec.Monotone.Basic

/-!
# The pairing formula behind the power-growth operator

The three coefficients of the mean-field game operator have the conjugate exponents needed for
continuous `Lp` pairings. Pulling these pairings back along the density, value and gradient
projections gives, for each `w` in the nonnegative cone, a continuous linear functional whose
value at every test pair is the operator's single cube integral.

* `MFG.Weak.PowerGrowth.cube_pairing_eq_integral`: a native `Lp` pairing is a cube integral.
* `MFG.Weak.PowerGrowth.integrable_operator_terms`, `integrable_operator_integrand`: every
  integral in the formula is finite.
* `MFG.Weak.PowerGrowth.exists_operator_functional`: the formula is a continuous linear
  functional of the test pair. `MFG.Spec.Weak.PowerGrowthOperator` defines the operator `A` from it.

These results moved unchanged from `MFG.Weak.PowerGrowthOperator`.
-/

open MeasureTheory Filter Set
open scoped BigOperators ENNReal
open MFG.Systems.PowerGrowth AnalysisBase.Domains

namespace MFG.Weak.PowerGrowth

noncomputable section

private instance cubeMeasure_finite_operator (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- A native continuous `Lp` pairing agrees with its cube integral. -/
theorem cube_pairing_eq_integral {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f g : Field d} (hf : MemLpPer p f) (v : Lp ℝ q (torusMeasure d))
    (hg : cubeToTorus g = (v : UnitAddTorus (Fin d) → ℝ)) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d) p q
      (((cubeToTorus_memLp_iff f p).mpr hf).toLp (cubeToTorus f)) v =
        ∫ x, f x * g x ∂cubeMeasure d := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  calc
    _ = ∫ x, cubeToTorus f x * v x ∂torusMeasure d := by
      exact integral_congr_ae ((MemLp.coeFn_toLp _).mul (ae_eq_refl v))
    _ = ∫ x, cubeToTorus (fun y => f y * g y) x ∂torusMeasure d := by
      rw [cubeToTorus_mul, hg]
    _ = _ := cubeToTorus_integral _

/-- The density coefficient belongs to the dual density space. -/
theorem memLp_densityCoefficient {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β))
      (fun x => -valueRep hpow w x -
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) := by
  exact ((memLp_valueRep_densityDual hpow w).neg.sub
    (memLp_Hfin hmon hpow (memLp_densityRep hpow w)
      (memLp_gradientRep hpow w) (densityRep_nonneg hpow hw))).add hV

/-- Each of the three terms defining the operator is integrable. -/
theorem integrable_operator_terms {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    Integrable (fun x => (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x)) (cubeMeasure d) ∧
    Integrable (fun x => (densityRep hpow w x - 1) * valueRep hpow z x)
      (cubeMeasure d) := by
  let := (ofReal_betaBar_holderConjugate hpow.hβ).symm
  let := (ofReal_gammaBar_holderConjugate hpow.hα hpow.hβ).symm
  refine ⟨(memLp_densityCoefficient hmon hpow hV hw).integrable_mul
    (memLp_densityRep hpow z), integrable_simpleFlux_dotProduct hmon.toRegularityH hpow
      (memLp_densityRep hpow w) (memLp_gradientRep hpow w)
      (memLp_gradientRep hpow z), ?_⟩
  exact ((memLp_densityRep_gradientDual hpow w).sub (memLp_const 1)).integrable_mul
    (memLp_valueRep hpow z)

/-- The full formula is integrable, so none of its integrals is a totalized junk value. -/
theorem integrable_operator_integrand {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    Integrable (fun x => (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x +
      dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x) +
      (densityRep hpow w x - 1) * valueRep hpow z x) (cubeMeasure d) := by
  obtain ⟨h₁, h₂, h₃⟩ := integrable_operator_terms hmon hpow hV hw z
  exact (h₁.add h₂).add h₃

/-- The integral formula defines a bounded linear functional in the test pair. -/
theorem exists_operator_functional {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    ∃ L : StrongDual ℝ (X hpow), ∀ z : X hpow,
      L z = ∫ x, (-valueRep hpow w x -
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
          densityRep hpow z x +
        dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow z x) +
        (densityRep hpow w x - 1) * valueRep hpow z x ∂cubeMeasure d := by
  let := (ofReal_betaBar_holderConjugate hpow.hβ).symm
  let := (ofReal_gammaBar_holderConjugate hpow.hα hpow.hβ).symm
  let : Fact (1 ≤ ENNReal.ofReal (betaBar' hpow.β)) :=
    ⟨ENNReal.one_le_ofReal.mpr (betaBar'_gt_one hpow.hβ).le⟩
  let : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) :=
    ⟨ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal (gammaBar hpow.α hpow.β))⟩
  let f : Field d := fun x => -valueRep hpow w x -
    Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x
  let j : Fin d → Field d := fun i x =>
    simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x) i
  let k : Field d := fun x => densityRep hpow w x - 1
  have hf := memLp_densityCoefficient hmon hpow hV hw
  have hj (i : Fin d) := memLp_simpleFlux_component hmon.toRegularityH hpow
    (memLp_densityRep hpow w) (memLp_gradientRep hpow w) i
  have hk : MemLpPer (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) k :=
    (memLp_densityRep_gradientDual hpow w).sub (memLp_const 1)
  let F : StrongDual ℝ (X hpow) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d)
      (ENNReal.ofReal (betaBar' hpow.β)) (ENNReal.ofReal (betaBar hpow.β))
      (((cubeToTorus_memLp_iff f _).mpr hf).toLp (cubeToTorus f))).comp
        (ContinuousLinearMap.fst ℝ _ _)
  let J (i : Fin d) : StrongDual ℝ (X hpow) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β)))
      (ENNReal.ofReal (gammaBar hpow.α hpow.β))
      (((cubeToTorus_memLp_iff (j i) _).mpr (hj i)).toLp (cubeToTorus (j i)))).comp
        ((AnalysisBase.Sobolev.Torus.gradient i).comp (ContinuousLinearMap.snd ℝ _ _))
  let M : StrongDual ℝ (X hpow) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β)))
      (ENNReal.ofReal (gammaBar hpow.α hpow.β))
      (((cubeToTorus_memLp_iff k _).mpr hk).toLp (cubeToTorus k))).comp
        (AnalysisBase.Sobolev.Torus.value.comp (ContinuousLinearMap.snd ℝ _ _))
  refine ⟨F + (∑ i : Fin d, J i) + M, ?_⟩
  intro z
  have hF : F z = ∫ x, f x * densityRep hpow z x ∂cubeMeasure d :=
    cube_pairing_eq_integral hf z.1 (cubeToTorus_densityRep hpow z)
  have hJ (i : Fin d) : J i z =
      ∫ x, j i x * gradientRep hpow z x i ∂cubeMeasure d :=
    cube_pairing_eq_integral (hj i) (AnalysisBase.Sobolev.Torus.gradient i z.2)
      (cubeToTorus_gradientRep hpow z i)
  have hM : M z = ∫ x, k x * valueRep hpow z x ∂cubeMeasure d :=
    cube_pairing_eq_integral hk (AnalysisBase.Sobolev.Torus.value z.2)
      (cubeToTorus_valueRep hpow z)
  obtain ⟨h₁, h₂, h₃⟩ := integrable_operator_terms hmon hpow hV hw z
  simp only [add_apply, sum_apply, hF, hJ, hM]
  have hsum : (∑ i : Fin d, ∫ x, j i x * gradientRep hpow z x i ∂cubeMeasure d) =
      ∫ x, dotProduct (simpleFlux DpH x (gradientRep hpow w x)
        (densityRep hpow w x)) (gradientRep hpow z x) ∂cubeMeasure d :=
    (integral_finsetSum Finset.univ
      (f := fun i x => j i x * gradientRep hpow z x i)
      (fun i _ => (hj i).integrable_mul (memLp_gradientRep hpow z i))).symm
  rw [hsum]
  calc
    _ = (∫ x, f x * densityRep hpow z x +
        dotProduct (simpleFlux DpH x (gradientRep hpow w x)
          (densityRep hpow w x)) (gradientRep hpow z x) ∂cubeMeasure d) +
        ∫ x, k x * valueRep hpow z x ∂cubeMeasure d :=
      congrArg (fun r => r + ∫ x, k x * valueRep hpow z x ∂cubeMeasure d)
        (integral_add h₁ h₂).symm
    _ = _ := (integral_add (h₁.add h₂) h₃).symm

end

end MFG.Weak.PowerGrowth
