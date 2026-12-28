/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderRn
import Papers.GomesUcer2026.BridgeRegularity
import Papers.GomesUcer2026.Spec.Definitions
import Papers.GomesUcer2026.BridgeMeasurable

/-!
# `HJUpperIntegrability ⇒ FifthBound`

The Challenge-to-Lean direction of `hjUpper_of_lean` (`BridgeRegularity.lean`), for the
restrictions through the section: `g = toLp ∘ Du ∘ cylSecIco`, `τ = signedToTorus d ν`.

* `fifthBound_of_chal`: the work is on the torus cylinder. The singular part of `τ` against the
  cylinder measure is nonnegative (`singularPartNonneg_signedToCube_iff`), so is that of
  `τ - F μ`, and the negative part of the latter has the density `(-(τ - F μ).rnDeriv)⁺`,
  where `rnDeriv τ` is read from that of `ν` (`rnDeriv_signedToCube`).
* `integrable_chalH_zero`: the first conjunct of `FifthBound` (`H(·,Du,0) ∈ L¹`) is not a hypothesis
  of the challenge's `HJUpperIntegrability`; it follows from the lower bound `H ≥ -C V` of
  Assumption 2, the upper bound `H ≤ (-ν_ac + H)⁺ + ν_ac` and `ν_ac ∈ L¹`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

theorem ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

/-- **`HJUpperIntegrability ⇒ FifthBound`**, for the restrictions through the section, given the
integrability of `H(·,Du,0)` (`integrable_chalH_zero`). -/
theorem fifthBound_of_chal {T β : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (HL : ℝ × UnitAddTorus (Fin d) → E d → ℝ≥0 → ℝ)
    (hH : ∀ w p (m : ℝ≥0), HL w p m = Hc (cylSecIco d w) (WithLp.ofLp p) (m : ℝ))
    {Du : STGradient d} {ν : SignedMeasure (SpaceTime d)} (hcar : CarriedByCell T ν)
    (hint : Integrable (fun z => Hc z (Du z) 0) (cylMeasure T d))
    (hHJ : HJUpperIntegrability T β Hc Du ν) :
    FifthBound T β HL (fun w => WithLp.toLp 2 (Du (cylSecIco d w))) (signedToTorus d ν) := by
  have hτ := variation_signedToTorus_eq_zero hcar
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  set μ' := cylinderMeasure d T with hμ'
  set F : ℝ × UnitAddTorus (Fin d) → ℝ := fun w => HL w (WithLp.toLp 2 (Du (cylSecIco d w))) 0
    with hF
  have hFe : F = fun w => Hc (cylSecIco d w) (Du (cylSecIco d w)) 0 := by
    funext w
    simp only [hF, hH]
    simp
  have hint' : Integrable F μ' := by
    rw [hFe]
    exact (cylSecIco_integrable_iff (T := T) (fun z => Hc z (Du z) 0)).2 hint
  have hs : ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ (signedToTorus d ν).singularPart μ' A := by
    refine (singularPartNonneg_signedToCube_iff (T := T) (signedToTorus d ν) hτ).1 ?_
    rw [hνeq]
    exact hHJ.timeDeriv_singular_nonneg
  have hs' : ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ (signedToTorus d ν - μ'.withDensityᵥ F).singularPart μ' A := by
    rw [singularPart_sub_withDensityᵥ _ μ' hint']
    exact hs
  refine ⟨?_, fun w => max (-(timeDerivAC ν (cylSecIco d w)) +
      Hc (cylSecIco d w) (Du (cylSecIco d w)) 0) 0,
    Eventually.of_forall fun w => le_max_right _ _, ?_, ?_⟩
  · exact hint'
  · exact (cylSecIco_memLp_iff (T := T)
      (fun z => max (-(timeDerivAC ν z) + Hc z (Du z) 0) 0) _).2 hHJ.posPart_memLp
  · have e : (-(signedToTorus d ν) + μ'.withDensityᵥ F) =
        -(signedToTorus d ν - μ'.withDensityᵥ F) := by abel
    rw [e, SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart,
      negPart_eq_withDensity_of_singularPart_nonneg _ μ' hs']
    refine withDensity_congr_ae ?_
    have hrn := rnDeriv_signedToCube (T := T) (signedToTorus d ν) hτ
    rw [hνeq] at hrn
    filter_upwards [rnDeriv_sub_withDensityᵥ (signedToTorus d ν) μ' hint', hrn] with w h1 h2
    rw [h1, ← ofReal_max_zero]
    simp only [hFe, timeDerivAC]
    rw [← h2]
    congr 2
    ring

/-- The integrability of `H(·,Du,0)`, from Assumption 2 and the two sides of the bound
`integrability.further.H`. -/
theorem integrable_chalH_zero {T : ℝ} {Hc : SpaceTime d → Point d → ℝ → ℝ}
    {DpH : SpaceTime d → Point d → ℝ → Point d} {m₀ uT : Field d}
    (hset : ProblemSetting T Hc DpH m₀ uT) (hpow : HypothesisPowerGrowth T Hc DpH)
    {Du : STGradient d} {ν : SignedMeasure (SpaceTime d)}
    (hDu : ∀ i, AEStronglyMeasurable (fun z => Du z i) (cylMeasure T d))
    (hHJ : HJUpperIntegrability T hpow.β Hc Du ν) :
    Integrable (fun z => Hc z (Du z) 0) (cylMeasure T d) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T ×ˢ cubeIco d) :
      Measure (ℝ × (Fin d → ℝ))) := by
    rw [← (cylSecIco_measurePreserving d T).map_eq]
    infer_instance
  haveI : IsFiniteMeasure (cylMeasure T d) := hfin
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (betaConj hpow.β) :=
    ENNReal.one_le_ofReal.2 (bp_gt_one hpow.hβ).le
  have hDm : AEMeasurable Du (cylMeasure T d) :=
    aemeasurable_pi_iff.2 fun i => (hDu i).aemeasurable
  have hmeas : AEStronglyMeasurable (fun z => Hc z (Du z) 0) (cylMeasure T d) := by
    obtain ⟨g, hg, hae⟩ := exists_measurable_version_H hset
    have := hg.comp_aemeasurable
      (aemeasurable_id.prodMk (hDm.prodMk
        (aemeasurable_const (b := (⟨0, le_rfl⟩ : {m : ℝ // 0 ≤ m})))))
    refine this.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with z hz
    exact hz _ _ _
  have hV : Integrable hpow.V (cylMeasure T d) := hpow.V_memLp.integrable hq
  have hh : Integrable (fun z => max (-(timeDerivAC ν z) + Hc z (Du z) 0) 0)
      (cylMeasure T d) := hHJ.posPart_memLp.integrable hq
  have hν : Integrable (fun z => timeDerivAC ν z) (cylMeasure T d) :=
    (SignedMeasure.integrable_rnDeriv ν volume).restrict
  have hdom : Integrable (fun z => hpow.C * hpow.V z +
      (max (-(timeDerivAC ν z) + Hc z (Du z) 0) 0 + |timeDerivAC ν z|)) (cylMeasure T d) :=
    (hV.const_mul _).add (hh.add hν.abs)
  refine hdom.mono' hmeas ?_
  filter_upwards [hpow.H_lower, hpow.V_ge_one] with z hz hV1
  have hl := hz (Du z) 0 le_rfl
  have h0 : (0 : ℝ) ^ (hpow.β - 1) = 0 := Real.zero_rpow (by linarith [hpow.hβ])
  rw [h0] at hl
  have hC := hpow.hC
  have hp : 0 ≤ ‖Du z‖ ^ hpow.α / hpow.C := by positivity
  have hlow : -(hpow.C * hpow.V z) ≤ Hc z (Du z) 0 := by
    have : hpow.C * (0 + hpow.V z) = hpow.C * hpow.V z := by ring
    linarith
  have hup : Hc z (Du z) 0 ≤ max (-(timeDerivAC ν z) + Hc z (Du z) 0) 0 + |timeDerivAC ν z| := by
    have h1 := le_max_left (-(timeDerivAC ν z) + Hc z (Du z) 0) 0
    have h2 := le_abs_self (timeDerivAC ν z)
    linarith
  have hCV : 0 ≤ hpow.C * hpow.V z := by positivity
  have hmax : 0 ≤ max (-(timeDerivAC ν z) + Hc z (Du z) 0) 0 := le_max_right _ _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [abs_nonneg (timeDerivAC ν z)]

end

end Papers.GomesUcer2026
