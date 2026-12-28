/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.BridgeData
import Papers.GomesUcer2026.BridgeDensity
import Papers.GomesUcer2026.BridgeConvHigh
import Papers.GomesUcer2026.MaximalDeviation
import Papers.GomesUcer2026.MaximalUnique
import Papers.GomesUcer2026.Spec.Definitions

/-!
# Assumptions 1⁺, 4 and 6 of the challenge, as the proofs' hypotheses

For the data `Data.ofChallenge` (constant `D.C ≥ max 1 C`, Euclidean norm):

* `remedyBound_ofChallenge`: the challenge's `HypothesisNoTimeSpaceHighOrder` (Assumption 4) gives
  `RemedyBound D`, with the challenge's constant;
* `tripleDeviation_ofChallenge`: `HypothesisJointHighOrderFree` (Assumption 6) gives
  `TripleDeviation D`, by `rpow_enlarge` (the argument of the power is at least `1`);
* `strictMonotoneHG_ofChallenge`: `HypothesisSemiStrictMonotone` (Assumption 1⁺) gives
  `StrictMonotoneHG D`.

Piece of `docs/proposals/GU-BRIDGE-4.md`, Section 2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Hamiltonian
open TimeDependentMFGChallenge.Cylinder TimeDependentMFGChallenge.Periodic

variable {d : ℕ} {T : ℝ} {Hc : SpaceTime d → Point d → ℝ → ℝ}
  {DpH : SpaceTime d → Point d → ℝ → Point d} {m₀ uT : TimeDependentMFGChallenge.Field d}
  (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
  (hpow : HypothesisPowerGrowth T Hc DpH)

/-- **Assumption 4 of the challenge gives the proofs' `RemedyBound`** for `Data.ofChallenge`. -/
theorem remedyBound_ofChallenge (hA4 : HypothesisNoTimeSpaceHighOrder T Hc hpow) :
    RemedyBound (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow) := by
  refine ⟨hpow.C, hpow.hC, ?_⟩
  have h1 := ae_cyl_transfer (T := T)
    (P := fun z => ∀ᵐ z' ∂cylMeasure T d, ∀ p : Point d,
      |Hc z p 0 - Hc z' p 0| ≤
        hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + hpow.V z + hpow.V z')) hA4.bound
  filter_upwards [h1] with w hw
  have h2 := ae_cyl_transfer (T := T)
    (P := fun z' => ∀ p : Point d, |Hc (cylSecIco d w) p 0 - Hc z' p 0| ≤
      hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + hpow.V (cylSecIco d w) + hpow.V z')) hw
  filter_upwards [h2] with w' hw' p
  have he : 0 ≤ hpow.α * (hpow.β - 1) / hpow.β :=
    div_nonneg (mul_nonneg (by linarith [hpow.hα]) (by linarith [hpow.hβ])) (by linarith [hpow.hβ])
  have hb := hw' (WithLp.ofLp p)
  have hn := norm_ofLp_rpow_le p he
  change |Hc (cylSecIco d w) (WithLp.ofLp p) ((0 : ℝ≥0) : ℝ) -
    Hc (cylSecIco d w') (WithLp.ofLp p) ((0 : ℝ≥0) : ℝ)| ≤
    hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + hpow.V (cylSecIco d w) +
      hpow.V (cylSecIco d w'))
  rw [NNReal.coe_zero]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hpow.hC.le)
  linarith

/-- **Assumption 6 of the challenge gives the proofs' `TripleDeviation`** for
`Data.ofChallenge`. -/
theorem tripleDeviation_ofChallenge (hA6 : HypothesisJointHighOrderFree T Hc hpow) :
    TripleDeviation (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow) := by
  have hC' : hpow.C ≤ (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C :=
    Data.le_ofChallenge_C T Hc DpH m₀ uT hset hmon hpow
  have hC1 := Data.ofChallenge_one_le T Hc DpH m₀ uT hset hmon hpow
  have h1 := ae_cyl_transfer (T := T)
    (P := fun z => (∀ᵐ zb ∂cylMeasure T d, ∀ᵐ zt ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
      |Hc z p m - Hc zb p 0 - Hc zt (0 : Point d) m| ≤
        hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1)
          + hpow.V z + hpow.V zb + hpow.V zt) ^ (1 - 1 / hpow.C)) ∧ 1 ≤ hpow.V z)
    (hA6.bound.and hpow.V_ge_one)
  filter_upwards [h1] with w ⟨hw, hVw⟩
  have h2 := ae_cyl_transfer (T := T)
    (P := fun zb => (∀ᵐ zt ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
      |Hc (cylSecIco d w) p m - Hc zb p 0 - Hc zt (0 : Point d) m| ≤
        hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1)
          + hpow.V (cylSecIco d w) + hpow.V zb + hpow.V zt) ^ (1 - 1 / hpow.C)) ∧ 1 ≤ hpow.V zb)
    (hw.and hpow.V_ge_one)
  filter_upwards [h2] with wb ⟨hwb, hVb⟩
  have h3 := ae_cyl_transfer (T := T)
    (P := fun zt => (∀ (p : Point d) (m : ℝ), 0 ≤ m →
      |Hc (cylSecIco d w) p m - Hc (cylSecIco d wb) p 0 - Hc zt (0 : Point d) m| ≤
        hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1)
          + hpow.V (cylSecIco d w) + hpow.V (cylSecIco d wb) + hpow.V zt) ^
            (1 - 1 / hpow.C)) ∧ 1 ≤ hpow.V zt)
    (hwb.and hpow.V_ge_one)
  filter_upwards [h3] with wt ⟨hwt, hVt⟩ p m
  have he : 0 ≤ hpow.α * (hpow.β - 1) / hpow.β :=
    div_nonneg (mul_nonneg (by linarith [hpow.hα]) (by linarith [hpow.hβ])) (by linarith [hpow.hβ])
  have hb := hwt (WithLp.ofLp p) (m : ℝ) (NNReal.coe_nonneg m)
  have hn := norm_ofLp_rpow_le p he
  have hn0 : 0 ≤ ‖WithLp.ofLp p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hm0 : 0 ≤ (m : ℝ) ^ (hpow.β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg m) _
  have hA1 : 1 ≤ ‖WithLp.ofLp p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + (m : ℝ) ^ (hpow.β - 1) +
      hpow.V (cylSecIco d w) + hpow.V (cylSecIco d wb) + hpow.V (cylSecIco d wt) := by linarith
  have hAA : ‖WithLp.ofLp p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + (m : ℝ) ^ (hpow.β - 1) +
      hpow.V (cylSecIco d w) + hpow.V (cylSecIco d wb) + hpow.V (cylSecIco d wt) ≤
      ‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + (m : ℝ) ^ (hpow.β - 1) +
      hpow.V (cylSecIco d w) + hpow.V (cylSecIco d wb) + hpow.V (cylSecIco d wt) := by linarith
  have hpowle := rpow_enlarge hpow.hC hC' hC1 hA1 hAA
  change |Hc (cylSecIco d w) (WithLp.ofLp p) (m : ℝ) -
      Hc (cylSecIco d wb) (WithLp.ofLp p) ((0 : ℝ≥0) : ℝ) -
      Hc (cylSecIco d wt) (WithLp.ofLp (0 : E d)) (m : ℝ)| ≤
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C *
      (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + (m : ℝ) ^ (hpow.β - 1) +
        hpow.V (cylSecIco d w) + hpow.V (cylSecIco d wb) + hpow.V (cylSecIco d wt)) ^
          (1 - 1 / (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C)
  rw [NNReal.coe_zero]
  have h0 : WithLp.ofLp (0 : E d) = (0 : Point d) := rfl
  rw [h0]
  refine hb.trans (mul_le_mul hC' hpowle (Real.rpow_nonneg (by linarith) _) (by linarith))

/-- **Assumption 1⁺ of the challenge gives the proofs' `StrictMonotoneHG`** for `Data.ofChallenge`
(built from the monotonicity part of `hmon`). -/
theorem strictMonotoneHG_ofChallenge (hmon : HypothesisSemiStrictMonotone T Hc DpH)
    [Fact (1 ≤ ENNReal.ofReal hpow.β)] [Fact (1 ≤ ENNReal.ofReal (gamma hpow.α hpow.β))] :
    StrictMonotoneHG
      (Data.ofChallenge T Hc DpH m₀ uT hset hmon.toHypothesisMonotone hpow) := by
  filter_upwards [ae_cyl_transfer (T := T) hmon.strict] with z hz p₁ p₂ m₁ m₂ hne
  have h := hz (WithLp.ofLp p₁) (m₁ : ℝ) (WithLp.ofLp p₂) (m₂ : ℝ) (NNReal.coe_nonneg m₁)
    (NNReal.coe_nonneg m₂) (fun h => hne (NNReal.coe_injective h))
  have e : inner ℝ ((m₁ : ℝ) • WithLp.toLp 2 (DpH (cylSecIco d z) (WithLp.ofLp p₁) (m₁ : ℝ)) -
      (m₂ : ℝ) • WithLp.toLp 2 (DpH (cylSecIco d z) (WithLp.ofLp p₂) (m₂ : ℝ))) (p₁ - p₂) =
      ((m₁ : ℝ) • DpH (cylSecIco d z) (WithLp.ofLp p₁) (m₁ : ℝ) -
        (m₂ : ℝ) • DpH (cylSecIco d z) (WithLp.ofLp p₂) (m₂ : ℝ)) ⬝
        (WithLp.ofLp p₁ - WithLp.ofLp p₂) := by
    rw [dotProduct_eq_inner]
    rfl
  rw [Data.ofChallenge_H, Data.ofChallenge_H, Data.ofChallenge_G, Data.ofChallenge_G, e]
  exact h

end

end Papers.GomesUcer2026
