/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.BridgeData
import Papers.GomesUcer2026.StrongDefs
import Papers.GomesUcer2026.Spec.Definitions

/-!
# Assumption 5: the challenge's `HypothesisHighestOrderFree` gives `HighestOrderFree`

For the data `Data.ofChallenge`, whose constant is the enlarged `ofChallengeConstant` (at least
`1` and at least the challenge's `C`). The challenge's bound
`|H z p m - H z' p 0| ≤ C R(m) (‖p‖∞^α + V z + V z')^{1-1/C}` implies the proofs' bound with the
Euclidean norm and the constant `C' ≥ max 1 C`, because the argument `A` of the power is at
least `2` (`V ≥ 1`) and `A^{1-1/C} ≤ A'^{1-1/C'}` for `A ≤ A'`, `A ≥ 1`, `C ≤ C'`, `1 ≤ C'`.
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

variable {d : ℕ}

/-- The power `A^{1-1/C}` is dominated by `A'^{1-1/C'}`. -/
theorem rpow_enlarge {A A' C C' : ℝ} (hC : 0 < C) (hCC' : C ≤ C') (hC1 : 1 ≤ C')
    (hA : 1 ≤ A) (hAA' : A ≤ A') : A ^ (1 - 1 / C) ≤ A' ^ (1 - 1 / C') := by
  have hC' : 0 < C' := by linarith
  have he' : 0 ≤ 1 - 1 / C' := by
    rw [sub_nonneg, div_le_one hC']
    exact hC1
  have hA' : 1 ≤ A' := hA.trans hAA'
  have hmono : A' ^ (1 - 1 / C) ≤ A' ^ (1 - 1 / C') := by
    refine Real.rpow_le_rpow_of_exponent_le hA' ?_
    have : 1 / C' ≤ 1 / C := one_div_le_one_div_of_le hC hCC'
    linarith
  rcases le_total 0 (1 - 1 / C) with he | he
  · exact (Real.rpow_le_rpow (by linarith) hAA' he).trans hmono
  · have h1 : A ^ (1 - 1 / C) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA he
    exact h1.trans (Real.one_le_rpow hA' he')

/-- **Assumption 5 of the challenge gives the proofs' `HighestOrderFree`** for
`Data.ofChallenge`. -/
def highestOrderFree_ofChallenge {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : TimeDependentMFGChallenge.Field d)
    (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
    (hpow : HypothesisPowerGrowth T Hc DpH) (hhigh : HypothesisHighestOrderFree T Hc hpow) :
    HighestOrderFree (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow) where
  R := fun m => hhigh.R (m : ℝ)
  R_mono := fun m₁ m₂ h =>
    hhigh.R_monotone (NNReal.coe_nonneg m₁) (NNReal.coe_nonneg m₂) (NNReal.coe_le_coe.2 h)
  R_ge_one := fun m => hhigh.R_ge_one (m : ℝ) (NNReal.coe_nonneg m)
  bound := by
    have h1 := ae_cyl_transfer (T := T)
      (P := fun z => (∀ᵐ z' ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
        |Hc z p m - Hc z' p 0| ≤ hpow.C * hhigh.R m *
          (‖p‖ ^ hpow.α + hpow.V z + hpow.V z') ^ (1 - 1 / hpow.C)) ∧ 1 ≤ hpow.V z)
      (hhigh.bound.and hpow.V_ge_one |>.mono fun z hz => ⟨hz.1, hz.2⟩)
    filter_upwards [h1] with w hw
    obtain ⟨hw1, hwV⟩ := hw
    have h2 := ae_cyl_transfer (T := T)
      (P := fun z' => ∀ (p : Point d) (m : ℝ), 0 ≤ m →
        |Hc (cylSecIco d w) p m - Hc z' p 0| ≤ hpow.C * hhigh.R m *
          (‖p‖ ^ hpow.α + hpow.V (cylSecIco d w) + hpow.V z') ^ (1 - 1 / hpow.C)) hw1
    have h3 := ae_cyl_transfer (T := T) (P := fun z' => 1 ≤ hpow.V z') hpow.V_ge_one
    filter_upwards [h2, h3] with w' hw' hw'V p m
    have hb := hw' (WithLp.ofLp p) (m : ℝ) (NNReal.coe_nonneg m)
    have hC' : hpow.C ≤ (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C :=
      Data.le_ofChallenge_C T Hc DpH m₀ uT hset hmon hpow
    have hC1 := Data.ofChallenge_one_le T Hc DpH m₀ uT hset hmon hpow
    have hα0 : 0 ≤ hpow.α := by linarith [hpow.hα]
    have hnorm := norm_ofLp_rpow_le p hα0
    have hn0 : 0 ≤ ‖WithLp.ofLp p‖ ^ hpow.α := Real.rpow_nonneg (norm_nonneg _) _
    have hAA : ‖WithLp.ofLp p‖ ^ hpow.α + hpow.V (cylSecIco d w) + hpow.V (cylSecIco d w') ≤
        ‖p‖ ^ hpow.α + hpow.V (cylSecIco d w) + hpow.V (cylSecIco d w') := by linarith
    have hA1 : 1 ≤ ‖WithLp.ofLp p‖ ^ hpow.α + hpow.V (cylSecIco d w) + hpow.V (cylSecIco d w') := by
      linarith
    have hR0 : 0 ≤ hhigh.R (m : ℝ) := by linarith [hhigh.R_ge_one (m : ℝ) (NNReal.coe_nonneg m)]
    have hpowle := rpow_enlarge hpow.hC hC' hC1 hA1 hAA
    change |Hc (cylSecIco d w) (WithLp.ofLp p) (m : ℝ) -
        Hc (cylSecIco d w') (WithLp.ofLp p) ((0 : ℝ≥0) : ℝ)|
      ≤ (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C * hhigh.R (m : ℝ) *
        (‖p‖ ^ hpow.α + hpow.V (cylSecIco d w) + hpow.V (cylSecIco d w')) ^
          (1 - 1 / (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C)
    rw [NNReal.coe_zero]
    refine hb.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC' hR0) hpowle
      (Real.rpow_nonneg (by linarith) _) (by
        have := hpow.hC
        positivity)

end

end Papers.GomesUcer2026
