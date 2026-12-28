/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.BridgeData
import Papers.GomesUcer2026.FifthBound

/-!
# The density-deviation hypothesis, from the challenge's Assumption 3

The challenge's `HypothesisNoDensityHighOrder` (Assumption 3) is
`|H z p m - H z p 0| ≤ C (‖p‖_∞^{α(β-1)/β} + m^{β-1} + V z)` with the challenge's constant and the
supremum norm; the proofs' `DensityDeviation` is the same inequality with the constant of
`Data.ofChallenge` and the Euclidean norm. The first implies the second because the constant is
larger, `‖p‖_∞ ≤ ‖p‖₂` and the exponent is nonnegative. Piece of step 3 of
`docs/proposals/GU-BRIDGE-2.md`.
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

/-- **Assumption 3 of the challenge gives the proofs' `DensityDeviation`** for
`Data.ofChallenge`. -/
theorem densityDeviation_ofChallenge {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : TimeDependentMFGChallenge.Field d)
    (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
    (hpow : HypothesisPowerGrowth T Hc DpH) (hA3 : HypothesisNoDensityHighOrder T Hc hpow) :
    DensityDeviation (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow) := by
  filter_upwards [ae_cyl_transfer (T := T) hA3.bound,
    ae_cyl_transfer (T := T) hpow.V_ge_one] with z hz hV p m
  have h := hz (WithLp.ofLp p) (m : ℝ) (NNReal.coe_nonneg m)
  have hC : hpow.C ≤ (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C :=
    Data.le_ofChallenge_C T Hc DpH m₀ uT hset hmon hpow
  have he : 0 ≤ hpow.α * ((hpow.β - 1) / hpow.β) :=
    mul_nonneg (by linarith [hpow.hα]) (div_nonneg (by linarith [hpow.hβ]) (by linarith [hpow.hβ]))
  have hnorm : ‖WithLp.ofLp p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) ≤
      ‖p‖ ^ (hpow.α * ((hpow.β - 1) / hpow.β)) := by
    rw [← mul_div_assoc]
    exact norm_ofLp_rpow_le p (by rwa [mul_div_assoc])
  have hm0 : 0 ≤ (m : ℝ) ^ (hpow.β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg m) _
  have hV0 : 0 ≤ hpow.V (cylSecIco d z) := by linarith
  have hnn : 0 ≤ ‖WithLp.ofLp p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hD0 : 0 ≤ (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C := hpow.hC.le.trans hC
  simp only [Data.ofChallenge_H, Data.ofChallenge_V, NNReal.coe_zero]
  refine h.trans (mul_le_mul hC ?_ (add_nonneg (add_nonneg hnn hm0) hV0) hD0)
  linarith

end

end Papers.GomesUcer2026
