/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthApriori
import AnalysisBase.Sobolev.TorusPoincare
import Papers.FerreiraGomesUcer2025.SimplePower.StrongProperty

/-!
# Uniform estimates for simple-power variational solutions

The energy identity and Hamilton–Jacobi inequality control the density and the
mean of the value function. Poincaré–Wirtinger then closes the gradient estimate.
All cube integrals use the probability measure of the fundamental cell.

The proofs apply the library theorems of
`MFG.Weak.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains
open AnalysisBase.Sobolev
open scoped ENNReal

namespace Papers.FerreiraGomesUcer2025.SimplePower


noncomputable section

/-- A strictly lower positive power cannot prevent a uniform bound. -/
theorem exists_bound_of_rpow_le {a b c : ℝ} (hb : 0 < b) (hab : b < a)
    (hc : 0 ≤ c) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → t ^ a ≤ c * (t ^ b + 1) → t ≤ M :=
  MFG.Weak.PowerGrowth.exists_bound_of_rpow_le hb hab hc

/-- The two scalar mean inequalities bound both density and absolute mean. -/
theorem exists_density_mean_bound {β C R : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ t U : ℝ, 0 ≤ t →
      t ^ (β + 1) / C - (C + R) * t ≤ U →
      U ≤ R + C * (t ^ β + 1) → t ≤ D ∧ |U| ≤ D :=
  MFG.Weak.PowerGrowth.exists_density_mean_bound hβ hC hR

section Estimates

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

/-- The energy identity bounds the mean below, with only a linear density error. -/
theorem mean_lower_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} (hε : 0 ≤ ε) {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ‖w.1‖ ^ betaBar hpow.β / hpow.C -
      (hpow.C + lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d)) * ‖w.1‖ ≤
        ∫ x, valueRep hpow w x ∂cubeMeasure d :=
  MFG.Weak.PowerGrowth.mean_lower_of_vi hmon.toLib hpow.toLib hV hε hw hvi

/-- The Hamilton–Jacobi inequality bounds the mean by a lower density power. -/
theorem mean_upper_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    (∫ x, valueRep hpow w x ∂cubeMeasure d) ≤
      lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) +
        hpow.C * (‖w.1‖ ^ hpow.β + 1) :=
  MFG.Weak.PowerGrowth.mean_upper_of_vi hmon.toLib hpow.toLib hV hw hvi

/-- The coercive Hamiltonian bound controls the pointwise sup norm of the gradient. -/
theorem gradient_pointwise_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ‖gradientRep hpow w x‖ ^ hpow.α ≤
      (hpow.C * (hpow.C + 1)) *
        (‖densityRep hpow w x‖ ^ hpow.β + |valueRep hpow w x| + |V x| + 1) :=
  MFG.Weak.PowerGrowth.gradient_pointwise_of_vi hmon.toLib hpow.toLib hV hw hvi

/-- Poincaré bounds the value norm by the coordinate-gradient norm and the cube mean. -/
theorem value_norm_le_gradient_mean (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    ‖Torus.value w.2‖ ≤
      (d : ℝ) ^ 2 * ‖fun i => Torus.gradient i w.2‖ +
        |∫ x, valueRep hpow w x ∂cubeMeasure d| :=
  MFG.Weak.PowerGrowth.value_norm_le_gradient_mean hpow.toLib w

/-- The full Sobolev norm is controlled by the coordinate-gradient norm and the mean. -/
theorem sobolev_norm_le_gradient_mean (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    ‖w.2‖ ≤
      ((d : ℝ) ^ 2 + 1) * ‖fun i => Torus.gradient i w.2‖ +
        |∫ x, valueRep hpow w x ∂cubeMeasure d| :=
  MFG.Weak.PowerGrowth.sobolev_norm_le_gradient_mean hpow.toLib w

/-- The dual density norm of the HJB estimate controls each gradient coordinate. -/
theorem gradient_norm_rpow_le_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w))
    (i : Fin d) :
    ‖Torus.gradient i w.2‖ ^ hpow.α ≤ (hpow.C * (hpow.C + 1)) *
      (‖w.1‖ ^ hpow.β + ‖Torus.value w.2‖ +
        lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) + 1) :=
  MFG.Weak.PowerGrowth.gradient_norm_rpow_le_of_vi hmon.toLib hpow.toLib hV hw hvi i

end Estimates

/-- Uniform energy and product-norm bounds, with only the displayed numerical dependence. -/
theorem uniform_estimates (d : ℕ) {C α β R : ℝ}
    (hC : 0 < C) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.C = C → hpow.α = α → hpow.β = β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀ := by
  obtain ⟨C₀, hC₀, h⟩ := MFG.Weak.PowerGrowth.uniform_estimates d hC hα hβ hR
  exact ⟨C₀, hC₀, fun H DpH hmon hpow hCe hαe hβe V hV hVR ε hε w hw hvi =>
    h H DpH hmon.toLib hpow.toLib hCe hαe hβe V hV hVR ε hε w hw hvi⟩

section Corollaries

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

/-- Fixed data give one bound for every nonnegative regularization and every solution. -/
theorem exists_uniform_vi_bound (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
      (∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) →
      ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧ ‖w‖ ≤ C₀ :=
  MFG.Weak.PowerGrowth.exists_uniform_vi_bound hmon.toLib hpow.toLib hV

/-- Every sequence of reciprocal-parameter variational solutions is bounded in `X`. -/
theorem isBounded_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : ℕ → X hpow}
    (hw : ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n)) :
    Bornology.IsBounded (Set.range w) :=
  MFG.Weak.PowerGrowth.isBounded_regularized_vi_sequence hmon.toLib hpow.toLib hV hw

/-- The reciprocal-parameter solutions can be chosen as a bounded sequence in `X`. -/
theorem exists_bounded_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w : ℕ → X hpow, Bornology.IsBounded (Set.range w) ∧
      ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
        0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n) :=
  MFG.Weak.PowerGrowth.exists_bounded_regularized_vi_sequence hmon.toLib hpow.toLib hV

end Corollaries

end

end Papers.FerreiraGomesUcer2025.SimplePower
