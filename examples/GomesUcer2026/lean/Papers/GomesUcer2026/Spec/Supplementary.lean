/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.Spec.Definitions

/-!
# Definitions for the supplementary theorems of Gomes and Üçer

The solution-side copy of the definitions that `Challenges.Papers.GomesUcer2026.Supplementary` adds
to those of the main challenge: the distributional Hamilton–Jacobi inequality, and the paper's
Assumptions 2–6 with the Euclidean norm.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace TimeDependentMFGChallenge

open Cylinder Periodic Hamiltonian
open scoped Hamiltonian

variable {d : ℕ}

/-! ## 6. The distributional inequality, and the assumptions with the Euclidean norm -/

/-- The first line of `def:hjb-strong` as the paper writes it: `-u_t + H(t,x,Du,m) ≤ 0` in the
sense of distributions on the open cylinder `Q`, where `ν` is the measure `u_t`. The function
`H(·,Du,m)` is integrable on `Q`, so that it is a distribution, and
`∫ H(t,x,Du,m) φ dxdt ≤ ∫ φ du_t` for every nonnegative `C¹` function `φ` on `Q̄` whose support
is compact in `(0,T) × 𝕋^d`. -/
structure HJDistributional (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (m : STField d)
    (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) : Prop where
  integrable : Integrable (fun z => H z (Du z) (m z)) (cylMeasure T d)
  le : ∀ φ : TestFunction d, (∀ z, 0 ≤ φ z) →
    (∃ a b : ℝ, 0 < a ∧ b < T ∧ ∀ (t : ℝ) (x : Point d), φ (t, x) ≠ 0 → a ≤ t ∧ t ≤ b) →
    (∫ z, H z (Du z) (m z) * φ z ∂(cylMeasure T d)) ≤ integralSigned ν φ.toFun

namespace Hamiltonian

/-- The Euclidean norm `|p|` of the paper. The norm `‖p‖` of `Point d` is the maximum norm. -/
def euclNorm (p : Point d) : ℝ := Real.sqrt (∑ i, p i ^ 2)

/-- Assumption 2 (`onH.powergrowth`) as the paper prints it, with the Euclidean norm and with
`V ≥ 0` in `L^β'`, before the normalization `eq:assH.potential`. -/
structure EuclideanPowerGrowth (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (C α β : ℝ) (V : STField d) : Prop where
  C_pos : 0 < C
  one_lt_α : 1 < α
  one_lt_β : 1 < β
  V_memLp : MemLp V (ENNReal.ofReal (betaConj β)) (cylMeasure T d)
  V_nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ V z
  upper : ∀ᵐ z ∂cylMeasure T d, ∀ m : ℝ, 0 ≤ m →
    H z (0 : Point d) m ≤ -(1 / C * m ^ (β - 1)) + C * V z
  gradient_upper : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    euclNorm (DpH z p m)
      ≤ C * (euclNorm p ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V z ^ ((α - 1) / α))
  lower : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    1 / C * euclNorm p ^ α - C * (m ^ (β - 1) + V z) ≤ H z p m

/-- The bound of Assumption 3 (`onH.high-order-p.has-no-m`) with the Euclidean norm. -/
structure EuclideanNoDensityHighOrder (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (C α β : ℝ)
    (V : STField d) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
      |H z p m - H z p 0| ≤ C * (euclNorm p ^ (α * (β - 1) / β) + m ^ (β - 1) + V z)

/-- The bound of Assumption 4 (`onH.remedy-bound`) with the Euclidean norm. -/
structure EuclideanNoTimeSpaceHighOrder (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (C α β : ℝ)
    (V : STField d) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d, ∀ p : Point d,
      |H z p 0 - H z' p 0| ≤ C * (euclNorm p ^ (α * (β - 1) / β) + V z + V z')

/-- The bound of Assumption 5 (`onH.highest-order-p.has-no-txm`) with the Euclidean norm, for a
nondecreasing `R ≥ 0`, before the normalization `R ≥ 1`. -/
structure EuclideanHighestOrderFree (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (C α : ℝ)
    (V : STField d) : Prop where
  exists_bound : ∃ R : ℝ → ℝ, MonotoneOn R (Set.Ici 0) ∧ (∀ m : ℝ, 0 ≤ m → 0 ≤ R m) ∧
      ∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
        |H z p m - H z' p 0| ≤ C * R m * (euclNorm p ^ α + V z + V z') ^ (1 - 1 / C)

/-- The bound of Assumption 6 (`onH.high-order-pm.has-no-tx`) with the Euclidean norm. -/
structure EuclideanJointHighOrderFree (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (C α β : ℝ)
    (V : STField d) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ zb ∂cylMeasure T d, ∀ᵐ zt ∂cylMeasure T d,
      ∀ (p : Point d) (m : ℝ), 0 ≤ m →
        |H z p m - H zb p 0 - H zt (0 : Point d) m|
          ≤ C * (euclNorm p ^ (α * (β - 1) / β) + m ^ (β - 1) + V z + V zb + V zt) ^ (1 - 1 / C)

end Hamiltonian

end TimeDependentMFGChallenge
end
