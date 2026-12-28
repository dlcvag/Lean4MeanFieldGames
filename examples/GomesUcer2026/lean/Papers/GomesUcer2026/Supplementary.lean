/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.MainTheorems
import Papers.GomesUcer2026.SupplementDistributional
import Papers.GomesUcer2026.SupplementEquivalence
import Papers.GomesUcer2026.SupplementNorms

/-!
# The supplementary theorems of Gomes and Üçer

The solution module of the challenge `Challenges.Papers.GomesUcer2026.Supplementary`, whose
theorems say that three definitions worded differently from the paper lose nothing. The proofs are
in `SupplementDistributional.lean`, `SupplementEquivalence.lean` and `SupplementNorms.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace TimeDependentMFGChallenge

open Cylinder Periodic Hamiltonian

variable {d : ℕ}

/-- The equivalence stated in Definition 1.1 (`def.strong.sol`): when `H(·,Du,m)` is integrable,
the distributional inequality `-u_t + H ≤ 0` holds if and only if `u_t^s ≥ 0` and
`-u_t^ac + H ≤ 0` almost everywhere. -/
theorem Supplementary.hjDistributional_iff {T : ℝ} (hT : 0 < T)
    (H : SpaceTime d → Point d → ℝ → ℝ) (m u : STField d) (Du : STGradient d)
    (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d) (hu : IsBVCylinder T u Du ν u0 uEnd)
    (hH : Integrable (fun z => H z (Du z) (m z)) (cylMeasure T d)) :
    HJDistributional T H m Du ν ↔
      SingularPartNonneg ν ∧ ∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + H z (Du z) (m z) ≤ 0 := by
  constructor
  · intro h
    exact (Papers.GomesUcer2026.distributional_iff hT hu.timeDeriv_carried hH).1 h.le
  · intro h
    exact ⟨hH, (Papers.GomesUcer2026.distributional_iff hT hu.timeDeriv_carried hH).2 h⟩

/-- For every MFG-solution, under Assumption 2, `H(·,Du,m)` is integrable and the
Hamilton–Jacobi inequality holds in the sense of distributions, as Definition 1.1 asks. -/
theorem Supplementary.hjDistributional_of_isMFGSolution (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (hset : ProblemSetting T H DpH m₀ uT)
    (hpow : HypothesisPowerGrowth T H DpH)
    (m u : STField d) (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d)
    (hsol : IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd) :
    HJDistributional T H m Du ν := by
  have hH := Papers.GomesUcer2026.integrable_hamiltonian hset hpow hsol.density_nonneg
    hsol.density_integrable.aestronglyMeasurable
    (fun i => (hsol.value_bv.gradient_integrable i).aestronglyMeasurable) hsol.hj_le hsol.hj_eq
  exact (Supplementary.hjDistributional_iff hset.horizon_pos H m u Du ν u0 uEnd hsol.value_bv
    hH).2 ⟨hsol.hj_singular_nonneg, hsol.hj_le⟩

/-- The two conditions of Definition 1.7 are equivalent: under Assumptions 1, 2 and 5, and with
the five integrability bounds, `(m,u)` is an MFG-solution if and only if it is a VI-solution
(Theorem 1.6 and Lemma `strong.is.weak`), with the same derivative data. -/
theorem Supplementary.isMFGSolution_iff_isVISolution [Fact (0 < d)] (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (hset : ProblemSetting T H DpH m₀ uT) (hmon : HypothesisMonotone T H DpH)
    (hpow : HypothesisPowerGrowth T H DpH) (hhigh : HypothesisHighestOrderFree T H hpow)
    (m u : STField d) (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d)
    (hreg : SolutionRegularity T hpow.α hpow.β m Du ν)
    (hH : HJUpperIntegrability T hpow.β H Du ν) :
    IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd ↔
      IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd :=
  ⟨fun h => Papers.GomesUcer2026.isVISolution_of_isMFGSolution H DpH m₀ uT hset hmon hpow h hreg,
    fun h => Theorems.weak_is_strong T H DpH m₀ uT hset hmon hpow hhigh m u Du ν u0 uEnd h hreg
      hH⟩

/-- Definition 1.7 (`def:Um`) through VI-solutions: under Assumptions 1, 2 and 5, the class
`𝒰(m)` is also the set of `u` with the five integrability bounds for which `(m,u)` is a
VI-solution. -/
theorem Supplementary.mem_valueClassU_iff [Fact (0 < d)] (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (hset : ProblemSetting T H DpH m₀ uT) (hmon : HypothesisMonotone T H DpH)
    (hpow : HypothesisPowerGrowth T H DpH) (hhigh : HypothesisHighestOrderFree T H hpow)
    (m u : STField d) :
    u ∈ ValueClassU T H DpH m₀ uT hpow.α hpow.β m ↔
      ∃ (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d),
        IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd ∧
        SolutionRegularity T hpow.α hpow.β m Du ν ∧ HJUpperIntegrability T hpow.β H Du ν := by
  constructor
  · rintro ⟨Du, ν, u0, uEnd, hs, hr, hj⟩
    exact ⟨Du, ν, u0, uEnd, (Supplementary.isMFGSolution_iff_isVISolution T H DpH m₀ uT hset hmon
      hpow hhigh m u Du ν u0 uEnd hr hj).1 hs, hr, hj⟩
  · rintro ⟨Du, ν, u0, uEnd, hs, hr, hj⟩
    exact ⟨Du, ν, u0, uEnd, (Supplementary.isMFGSolution_iff_isVISolution T H DpH m₀ uT hset hmon
      hpow hhigh m u Du ν u0 uEnd hr hj).2 hs, hr, hj⟩

/-- Assumptions 2–6 with the paper's Euclidean norm imply the forms used in the main theorems,
with the maximum norm and the paper's normalizations of `V` and `R`, for the same exponents, the
potential `V + 1` and one larger constant. -/
theorem Supplementary.exists_powerGrowth_of_euclidean (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (C α β : ℝ) (V : STField d) (h : EuclideanPowerGrowth T H DpH C α β V) :
    ∃ hpow : HypothesisPowerGrowth T H DpH,
      C ≤ hpow.C ∧ hpow.α = α ∧ hpow.β = β ∧ (hpow.V = fun z => V z + 1) ∧
      (EuclideanNoDensityHighOrder T H C α β V → HypothesisNoDensityHighOrder T H hpow) ∧
      (EuclideanNoTimeSpaceHighOrder T H C α β V → HypothesisNoTimeSpaceHighOrder T H hpow) ∧
      (EuclideanHighestOrderFree T H C α V →
        Nonempty (HypothesisHighestOrderFree T H hpow)) ∧
      (EuclideanJointHighOrderFree T H C α β V → HypothesisJointHighOrderFree T H hpow) :=
  Papers.GomesUcer2026.exists_powerGrowth_of_euclidean_aux T H DpH C α β V h

end TimeDependentMFGChallenge
end
