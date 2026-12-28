/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.SimplePower.Limit

/-!
# Strong existence under simple power growth

The unregularized variational solution yields the strong Hamilton–Jacobi and transport
equations through its fixed cube representatives. The final declaration retains the exact
signature and namespace of the paper's first challenge, including its unused dimension
and periodicity assumptions.
-/

open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian StationaryMFGChallenge.Solutions.Strong

namespace Papers.FerreiraGomesUcer2025.SimplePower

/-- An admissible torus pair has cube representatives satisfying the strong solution predicates. -/
theorem exists_strongSolution_representatives {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w ∈ K hpow,
      IsStrongSolution V H (JsimpleExt DpH) (gradientRep hpow w)
        (densityRep hpow w) (valueRep hpow w) ∧
      SolutionRegularity hpow.α hpow.β (densityRep hpow w) (valueRep hpow w)
        (gradientRep hpow w) := by
  obtain ⟨w, hw, hvi⟩ := exists_unregularized_vi hmon hpow hV
  obtain ⟨hreg, hHJB, htransport⟩ := strongSolution_of_vi hmon hpow hV hw hvi
  exact ⟨w, hw, ⟨hHJB, htransport⟩, hreg⟩

end Papers.FerreiraGomesUcer2025.SimplePower

namespace StationaryMFGChallenge

open Papers.FerreiraGomesUcer2025.SimplePower

variable {d : ℕ}

/-- Paper `thm:main-simple.power.growth`: strong existence under simple power growth. -/
theorem Theorems.SimplePower.thm_main_simplePowerGrowth_paper [Fact (0 < d)]
    (V : Field d) (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) (hVPer : IsPeriodic V) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsStrongSolution V H (JsimpleExt DpH) Du m u ∧
      SolutionRegularity hpow.α hpow.β m u Du := by
  obtain ⟨w, _, hsolution, hreg⟩ := exists_strongSolution_representatives hmon hpow hV
  exact ⟨densityRep hpow w, valueRep hpow w, gradientRep hpow w, hsolution, hreg⟩

end StationaryMFGChallenge
