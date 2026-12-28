/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.Limit
import Papers.FerreiraGomesUcer2025.Congestion.Transport

/-!
# Strong existence under congestion growth

The unregularized weak variational solution yields the strong Hamilton–Jacobi
and transport equations through its fixed cube representatives. The final
declaration retains the exact signature and namespace of the paper's second
challenge, including its unused dimension and periodicity assumptions.
-/

open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian StationaryMFGChallenge.Solutions.Strong

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- An admissible torus pair has cube representatives satisfying the strong solution predicates. -/
theorem exists_strongSolution_representatives {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ w ∈ K hcong,
      IsStrongSolution V H J (gradientRep hcong w)
        (densityRep hcong w) (valueRep hcong w) ∧
      SolutionRegularity hcong.α hcong.β (densityRep hcong w) (valueRep hcong w)
        (gradientRep hcong w) := by
  obtain ⟨w, hw, hvi⟩ := exists_unregularized_weak_vi hmon hcong hV
  obtain ⟨hreg, hsolution⟩ := strongSolution_of_weak_vi hmon hcong hV hw hvi
  exact ⟨w, hw, hsolution, hreg⟩

end Papers.FerreiraGomesUcer2025.Congestion

namespace StationaryMFGChallenge

open Papers.FerreiraGomesUcer2025.Congestion

variable {d : ℕ}

/-- Paper `thm:main-congestion.growth`: strong existence under congestion growth. -/
theorem Theorems.Congestion.thm_main_congestion_growth_paper [Fact (0 < d)]
    (V : Field d) (H : Point d → Point d → ℝ → ℝ)
    (DpH J : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) (hVPer : IsPeriodic V) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsStrongSolution V H J Du m u ∧
      SolutionRegularity hcong.α hcong.β m u Du := by
  obtain ⟨w, _, hsolution, hreg⟩ := exists_strongSolution_representatives hmon hcong hV
  exact ⟨densityRep hcong w, valueRep hcong w, gradientRep hcong w, hsolution, hreg⟩

end StationaryMFGChallenge
