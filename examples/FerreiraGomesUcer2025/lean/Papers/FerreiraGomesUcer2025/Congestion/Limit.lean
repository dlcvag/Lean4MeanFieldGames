/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.VanishingRegularization
import Papers.FerreiraGomesUcer2025.Congestion.Apriori

/-!
# Vanishing value-function regularization under congestion growth

Bounded regularized weak solutions have a weakly convergent subsequence in the
reflexive product space. The limit remains in the closed convex constraint `K`
and satisfies the unregularized weak inequality against tests in `Kc`.
The operator is evaluated at each fixed test, so no hemicontinuity is needed.
-/

open Filter
open scoped Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- A bounded sequence of regularized weak solutions has an admissible weak limit
along a subsequence, satisfying the unregularized inequality against `Kc`. -/
theorem exists_subseq_unregularized_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {w : ℕ → X hcong}
    (hbdd : Bornology.IsBounded (Set.range w))
    (hw : ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV (ε n) v (v - w n)) :
    ∃ (w₀ : X hcong) (φ : ℕ → ℕ), w₀ ∈ K hcong ∧ StrictMono φ ∧
      (∀ f : StrongDual ℝ (X hcong),
        Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f w₀))) ∧
      ∀ v ∈ Kc hcong, 0 ≤ Ac hmon hcong hV v (v - w₀) := by
  obtain ⟨w₀, φ, hφ, hweak⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive
      (SimplePower.reflexive_X (spaceData hcong)) hbdd
  have hlimit := AnalysisBase.Monotone.weak_vi_on_testSet_of_regularized_weak_vi
    (SimplePower.convex_K (spaceData hcong))
    (SimplePower.isClosed_K (spaceData hcong))
    (A := Ac hmon hcong hV) (B := valueRegularizer hcong)
    (hε.comp hφ.tendsto_atTop) (fun n => (hw (φ n)).1) hweak
    (fun n => (hw (φ n)).2)
  exact ⟨w₀, φ, hlimit.1, hφ, hweak, hlimit.2⟩

/-- The unregularized congestion operator has a weak variational solution in `K`
with tests in `Kc`. -/
theorem exists_unregularized_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ w ∈ K hcong, ∀ v ∈ Kc hcong, 0 ≤ Ac hmon hcong hV v (v - w) := by
  obtain ⟨w, hbdd, hw⟩ := exists_bounded_regularized_weak_vi_sequence hmon hcong hV
  obtain ⟨w₀, _, hw₀, _, _, hvi⟩ := exists_subseq_unregularized_weak_vi hmon hcong hV
    tendsto_one_div_add_atTop_nhds_zero_nat hbdd hw
  exact ⟨w₀, hw₀, hvi⟩

end Papers.FerreiraGomesUcer2025.Congestion
