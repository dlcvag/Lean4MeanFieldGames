/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Rellich compactness for C¹ functions on a box

Total boundedness and strongly convergent subsequences in `Lᵖ`, `1 ≤ p ≤ ∞`, for globally `C¹`
functions with bounded sums of the function and coordinate derivative `Lᵖ` norms on a closed box.
-/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.Sobolev

/-- The `Lᵖ` classes of globally `C¹` functions whose function and coordinate derivative
`Lᵖ` norms on the box sum to at most one form a totally bounded set, for `1 ≤ p ≤ ∞`. -/
theorem box_c1_rellich_totallyBounded {n : ℕ} (a b : Fin n → ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    TotallyBounded
      {f : Lp ℝ p (volume.restrict (Set.Icc a b)) |
        ∃ (u : (Fin n → ℝ) → ℝ) (hu : MemLp u p (volume.restrict (Set.Icc a b))),
          ContDiff ℝ 1 u ∧
          eLpNorm u p (volume.restrict (Set.Icc a b)) +
            ∑ i : Fin n,
              eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p
                (volume.restrict (Set.Icc a b)) ≤ 1 ∧
          hu.toLp u = f} := by
  sorry

/-- A sequence of globally `C¹` functions with a uniform bound `ENNReal.ofReal C` on the
sum of its function and coordinate derivative `Lᵖ` norms on the box has a subsequence
converging in `Lᵖ` on that box, for `1 ≤ p ≤ ∞`. -/
theorem box_c1_rellich_subsequence {n : ℕ} (a b : Fin n → ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → (Fin n → ℝ) → ℝ} (hu_c1 : ∀ k, ContDiff ℝ 1 (u k))
    (hu_lp : ∀ k, MemLp (u k) p (volume.restrict (Set.Icc a b)))
    {C : ℝ}
    (hC : ∀ k,
      eLpNorm (u k) p (volume.restrict (Set.Icc a b)) +
        ∑ i : Fin n,
          eLpNorm (fun x => fderiv ℝ (u k) x (Pi.single i 1)) p
            (volume.restrict (Set.Icc a b)) ≤ ENNReal.ofReal C) :
    ∃ (f : Lp ℝ p (volume.restrict (Set.Icc a b))) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k => (hu_lp (φ k)).toLp (u (φ k))) atTop (𝓝 f) := by
  sorry

end AnalysisBase.Sobolev
