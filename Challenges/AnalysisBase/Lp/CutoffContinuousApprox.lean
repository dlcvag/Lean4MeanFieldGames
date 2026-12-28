/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: continuous approximation with a prescribed trace on a null closed set
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.Lp

/-- The cutoff `x ↦ max 0 (1 - (k + 1) · infDist x K)` is continuous. -/
theorem continuous_infDist_cutoff {X : Type*} [PseudoMetricSpace X] (K : Set X) (k : ℕ) :
    Continuous fun x => max 0 (1 - ((k : ℝ) + 1) * infDist x K) := by
  sorry

/-- The cutoff `max 0 (1 - (k + 1) · infDist x K)` is nonnegative. -/
theorem infDist_cutoff_nonneg {X : Type*} [PseudoMetricSpace X] (K : Set X) (k : ℕ) (x : X) :
    0 ≤ max 0 (1 - ((k : ℝ) + 1) * infDist x K) := by
  sorry

/-- The cutoff `max 0 (1 - (k + 1) · infDist x K)` is at most `1`. -/
theorem infDist_cutoff_le_one {X : Type*} [PseudoMetricSpace X] (K : Set X) (k : ℕ) (x : X) :
    max 0 (1 - ((k : ℝ) + 1) * infDist x K) ≤ 1 := by
  sorry

/-- The cutoff `max 0 (1 - (k + 1) · infDist x K)` equals `1` on `K`. -/
theorem infDist_cutoff_of_mem {X : Type*} [PseudoMetricSpace X] {K : Set X} (k : ℕ) {x : X}
    (hx : x ∈ K) : max 0 (1 - ((k : ℝ) + 1) * infDist x K) = 1 := by
  sorry

/-- Off a nonempty closed set `K`, the cutoff `max 0 (1 - (k + 1) · infDist x K)` is `0` for all
large `k`. -/
theorem eventually_infDist_cutoff_eq_zero {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsClosed K) (hne : K.Nonempty) {x : X} (hx : x ∉ K) :
    ∀ᶠ k : ℕ in atTop, max 0 (1 - ((k : ℝ) + 1) * infDist x K) = 0 := by
  sorry

/-- On a pseudometric space with a finite Borel measure `ρ`, a Borel function `f` with
`0 ≤ f ≤ M` is the `ρ`-almost everywhere limit of continuous functions `F n` with
`0 ≤ F n ≤ max M MG` which equal a given continuous `G`, `0 ≤ G ≤ MG`, on a nonempty closed set
`K` of `ρ`-measure zero. -/
theorem exists_continuous_tendsto_ae_eqOn_of_measure_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {M : ℝ} (hfM : ∀ x, f x ≤ M)
    {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) (hρK : ρ K = 0)
    {G : X → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x) {MG : ℝ} (hGM : ∀ x, G x ≤ MG) :
    ∃ F : ℕ → X → ℝ, (∀ n, Continuous (F n)) ∧ (∀ n x, 0 ≤ F n x) ∧
      (∀ n x, F n x ≤ max M MG) ∧ (∀ n, ∀ x ∈ K, F n x = G x) ∧
      ∀ᵐ x ∂ρ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
  sorry

end AnalysisBase.Lp
