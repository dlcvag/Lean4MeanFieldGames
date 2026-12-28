/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Challenge: Rellich subsequences on the space-time cylinder

Strong convergence of values for all Sobolev exponents `1 ≤ p ≤ ∞`, and simultaneous strong
value and weak Sobolev convergence for reflexive exponents, on `(0, T) × 𝕋^d` with `0 < T`.
The targets use the cylinder measure and Sobolev graph from the independent specification.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev

/-- A bounded cylinder Sobolev sequence has a subsequence whose values converge strongly in Lp,
for `1 ≤ p ≤ ∞`, including norm convergence in L∞ at the infinite exponent.
The limit is only asserted to belong to Lp. -/
theorem cylinder_rellich_subsequence {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → SobolevGraph d T p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (f : CylinderLp d T p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => valueMap d T p (u (φ n))) atTop (𝓝 f) := by
  sorry

/-- For `1 < p < ∞`, one subsequence converges weakly in the cylinder Sobolev graph and strongly
on values in Lp, with the strong limit equal to the value of the weak Sobolev limit. -/
theorem cylinder_rellich_strong_weak_limit {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {u : ℕ → SobolevGraph d T p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : SobolevGraph d T p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => valueMap d T p (u (φ n))) atTop (𝓝 (valueMap d T p v)) ∧
      ∀ F : StrongDual ℝ (SobolevGraph d T p),
        Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  sorry

end AnalysisBase.Sobolev
