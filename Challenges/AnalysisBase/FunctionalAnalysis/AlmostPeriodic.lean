/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.FunctionalAnalysis.AlmostPeriodic

/-!
# Challenge: periodic functions are almost periodic

Targets from `AnalysisBase.FunctionalAnalysis.AlmostPeriodic`, for Example 5.2 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-almostperiodic.tex`, lines 69–91).
Each statement is the proved one, with `sorry` for its proof.
-/

open BoundedContinuousFunction Filter Metric Set Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Example 5.2(1) for `(sℤ)ⁿ`-periodic functions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-almostperiodic.tex`, lines 72–82):
Every bounded uniformly continuous `(sℤ)ⁿ`-periodic function (`s > 0`) is almost periodic. -/
theorem isAlmostPeriodic_of_periodic_scale {n : ℕ} {s : ℝ} (hs : 0 < s)
    {V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ} (huc : UniformContinuous V)
    (hper : ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      V (x + WithLp.toLp 2 (fun i => s * (k i : ℝ))) = V x) :
    IsAlmostPeriodic V := by
  sorry

/-- **Example 5.2(1)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-almostperiodic.tex`, lines 72–82):
Every bounded uniformly continuous `ℤⁿ`-periodic function (`AnalysisBase.Domains.IsPeriodic`) is
almost periodic. -/
theorem isAlmostPeriodic_of_isPeriodic {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ} (huc : UniformContinuous V)
    (hper : AnalysisBase.Domains.IsPeriodic (V : EuclideanSpace ℝ (Fin n) → ℝ)) :
    IsAlmostPeriodic V := by
  sorry

/-- **Example 5.2(2)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-almostperiodic.tex`, lines 84–90):
A finite sum of bounded uniformly continuous functions, where the `i`-th summand is
`(sᵢℤ)ⁿ`-periodic for some `sᵢ > 0`, is almost periodic. -/
theorem isAlmostPeriodic_sum_of_periodic_scale {n : ℕ} {ι : Type*} (s : Finset ι)
    {V : ι → EuclideanSpace ℝ (Fin n) →ᵇ ℝ} {scale : ι → ℝ}
    (hpos : ∀ i ∈ s, 0 < scale i)
    (huc : ∀ i ∈ s, UniformContinuous (V i))
    (hper : ∀ i ∈ s, ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      V i (x + WithLp.toLp 2 (fun j => scale i * (k j : ℝ))) = V i x) :
    IsAlmostPeriodic (∑ i ∈ s, V i) := by
  sorry

end AnalysisBase.FunctionalAnalysis
