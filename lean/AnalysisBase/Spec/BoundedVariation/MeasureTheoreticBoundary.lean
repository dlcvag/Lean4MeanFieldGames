/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: measure-theoretic interior, exterior and boundary

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.BoundedVariation.measureTheoreticInterior` and
  `AnalysisBase.BoundedVariation.measureTheoreticExterior`: the points at which the complement,
  respectively the set, has Lebesgue density `0` with respect to closed balls (Evans–Gariepy
  2015, Definition 5.13, p. 250).
* `AnalysisBase.BoundedVariation.measureTheoreticBoundary`: the complement of their union
  (Evans–Gariepy 2015, Definition 5.7, p. 235, and the Remark on p. 250).
-/

set_option autoImplicit false

namespace AnalysisBase.BoundedVariation

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-- **Measure-theoretic interior** (Evans–Gariepy, Definition 5.13, p. 250): the set of points
`x ∈ ℝ^n` at which `Eᶜ` has Lebesgue density `0` with respect to closed balls `B(x, r)`. For
Lebesgue-measurable `E`, these are the points of density `1` of `E`
(`mem_measureTheoreticInterior_iff_tendsto_one`). -/
def measureTheoreticInterior {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Tendsto (fun r : ℝ => volume (closedBall x r \ s) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 0)}

/-- **Measure-theoretic exterior** (Evans–Gariepy, Definition 5.13, p. 250): the set of points
`x ∈ ℝ^n` at which `E` has Lebesgue density `0` with respect to closed balls `B(x, r)`. -/
def measureTheoreticExterior {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Tendsto (fun r : ℝ => volume (closedBall x r ∩ s) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 0)}

/-- **Measure-theoretic boundary** (Evans–Gariepy, Definition 5.7, p. 235, and Remark after
Definition 5.13, p. 250): the complement `ℝ^n \ (I ∪ O)` of the union of the measure-theoretic
interior and exterior. -/
def measureTheoreticBoundary {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  univ \ (measureTheoreticInterior s ∪ measureTheoreticExterior s)

end AnalysisBase.BoundedVariation
