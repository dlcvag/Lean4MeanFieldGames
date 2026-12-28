/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Open sets with Lipschitz or `C¹` boundary: definitions

The definitions of `AnalysisBase.Domains.LipschitzBoundary`, kept here so that statements and
challenges can use them. An open set `Ω` of `ℝ^(n+1)` has a Lipschitz (respectively `C¹`) boundary
when, near each point of `frontier Ω`, after a rigid motion, `Ω` is the region strictly above the
graph of a Lipschitz (respectively `C¹`) function of the other `n` coordinates, the first coordinate
being the normal one. This is the setting of Evans, *Partial Differential Equations*, 2nd ed.,
Appendix C.1, and Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, §4.2.
-/

open Metric Set
open scoped NNReal

namespace AnalysisBase.Domains

/-- The ambient Euclidean space `ℝ^n`. -/
abbrev Ambient (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The model space `ℝ × ℝ^n` with its Euclidean norm; the first coordinate is the normal one. -/
abbrev ChartSpace (n : ℕ) : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-- The region strictly above the graph of `φ`: the points `x` with `φ x.snd < x.fst`. -/
def graphRegion {E : Type*} (φ : E → ℝ) : Set (WithLp 2 (ℝ × E)) :=
  {x | φ x.snd < x.fst}

/-- A graph chart: a rigid motion `motion` of `ℝ^(n+1)` onto `ℝ × ℝ^n`, a `lip`-Lipschitz
function `graph` of the last `n` coordinates, and a radius. -/
structure LipschitzChart (n : ℕ) where
  /-- The rigid motion (rotation and translation) to the model space. -/
  motion : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n
  /-- The graph function. -/
  graph : Ambient n → ℝ
  /-- Its Lipschitz constant. -/
  lip : ℝ≥0
  /-- The radius of the chart ball. -/
  radius : ℝ
  /-- The graph function is Lipschitz. -/
  lipschitz : LipschitzWith lip graph
  /-- The radius is positive. -/
  radius_pos : 0 < radius

/-- The chart `c` fits `Ω` at `x`: its motion maps `Ω ∩ ball x r` onto the region above the graph
intersected with the image of the ball. -/
def LipschitzChart.Fits {n : ℕ} (c : LipschitzChart n) (Ω : Set (Ambient (n + 1)))
    (x : Ambient (n + 1)) : Prop :=
  c.motion '' (Ω ∩ ball x c.radius) = graphRegion c.graph ∩ c.motion '' ball x c.radius

/-- `Ω ⊆ ℝ^(n+1)` has a Lipschitz boundary: every point of `frontier Ω` has a fitting chart. -/
def HasLipschitzBoundary {n : ℕ} (Ω : Set (Ambient (n + 1))) : Prop :=
  ∀ x ∈ frontier Ω, ∃ c : LipschitzChart n, c.Fits Ω x

/-- `Ω ⊆ ℝ^(n+1)` has a `C¹` boundary: every point of `frontier Ω` has a fitting chart whose graph
function is `C¹`.  The graph function is also globally Lipschitz, which is no loss locally, because
a `C¹` graph agrees near the point with a globally Lipschitz one. -/
def HasC1Boundary {n : ℕ} (Ω : Set (Ambient (n + 1))) : Prop :=
  ∀ x ∈ frontier Ω, ∃ c : LipschitzChart n, c.Fits Ω x ∧ ContDiff ℝ 1 c.graph

end AnalysisBase.Domains
