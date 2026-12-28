/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Specification: the Euclidean gradient field of a torus Sobolev function

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.Sobolev.Torus.gradientField`: the vector field `x ↦ (∂₁u(x), …, ∂_d u(x))` in
  `EuclideanSpace ℝ (Fin d)`, assembled from the chosen representatives of the coordinate weak
  derivatives of `u ∈ W^{1,p}`.

The definition moved unchanged from `AnalysisBase.Sobolev.Torus`, which imports this file.
-/

open MeasureTheory
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.Torus

noncomputable section

/-- The Euclidean vector field assembled from the coordinate weak derivatives. -/
def gradientField {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun x => WithLp.toLp 2 (fun i => gradient i u x)

end

end AnalysisBase.Sobolev.Torus
