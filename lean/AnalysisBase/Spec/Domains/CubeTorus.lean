/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Specification: reading cube functions on the torus

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.Domains.cubeToTorus`: a function on coordinate space read on the torus through
  the cell section `torusSection`, which chooses the `(0,1]^d` representative.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace AnalysisBase.Domains

noncomputable section

/-- Read a coordinate-space function on the torus using the existing cell section.
No periodicity is needed: this chooses the `(0,1]^d` representative. -/
def cubeToTorus {d : ℕ} {E : Type*} (f : (Fin d → ℝ) → E)
    (x : UnitAddTorus (Fin d)) : E :=
  f (WithLp.ofLp (torusSection d x))

end

end AnalysisBase.Domains
