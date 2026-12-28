/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the `p`-power map

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.Monotone.powerMap`: `v ↦ ‖v‖ ^ (p - 2) • v` on a real normed space, the pointwise
  form of the duality map of `L^p` and of the `p`-Laplacian.

The definition moved unchanged from `AnalysisBase.Monotone.PowerMap`, which imports this file.
-/

noncomputable section

namespace AnalysisBase.Monotone

/-- **The `p`-power duality map on a real normed space.** Sends `v : E` to `‖v‖ ^ (p - 2) • v`.
Because scalar multiplication on `0 : E` vanishes for every real scalar, `powerMap p 0 = 0` for all
`p : ℝ` (including `1 < p < 2` and `p = 2`). -/
def powerMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) (v : E) : E :=
  ‖v‖ ^ (p - 2) • v

end AnalysisBase.Monotone
