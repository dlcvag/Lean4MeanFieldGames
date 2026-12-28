/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the Bregman divergence

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.Convex.bregman`: `D_Φ(a, b) = Φ a - Φ b - DΦ b (a - b)`, with the derivative `DΦ`
  given as data so that nothing depends on the junk value of `fderiv`.
-/

noncomputable section

namespace AnalysisBase.Convex

/-- The Bregman divergence `D_Φ(a, b) = Φ(a) - Φ(b) - DΦ(b)(a - b)`. -/
def bregman {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → ℝ) (DΦ : X → StrongDual ℝ X) (a b : X) : ℝ :=
  Φ a - Φ b - DΦ b (a - b)

end AnalysisBase.Convex
