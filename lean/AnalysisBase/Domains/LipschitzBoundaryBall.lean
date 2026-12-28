/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.C2CollarCharts

/-!
# Balls have a Lipschitz boundary

An open ball of `ℝ^(n+1)` is a `C²` domain (`isC2Domain_ball`), hence has a `C²` collar, hence a
Lipschitz boundary (`C2Collar.hasLipschitzBoundary`).
-/

open Metric Set

namespace AnalysisBase.Domains

/-- **An open ball has a Lipschitz boundary.** -/
theorem hasLipschitzBoundary_ball {n : ℕ} (c : Ambient (n + 1)) {R : ℝ} (hR : 0 < R) :
    HasLipschitzBoundary (ball c R) := by
  obtain ⟨δ, U, h⟩ := (isC2Domain_ball c hR).exists_collar (nonempty_ball.2 hR)
  exact h.hasLipschitzBoundary

end AnalysisBase.Domains
