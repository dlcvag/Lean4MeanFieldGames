/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.OuterNormal
import AnalysisBase.Spec.Domains.LipschitzBoundary

/-!
# Challenge: the outer unit normal of a bounded Lipschitz domain

A bounded open set with Lipschitz boundary has an outer unit normal for which the divergence
theorem holds (Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, §4.2 and §5.8).
-/

set_option autoImplicit false

open MeasureTheory Set

namespace AnalysisBase.Domains

/-- **The divergence theorem on Lipschitz domains.** A bounded open set with Lipschitz boundary
has an outer unit normal. -/
theorem exists_isOuterUnitNormal_of_lipschitz {n : ℕ} {Ω : Set (Ambient (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ ν : Ambient (n + 1) → Ambient (n + 1), IsOuterUnitNormal Ω ν := by
  sorry

end AnalysisBase.Domains
