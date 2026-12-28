/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# Challenge: functions continuous up to the boundary and `W^{1,p}_0`

Theorem 9.17 of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
for a bounded open set `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary in the sense of
`AnalysisBase.Domains.HasLipschitzBoundary`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Brezis, Theorem 9.17.** Let `Ω` be a bounded open set with Lipschitz boundary, `1 ≤ p < ∞`
and `u ∈ W^{1,p}(Ω)` equal almost everywhere to a function `f` continuous on `closure Ω`. Then
`u ∈ W^{1,p}_0(Ω)` if and only if `f = 0` on the boundary of `Ω`. -/
theorem mem_w1p0Submodule_iff_forall_frontier_eq_zero
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) {f : Ambient (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (Ambient (n + 1)))))
    (huf : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f) :
    u ∈ w1p0Submodule volume Ω p ↔ ∀ z ∈ frontier (Ω : Set (Ambient (n + 1))), f z = 0 := by
  sorry

end AnalysisBase.Sobolev
