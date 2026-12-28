/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: Poincaré's inequality on balls with exponent `p*` (Evans–Gariepy, Theorem 4.9)
-/

open MeasureTheory Metric TopologicalSpace
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-- **Theorem 4.9** (Evans–Gariepy, Section 4.5, p. 165), in dimension `n + 1`: for `1 ≤ p < n + 1`
there is a constant `C`, depending only on `n` and `p`, such that for every ball `B(x, r)` and every
`u ∈ W^{1,p}(B(x, r))`,
`(⨍_B |u - (u)_B|^{p*})^{1/p*} ≤ C r (⨍_B |∇u|^p)^{1/p}`, `p* = (n + 1) p / (n + 1 - p)`. The
conclusion is in `lintegral` form, so finiteness of the left side is part of the claim. -/
theorem ball_sobolev_poincare {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (x : Ambient (n + 1)) {r : ℝ} (_ : 0 < r)
      (u : W1p volume (⟨ball x r, isOpen_ball⟩ : TopologicalSpace.Opens (Ambient (n + 1)))
        (ENNReal.ofReal p)),
      (⨍⁻ y in ball x r, ‖TauCeti.W1p.value u y - ⨍ z in ball x r, TauCeti.W1p.value u z‖ₑ ^
          (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume) ^
              (((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p)) ≤
        C * ENNReal.ofReal r *
          (⨍⁻ y in ball x r, ‖TauCeti.W1p.gradient u y‖ₑ ^ p ∂volume) ^ (1 / p) := by
  sorry

end AnalysisBase.Sobolev
