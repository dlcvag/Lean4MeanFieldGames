/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the derivative of a `C¹` function in `W^{2,∞}(a, b)` is Lipschitz

If `f` is `C¹` on `[a, b]` and `f ∈ W^{2,∞}(a, b)` (that is, `f`, a weak derivative `g` and a weak
second derivative `h` all lie in `L^∞(a, b)`), then the derivative of `f` within `[a, b]` is
Lipschitz on `[a, b]` with constant `‖h‖_{L^∞(a, b)}`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

/-- **The derivative of a `C¹` function in `W^{2,∞}(a, b)` is Lipschitz.** Let `f` be `C¹` on
`[a, b]` with `f, g, h ∈ L^∞(a, b)`, `g` a weak derivative of `f` and `h` a weak derivative of `g`
on `(a, b)`. Then `derivWithin f [a, b]` is Lipschitz on `[a, b]` with constant `‖h‖_{L^∞(a, b)}`.
-/
theorem lipschitzOnWith_derivWithin_of_weak_second_deriv {a b : ℝ} (hab : a < b) {f g h : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc a b))
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (hg : MemLp g ⊤ (volume.restrict (Ioo a b)))
    (hh : MemLp h ⊤ (volume.restrict (Ioo a b)))
    (hfg : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x in a..b, f x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hgh : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x in a..b, g x * deriv φ x = -∫ x in a..b, h x * φ x) :
    LipschitzOnWith (eLpNorm h ⊤ (volume.restrict (Ioo a b))).toNNReal
      (derivWithin f (Icc a b)) (Icc a b) := by
  sorry

end AnalysisBase.Sobolev
