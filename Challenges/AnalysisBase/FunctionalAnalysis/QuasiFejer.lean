/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: quasi-Fejér sequences with divergent step sizes
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- The summability part of the quasi-Fejér lemma, with the last conclusion in the form
"`b_n < δ` for infinitely many `n`". -/
theorem quasi_fejer_frequently {E a b e lam : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (hlam : ∀ n, 0 < lam n)
    (h : ∀ n, E (n + 1) + a n + lam n * b n ≤ E n + e n) (hsum : Summable e) :
    (∃ L, Tendsto E atTop (𝓝 L)) ∧ Summable a ∧ Summable (fun n => lam n * b n) ∧
      (¬ Summable lam → ∀ δ > 0, ∃ᶠ n in atTop, b n < δ) := by
  sorry

/-- Quasi-Fejér lemma, in the form `liminf b = 0`. -/
theorem quasi_fejer {E a b e lam : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (hlam : ∀ n, 0 < lam n)
    (h : ∀ n, E (n + 1) + a n + lam n * b n ≤ E n + e n) (hsum : Summable e) :
    (∃ L, Tendsto E atTop (𝓝 L)) ∧ Summable a ∧ Summable (fun n => lam n * b n) ∧
      (¬ Summable lam → Filter.liminf b atTop = 0) := by
  sorry

/-- The step sizes `λ_n = (n+1)^(-q)`, `1 - 1/κ < q ≤ 1`, are not summable, while
their `κ' = κ / (κ - 1)` powers are (recall `1/κ' = 1 - 1/κ`). -/
theorem stepsize_example {κ q : ℝ} (hκ : 1 < κ) (hq : 1 - 1 / κ < q) (hq1 : q ≤ 1) :
    (¬ Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-q)) ∧
      Summable fun n : ℕ => (((n : ℝ) + 1) ^ (-q)) ^ (κ / (κ - 1)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
