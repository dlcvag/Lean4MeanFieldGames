/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergyHolder

/-!
# The pairing of a time slice, `hp4` and the exponent (packet P15, paper 2216–2222)

Record: `docs/proposals/GR-UNIQUENESS.md`. No new definition.

* `hp4_critical`: Assumption `hp4`, `r > Nq/(Nq + q - N)`, is the condition `q' < N r/(N - r)` for
  `r < N` (the paper: "equivalent to `1/q' > 1/r - 1/N`", 2214–2216), in the form the Sobolev
  inequalities of the library ask for.

(The former `slice_pairing_converge`, the Sobolev-Poincare route that avoided Simon's theorem, was
removed when the proof of `lem81` was redone as the paper prints it: `LocalEnergySimonMain`.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

section Pair

variable {n : ℕ}

/-- **`hp4` is the critical-exponent condition** (2214–2216). -/
theorem hp4_critical {q r : ℝ} (hq : 1 < q) (hp4 : HypothesisUniqueness (n + 1) q r) :
    ENNReal.ofReal r < ((n + 1 : ℕ) : ℝ≥0∞) →
      ENNReal.ofReal (conjExp q) <
        ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal r / (((n + 1 : ℕ) : ℝ≥0∞) - ENNReal.ofReal r) := by
  intro h
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by simp only [hN]; positivity
  have hNe : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal N := (ENNReal.ofReal_natCast _).symm
  rw [hNe] at h ⊢
  have hr0 : 0 < r := by
    unfold HypothesisUniqueness at hp4
    have hden : 0 < N * q + q - N := by nlinarith
    exact lt_of_le_of_lt (div_nonneg (by positivity) hden.le) hp4
  have hrN : r < N := (ENNReal.ofReal_lt_ofReal_iff hNpos).1 h
  have hq1 : 0 < q - 1 := by linarith
  have hden : 0 < N * q + q - N := by nlinarith
  have hp4' : N * q < r * (N * q + q - N) := by
    unfold HypothesisUniqueness at hp4
    exact (div_lt_iff₀ hden).1 hp4
  rw [← ENNReal.ofReal_sub _ hr0.le, ← ENNReal.ofReal_mul hNpos.le,
    ← ENNReal.ofReal_div_of_pos (sub_pos.2 hrN)]
  rw [ENNReal.ofReal_lt_ofReal_iff (div_pos (mul_pos hNpos hr0) (sub_pos.2 hrN))]
  unfold conjExp
  rw [div_lt_div_iff₀ hq1 (sub_pos.2 hrN)]
  nlinarith

end Pair

end GomesRicciardiChallenge
end
