/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Challenge: the parameter lemma of the superquadratic time-dependent mean-field game paper

A standalone target statement for Lemma 7.2 of Gomes–Pimentel–Sánchez-Morgado, *Time-Dependent
Mean-Field Games in the Superquadratic Case* (2016): below the exponent `2 / (d (1 + μ) - 2)` of
its Assumption A10, the parameters of its Section 7 can be chosen so that the Lipschitz estimate
closes.

There are no definitions: the paper's `r_θ` of (7) and `p_{υ,θ}` of (8) are written out in the
statement. Divergences from the paper, each deliberate:
* The hypothesis `0 < α` is explicit. The paper leaves it to its assumption on the coupling, and
  the lemma is false without it, since `p_{υ,θ}` has `α` in its denominator.
* The dimension `d` is a real number greater than 2.
* The primed `θ'`, `υ'` are the paper's `θ̃`, `υ̃`.
Preserve this statement when filling the proof hole. -/

set_option autoImplicit false
noncomputable section

namespace SuperquadraticMFGParameters

namespace Theorems

/-- **Lemma 7.2.** Below the exponent `2 / (d (1 + μ) - 2)`, the parameters of Section 7 of the
paper can be chosen. Here `r_θ = (d (θ - 1) + 2) / 2` is the paper's (7), and
`p_{υ,θ} = θ β₀ / (θ + υ - θ υ) / α` is its (8). -/
theorem exists_parameters {d μ α : ℝ} (hd : 2 < d) (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hα₀ : 0 < α) (hα : α < 2 / (d * (1 + μ) - 2)) :
    ∃ β₀ θ θ' υ υ' : ℝ,
      1 ≤ β₀ ∧ β₀ < d * (1 + μ) / (d * (1 + μ) - 2) ∧
      1 < θ ∧ 1 < θ' ∧ 0 ≤ υ ∧ υ ≤ 1 ∧ 0 ≤ υ' ∧ υ' ≤ 1 ∧
      d < θ * β₀ / (θ + υ - θ * υ) / α ∧
      d / 2 < θ' * β₀ / (θ' + υ' - θ' * υ') / α ∧
      2 * (1 + μ) * α / ((1 - μ) * β₀)
          * ((d * (θ - 1) + 2) / 2 * υ / θ + (d * (θ' - 1) + 2) / 2 * υ' / θ') < 1 := by
  sorry

end Theorems

end SuperquadraticMFGParameters
