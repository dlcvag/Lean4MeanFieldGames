/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Challenge: the parameter lemma of the subquadratic time-dependent mean-field game paper

Standalone target statements for Lemma 2.1 of Gomes–Pimentel–Sánchez-Morgado, *Time-Dependent
Mean-Field Games in the Subquadratic Case* (2015), and for the remark that follows it.

The lemma asserts that, below a threshold in `α`, the exponents of Section 10 of the paper can be
chosen so that conditions (35)–(43), (45)–(46) and (49)–(50) hold together. The paper proves it
with Mathematica. Two targets are stated: every `0 < α < threshold d γ` is admissible, and
`2 / (d - 2) < threshold d γ`.

Divergences from the paper, each deliberate:
* `β₀` of Section 10 is chosen with the other parameters. The lemma's list omits it.
* `υ < 1` replaces `υ ≤ 1` of (35), since `a_υ` of (36) is undefined at `υ = 1`.
* The hypotheses `1 < γ < 2` and `0 < α` are explicit. The lemma states only `d > 2`.
* The dimension `d` is a real number greater than 2.
* The lemma claims some `α_{γ,d}` strictly above the threshold. Here only `α < threshold d γ`
  is claimed.
Preserve these definitions and statements when filling the two proof holes. -/

set_option autoImplicit false
noncomputable section

namespace SubquadraticMFGParameters

/-- The lower bound for `α_{γ,d}` exactly as printed in Lemma 2.1. For `d > 2` and `1 < γ < 2`
the denominator is not zero, so the division is genuine. -/
def threshold (d γ : ℝ) : ℝ :=
  (-4 * (-4 + γ) ^ 2 * (-1 + γ) * γ ^ 2
      + 2 * d * (-4 + (-2 + γ) * γ) * (-4 + (-4 + γ) * (-2 + γ) * γ)) /
    ((-2 + d) * (-4 + γ) * (-1 + γ) * γ * (-2 * (-4 + γ) * γ + d * (-4 + (-2 + γ) * γ)))

/-- Conditions (35)–(43), (45)–(46) and (49)–(50) of the paper, with `β₀` of Section 10.
The primed `r'`, `p'` are the paper's `r̃`, `p̃`, and `a`, `b` are its `a_υ`, `b_υ`.
Equations with a reciprocal on the left, such as (40), are satisfied by `0` when the right side
is `0`; the strict inequalities (37) and (39) rule that out. -/
def Admissible (d γ α : ℝ) : Prop :=
  ∃ β₀ lam ζ υ θ a b r r' p p' F G : ℝ,
    1 ≤ β₀ ∧ β₀ < d / (d - 2) ∧
    -- (35)
    0 ≤ υ ∧ υ < 1 ∧ 1 < θ ∧
    -- (36)
    b = d * (α + 1) * β₀ * θ / ((α + 1) * d * υ + θ * β₀ * (d - 2) * (1 - υ)) ∧
    a = (α + 1) / (1 - υ) ∧
    -- (37)
    d / 2 < p ∧ r = p * (d * (θ - 1) + 2) / (2 * p - d) ∧
    -- (38)
    d / 2 < b / a * ((a - α) / α) ∧
    -- (39)
    0 ≤ ζ ∧ ζ ≤ 1 ∧ d / 2 < p' * ((r' - 1) / r') ∧
    -- (40)
    1 / p' = (1 - ζ) / ((1 + 1 / α) * (d / (d - 2))) + ζ / (b / α) ∧
    -- (41)
    1 / r' = (1 - ζ) / (1 + 1 / α) + ζ / (a / α) ∧
    -- (42)
    0 ≤ lam ∧ lam ≤ 1 ∧ 1 / (2 * (γ - 1) * r) = lam / γ + (1 - lam) / F ∧
    -- (43)
    1 / (2 * (γ - 1) * p) = lam / γ + (1 - lam) / G ∧
    -- (45)
    F / γ = a / α ∧
    -- (46)
    G / γ = b / α ∧
    -- (49)
    (1 - lam) * (γ - 1) * (4 * ζ - γ * ζ) / (2 - γ)
        * (r * υ * α * (1 - 1 / θ) / (β₀ * (θ - 1))) < 1 ∧
    -- (50)
    (1 - lam) * (γ - 1) * (2 + γ * ζ) / γ
        * (r * υ * α * (1 - 1 / θ) / (β₀ * (θ - 1))) < 1

namespace Theorems

/-- Lemma 2.1, in the range the printed bound describes. -/
theorem admissible_of_lt_threshold {d γ α : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hα : 0 < α) (h : α < threshold d γ) : Admissible d γ α := by
  sorry

/-- The remark after Lemma 2.1. -/
theorem two_div_lt_threshold {d γ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) :
    2 / (d - 2) < threshold d γ := by
  sorry

end Theorems

end SubquadraticMFGParameters
