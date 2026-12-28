/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Definitions for the parameter lemma of the subquadratic paper

The solution-side copy of the definitions in the paper's challenge,
`Challenges.Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`. The challenge imports Mathlib
only and states these definitions itself; the proofs use this copy, and the challenge checker
requires the two to be identical. The namespace is the challenge's, `SubquadraticMFGParameters`,
and not this file's path, so that the names agree with the challenge.
-/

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

end SubquadraticMFGParameters
