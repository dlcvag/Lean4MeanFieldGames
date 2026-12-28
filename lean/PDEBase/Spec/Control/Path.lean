/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the path of a velocity

Definitions only. This file is part of the trusted specification layer. The definitions were moved
here unchanged from `PDEBase.Control.ActionValueBasics` on 10 December 2026
(`docs/SPEC_CHANGES.md`), because the Cauchy value function of `PDEBase.Spec.Control.CauchyValue`
is stated with `path`.

## Main definitions

* `PDEBase.Control.Euc`: the Euclidean space `ℝ^d`.
* `PDEBase.Control.path`: the path `s ↦ x + ∫ σ in t..s, ω σ`.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

/-- The Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The path `s ↦ x + ∫ σ in t..s, ω σ`, so `γ t = x`. Where `ω` is integrable on an interval
around `t`, `γ` is absolutely continuous there with `γ' = ω` a.e.; otherwise the integral may take
Lean's value `0`. -/
def path (x : Euc d) (t : ℝ) (ω : ℝ → Euc d) (s : ℝ) : Euc d := x + ∫ σ in t..s, ω σ

end PDEBase.Control

end
