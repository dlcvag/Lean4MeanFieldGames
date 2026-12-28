/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: monotone, coercive and hemicontinuous operators

Definitions only. This file is part of the trusted specification layer.

An operator is a total map `A : X → StrongDual ℝ X`. Monotonicity and coercivity constrain it only
on a set `D`, so values outside `D` don't matter for them. Hemicontinuity tests the segments between
points of `D`, so values outside `D` don't matter if `D` is convex, and otherwise they can.

## Main definitions

* `AnalysisBase.Monotone.IsMonotoneOperator`: `⟨A v₁ - A v₂, v₁ - v₂⟩ ≥ 0` on `D`.
* `AnalysisBase.Monotone.IsCoerciveOperator`: the normalized pairing tends to `+∞` along `D`.
* `AnalysisBase.Monotone.IsHemicontinuousOperator`: continuity of pairings along segments between
  points of `D`.
-/

open Filter

namespace AnalysisBase.Monotone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `A` is *monotone on `D`* if `⟨A v₁ - A v₂, v₁ - v₂⟩ ≥ 0` for all `v₁, v₂ ∈ D`. -/
def IsMonotoneOperator (D : Set X) (A : X → StrongDual ℝ X) : Prop :=
  ∀ ⦃v₁⦄, v₁ ∈ D → ∀ ⦃v₂⦄, v₂ ∈ D → 0 ≤ (A v₁ - A v₂) (v₁ - v₂)

/-- `A` is *coercive on `D`* if there is `v₀ ∈ D` such that
`⟨A v - A v₀, v - v₀⟩ / ‖v‖ → +∞` as `‖v‖ → ∞` with `v ∈ D`.

If `D` is bounded, the limit is over the empty filter, so every nonempty bounded `D` qualifies. -/
def IsCoerciveOperator (D : Set X) (A : X → StrongDual ℝ X) : Prop :=
  ∃ v₀ ∈ D, Tendsto (fun v : X => (A v - A v₀) (v - v₀) / ‖v‖)
    (Bornology.cobounded X ⊓ 𝓟 D) atTop

/-- `A` is *hemicontinuous on `D`* if for all `u, v ∈ D` and `w ∈ X`, the map
`t ↦ ⟨A ((1 - t) u + t v), w⟩` is continuous on `[0, 1]`. -/
def IsHemicontinuousOperator (D : Set X) (A : X → StrongDual ℝ X) : Prop :=
  ∀ ⦃u⦄, u ∈ D → ∀ ⦃v⦄, v ∈ D → ∀ w : X,
    ContinuousOn (fun t : ℝ => A ((1 - t) • u + t • v) w) (Set.Icc 0 1)

end AnalysisBase.Monotone
