/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: unimodal functions on circles

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `PDEBase.Elliptic.IsUnimodalOn`: a nonconstant real function on a set `S` homeomorphic to a
  circle that, along some parametrization `γ : Circle ≃ₜ S`, is monotone on `[0, θ₀]` and antitone
  on `[θ₀, 2π]` for some `θ₀ ∈ (0, 2π)`.
-/

open Set

namespace PDEBase.Elliptic

/-- A real-valued function `g` is **unimodal** on `S` if it is nonconstant on `S` and there exists
a circle parametrization `γ : Circle ≃ₜ S` and an angle `θ₀ ∈ (0, 2π)` such that
`t ↦ g (γ (Circle.exp t))` is monotone on `[0, θ₀]` and antitone on `[θ₀, 2π]`. -/
def IsUnimodalOn {X : Type*} [TopologicalSpace X] (g : X → ℝ) (S : Set X) : Prop :=
  (∃ p ∈ S, ∃ q ∈ S, g p ≠ g q) ∧
  ∃ (γ : Circle ≃ₜ S) (θ₀ : ℝ), 0 < θ₀ ∧ θ₀ < 2 * Real.pi ∧
    MonotoneOn (fun t : ℝ => g (γ (Circle.exp t))) (Icc 0 θ₀) ∧
    AntitoneOn (fun t : ℝ => g (γ (Circle.exp t))) (Icc θ₀ (2 * Real.pi))

end PDEBase.Elliptic
