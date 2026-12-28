/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: extended-real convex analysis

Definitions only. This file is part of the trusted specification layer. Functions take values in
`EReal`. Mathlib has no scalar multiplication on `EReal`, so convexity of such a function is stated
in theorems as convexity of its real values on the set where it's finite.

## Main definitions

* `AnalysisBase.Convex.IsProper`: never `⊥`, and finite somewhere.
* `AnalysisBase.Convex.subdifferential`: continuous linear supporting functionals at a finite point.
* `AnalysisBase.Convex.conjugate`: the Fenchel conjugate on the continuous dual.
* `AnalysisBase.Convex.infConvolution`: infimal convolution.
* `AnalysisBase.Convex.ERealConvex`: convexity of an extended-real function that need not be
  proper (Ekeland and Témam).
-/

namespace AnalysisBase.Convex

/-- An extended-real function never takes bottom and is finite somewhere. -/
def IsProper {E : Type*} (f : E → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

/-- Continuous supporting functionals at a finite point. -/
def subdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {p | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}

/-- Fenchel conjugate for the continuous real dual. -/
noncomputable def conjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (p : StrongDual ℝ E) : EReal :=
  ⨆ x, (p x : EReal) - f x

/-- Infimal convolution, with the convention of Ekeland and Temam that a sum containing `⊤` is `⊤`,
so that `(+∞) + (-∞) = +∞`. Its values may include `⊥` without further assumptions. -/
noncomputable def infConvolution {E : Type*} [AddCommGroup E]
    (f g : E → EReal) (x : E) : EReal :=
  ⨅ y, if f y = ⊤ ∨ g (x - y) = ⊤ then ⊤ else f y + g (x - y)

/-- **Convexity of an extended-real function** (I. Ekeland and R. Témam, *Convex Analysis and
Variational Problems*, Ch. I, §2.1, Definition 2.1, eq. (2.1), printed p. 7).
A function `F : E → EReal` (not assumed proper) is convex if
`F (t • u + (1 - t) • v) ≤ t * F u + (1 - t) * F v` for all `u, v ∈ E` and `t ∈ [0, 1]` whenever
the right-hand side is defined (i.e., `F u` and `F v` are not opposite infinities `⊤` and `⊥`). -/
def ERealConvex {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → EReal) : Prop :=
  ∀ u v : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ¬(F u = ⊤ ∧ F v = ⊥) → ¬(F u = ⊥ ∧ F v = ⊤) →
    F (t • u + (1 - t) • v) ≤ (t : EReal) * F u + ((1 - t : ℝ) : EReal) * F v

end AnalysisBase.Convex
