/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Modifications copyright (c) 2026 Diogo Gomes.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbdulRahman M. Alharbi, Diogo Gomes
-/
import Mathlib

/-!
# Specification: the extended inverse of a coupling

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `MFG.Systems.IsExtendedInverse`: `gInv ≥ 0`, `g (gInv z) = z` for `z ≥ g 0`, and `gInv z = 0`
  for `z < g 0`.
* `MFG.Systems.extendedInverse`: the canonical choice, some `m ≥ 0` with `g m = z` when there is
  one, and `0` otherwise.

Adapted from a private formalization; the owner's records hold the source file and commit.
-/

noncomputable section

namespace MFG.Systems

/-- An **extended inverse** of `g : [0, ∞) → ℝ` is a mapping `gInv : ℝ → [0, ∞)` satisfying:
i. `g (gInv z) = z` for all `z ≥ g 0`;
ii. `gInv z = 0` for all `z < g 0`. -/
def IsExtendedInverse (g gInv : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, 0 ≤ gInv z) ∧
  (∀ z : ℝ, g 0 ≤ z → g (gInv z) = z) ∧
  (∀ z : ℝ, z < g 0 → gInv z = 0)

/-- The canonical extended inverse `g⁻¹ : ℝ → [0, ∞)`: some `m ≥ 0` with `g m = z` if there is
one, and `0` otherwise. -/
def extendedInverse (g : ℝ → ℝ) (z : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℝ, 0 ≤ m ∧ g m = z then Classical.choose h else 0

end MFG.Systems
