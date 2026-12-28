/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: monotone, local and consistent approximation schemes

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 3.4 (`chapter3-HJ.tex`, lines
817–851). The definitions were
moved here unchanged from `NumericsBase.Schemes.MonotoneSchemes` on 10 December 2026
(`docs/SPEC_CHANGES.md`).

## Main definitions

* `NumericsBase.Schemes.IsLocallyFiniteSet`: a set meeting every compact set in a finite set.
* `NumericsBase.Schemes.IsLocalScheme`: the locality condition (lines 829–835).
* `NumericsBase.Schemes.IsMonotoneScheme`: the monotonicity condition (lines 837–843).
* `NumericsBase.Schemes.IsConsistentScheme`: the consistency condition (lines 845–851).
-/

set_option autoImplicit false

open Filter Topology

noncomputable section

namespace NumericsBase.Schemes

/-- A subset `X ⊆ ℝⁿ` is locally finite if its intersection with every compact set is finite. -/
def IsLocallyFiniteSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → (X ∩ K).Finite

/-- **Locality condition** (`chapter3-HJ.tex`, lines 829–835): there exists `ε_k > 0` with
`ε_k → 0` such that for `x ∈ X_k ∩ U`, `M_k u x` depends only on the values of `u` on
`X_k ∩ ball x (ε_k)`. -/
def IsLocalScheme {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (M : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ k, ∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x ∈ X k ∩ U,
      (∀ y ∈ X k ∩ Metric.ball x (ε k), u y = v y) → M k u x = M k v x

/-- **Monotonicity condition** (`chapter3-HJ.tex`, lines 837–843): if `u` touches `v` from above
at `x ∈ X_k ∩ U` on `X_k` (i.e. `u x = v x` and `v y ≤ u y` for all `y ∈ X_k`), then
`M_k u x ≤ M_k v x`. -/
def IsMonotoneScheme {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (M : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ k, ∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x ∈ X k ∩ U,
    u x = v x → (∀ y ∈ X k, v y ≤ u y) → M k u x ≤ M k v x

/-- **Consistency condition** (`chapter3-HJ.tex`, lines 845–851): `U` is open, as the book
assumes at line 814, and for every `s_k → 0`, `φ ∈ C¹(U)`, `x ∈ U`, and `x_k ∈ X_k` with
`x_k → x`, we have `M_k (φ + s_k) x_k → F x (φ x) (gradient φ x)`. On an open `U` the gradient
of `φ` at `x ∈ U` depends only on `φ` near `x`; the predicate is false when `U` is not open. -/
def IsConsistentScheme {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (M : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen U ∧ ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) →
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 φ U →
      ∀ x ∈ U, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ k, xSeq k ∈ X k) → Tendsto xSeq atTop (𝓝 x) →
          Tendsto (fun k => M k (fun y => φ y + s k) (xSeq k)) atTop
            (𝓝 (F x (φ x) (gradient φ x)))

end NumericsBase.Schemes

end
