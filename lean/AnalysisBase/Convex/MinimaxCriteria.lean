/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Elementary minimax inequality and sufficient saddle-point criterion

This module provides the general minimax inequality and a sufficient criterion for saddle points
of real-valued functions on arbitrary product sets, following I. Ekeland and R. Témam,
*Convex Analysis and Variational Problems* (SIAM, 1999), Chapter VI, Section 1, Propositions 1.1
and 1.3 (printed pp. 166 and 168).

Both results are thin restatements in the book's real-valued setting of Mathlib's order-theoretic
saddle-point API (`Mathlib.Order.SaddlePoint`), taking suprema and infima in `EReal` so that no
boundedness or nonemptiness assumptions on the sets `A` and `B` are required.

## Main declarations

* `AnalysisBase.Convex.minimax_inequality`: Ekeland–Témam, Proposition VI.1.1, p. 166
  (`Minimax-Inequality`).
* `AnalysisBase.Convex.isSaddlePointOn_of_le_of_ge`: Ekeland–Témam, Proposition VI.1.3, p. 168
  (`Saddle-Point-Sufficient-Criterion`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnalysisBase.Convex

/-- **Minimax inequality** (`Minimax-Inequality`, I. Ekeland and R. Témam, *Convex Analysis and
Variational Problems*, Ch. VI, §1, Proposition 1.1, eq. (1.1), printed p. 166).
For any real-valued function `L : E → F → ℝ` on arbitrary sets `A ⊆ E` and `B ⊆ F`,
`sup_{p ∈ B} inf_{u ∈ A} L(u, p) ≤ inf_{u ∈ A} sup_{p ∈ B} L(u, p)` in `EReal`.

Comparison with the source's wording:
* Ekeland and Témam consider `L : A × B → ℝ` and take `Sup` and `Inf` in `ℝ̄` (allowing `±∞` when
  `A` or `B` is empty or `L` is unbounded). Lifting `L u p` to `EReal` captures this directly via
  Mathlib's `iSup₂_iInf₂_le_iInf₂_iSup₂`. -/
theorem minimax_inequality {E F : Type*} {A : Set E} {B : Set F} (L : E → F → ℝ) :
    (⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal)) ≤ ⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal) :=
  iSup₂_iInf₂_le_iInf₂_iSup₂ A B fun u p => (L u p : EReal)

/-- **Sufficient criterion for a saddle point** (`Saddle-Point-Sufficient-Criterion`, I. Ekeland
and R. Témam, *Convex Analysis and Variational Problems*, Ch. VI, §1, Proposition 1.3,
eqs. (1.10)–(1.12), printed p. 168).
If there exist `u₀ ∈ A`, `p₀ ∈ B`, and `α : ℝ` such that `L u₀ p ≤ α` for all `p ∈ B` and
`α ≤ L u p₀` for all `u ∈ A`, then `(u₀, p₀)` is a saddle point of `L` on `A × B`, and
`α = inf_{u ∈ A} sup_{p ∈ B} L(u, p) = sup_{p ∈ B} inf_{u ∈ A} L(u, p)` in `EReal`.

Comparison with the source's wording:
* As in `minimax_inequality`, the minimax and maximin values of the real-valued function `L` are
  taken in `EReal`, where they equal `(α : EReal)` by `isSaddlePointOn_value`. -/
theorem isSaddlePointOn_of_le_of_ge {E F : Type*} {A : Set E} {B : Set F}
    (L : E → F → ℝ) {u₀ : E} (hu₀ : u₀ ∈ A) {p₀ : F} (hp₀ : p₀ ∈ B) {α : ℝ}
    (hle : ∀ p ∈ B, L u₀ p ≤ α) (hge : ∀ u ∈ A, α ≤ L u p₀) :
    IsSaddlePointOn A B L u₀ p₀ ∧
      (α : EReal) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) ∧
      (α : EReal) = (⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal)) := by
  have hsp : IsSaddlePointOn A B L u₀ p₀ := fun u hu p hp => (hle p hp).trans (hge u hu)
  have hval : L u₀ p₀ = α := le_antisymm (hle p₀ hp₀) (hge u₀ hu₀)
  have hspE : IsSaddlePointOn A B (fun u p => (L u p : EReal)) u₀ p₀ :=
    fun u hu p hp => EReal.coe_le_coe_iff.mpr (hsp u hu p hp)
  obtain ⟨h1, h2⟩ := isSaddlePointOn_value hu₀ hp₀ hspE
  rw [hval] at h1 h2
  exact ⟨hsp, h1.symm, h2.symm⟩

end AnalysisBase.Convex
