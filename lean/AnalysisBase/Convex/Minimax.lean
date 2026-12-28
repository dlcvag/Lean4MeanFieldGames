/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Minimax Theorems and Saddle Points

This module provides the saddle-point optimality characterization, Von Neumann's minimax theorem on
compact convex sets, and Sion's minimax theorem for quasiconvex-quasiconcave functions with one
compact set (Ekeland and Témam, 1999, Chapter VI; Sion, 1958), adapted from Mathlib's
`Mathlib.Order.SaddlePoint` and `Mathlib.Topology.Sion`.

## Main results

* `AnalysisBase.Convex.isSaddlePointOn_iff_primal_dual_optimal`: a pair `(a, b) ∈ A × B` is a
  saddle point of `L` on `A × B` if and only if `a` is optimal for the primal problem, `b` is
  optimal for the dual problem, and the min-max equals the max-min
  (note `Saddle-Point-Iff-Primal-Dual-Optimal`).
* `AnalysisBase.Convex.von_neumann_minimax`: a separately continuous convex-concave function on a
  product of nonempty compact convex sets has a saddle point (note `Von-Neumann-Minimax`).
* `AnalysisBase.Convex.sion_minimax`: Sion's minimax theorem for quasiconvex lower semicontinuous
  and quasiconcave upper semicontinuous functions with one compact convex set (note `Sion-Minimax`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnalysisBase.Convex

/-- **Saddle Point Characterization via Primal-Dual Optimality**
(`Saddle-Point-Iff-Primal-Dual-Optimal`, Ekeland and Témam 1999, Chapter VI, Section 1,
Proposition 1.2, p. 167, and Section 3.1, p. 179): a pair `(a, b)` with `a ∈ A` and `b ∈ B` is a
saddle point of `L` on `A × B` if and only if `a` minimizes `x ↦ ⨆ y ∈ B, L x y` on `A`,
`b` maximizes `y ↦ ⨅ x ∈ A, L x y` on `B`, and the min-max value equals the max-min value. -/
theorem isSaddlePointOn_iff_primal_dual_optimal {E F β : Type*} [CompleteLinearOrder β]
    {A : Set E} {B : Set F} (L : E → F → β) {a : E} (ha : a ∈ A) {b : F} (hb : b ∈ B) :
    IsSaddlePointOn A B L a b ↔
      (⨆ y ∈ B, L a y) = (⨅ x ∈ A, ⨆ y ∈ B, L x y) ∧
      (⨅ x ∈ A, L x b) = (⨆ y ∈ B, ⨅ x ∈ A, L x y) ∧
      (⨅ x ∈ A, ⨆ y ∈ B, L x y) = (⨆ y ∈ B, ⨅ x ∈ A, L x y) := by
  constructor
  · intro h
    obtain ⟨h_sup_a, h_inf_b⟩ := (isSaddlePointOn_iff ha hb).mp h
    obtain ⟨h_infsup, h_supinf⟩ := isSaddlePointOn_value ha hb h
    exact ⟨h_sup_a.trans h_infsup.symm, h_inf_b.trans h_supinf.symm,
      h_infsup.trans h_supinf.symm⟩
  · rintro ⟨ha_opt, hb_opt, h_minmax⟩
    rw [isSaddlePointOn_iff' ha hb]
    exact le_of_eq (ha_opt.trans (h_minmax.trans hb_opt.symm))

/-- **Von Neumann's Minimax Theorem** (`Von-Neumann-Minimax`, Ekeland and Témam 1999, Chapter VI,
Section 2.1, Proposition 2.1, p. 171, and Remark 2.1, p. 174): a convex-concave separately
continuous real-valued function `L` on a product of nonempty compact convex subsets `A` and `B` of
real topological vector spaces admits a saddle point `(a, b) ∈ A × B`. -/
theorem von_neumann_minimax {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {A : Set E} {B : Set F} (L : E → F → ℝ)
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A) (hA_comp : IsCompact A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) (hB_comp : IsCompact B)
    (hL_conv : ∀ y ∈ B, ConvexOn ℝ A (fun x => L x y))
    (hL_conc : ∀ x ∈ A, ConcaveOn ℝ B (fun y => L x y))
    (hL_cont_x : ∀ y ∈ B, ContinuousOn (fun x => L x y) A)
    (hL_cont_y : ∀ x ∈ A, ContinuousOn (fun y => L x y) B) :
    ∃ a ∈ A, ∃ b ∈ B, IsSaddlePointOn A B L a b :=
  Sion.exists_isSaddlePointOn hA_ne hA_conv hA_comp
    (fun y hy => (hL_cont_x y hy).lowerSemicontinuousOn)
    (fun y hy => (hL_conv y hy).quasiconvexOn)
    hB_conv hB_ne hB_comp
    (fun x hx => (hL_cont_y x hx).upperSemicontinuousOn)
    (fun x hx => (hL_conc x hx).quasiconcaveOn)

/-- **Sion's Minimax Theorem** (`Sion-Minimax`, Sion 1958; Ekeland and Témam 1999, Chapter VI,
Orientation, p. 165, and Section 2.2, Proposition 2.3, p. 175): if `A` is a nonempty compact
convex subset of a real topological vector space `E`, `B` is a convex subset of a real topological
vector space `F`, and `L : E → F → ℝ` is lower semicontinuous and quasiconvex on `A` in the first
variable and upper semicontinuous and quasiconcave on `B` in the second variable, then
`(⨅ x ∈ A, ⨆ y ∈ B, (L x y : EReal)) = ⨆ y ∈ B, ⨅ x ∈ A, (L x y : EReal)`. -/
theorem sion_minimax {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {A : Set E} {B : Set F} (L : E → F → ℝ)
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A) (hA_comp : IsCompact A)
    (hB_conv : Convex ℝ B)
    (hL_lsc : ∀ y ∈ B, LowerSemicontinuousOn (fun x => L x y) A)
    (hL_qconv : ∀ y ∈ B, QuasiconvexOn ℝ A (fun x => L x y))
    (hL_usc : ∀ x ∈ A, UpperSemicontinuousOn (fun y => L x y) B)
    (hL_qconc : ∀ x ∈ A, QuasiconcaveOn ℝ B (fun y => L x y)) :
    (⨅ x ∈ A, ⨆ y ∈ B, (L x y : EReal)) = ⨆ y ∈ B, ⨅ x ∈ A, (L x y : EReal) := by
  let ι : ℝ ↪o EReal := EReal.orderEmbedding
  have hφ_lsc (y : F) (hy : y ∈ B) : LowerSemicontinuousOn (fun x => (L x y : EReal)) A := by
    convert! Continuous.comp_lowerSemicontinuousOn continuous_coe_real_ereal (hL_lsc y hy)
      ι.monotone
  have hφ_qconv (y : F) (hy : y ∈ B) : QuasiconvexOn ℝ A (fun x => (L x y : EReal)) := by
    convert! (hL_qconv y hy).monotone_comp ι.monotone
  have hφ_usc (x : E) (hx : x ∈ A) : UpperSemicontinuousOn (fun y => (L x y : EReal)) B := by
    convert! Continuous.comp_upperSemicontinuousOn continuous_coe_real_ereal (hL_usc x hx)
      ι.monotone
  have hφ_qconc (x : E) (hx : x ∈ A) : QuasiconcaveOn ℝ B (fun y => (L x y : EReal)) := by
    convert! (hL_qconc x hx).monotone_comp ι.monotone
  exact Sion.minimax' hA_ne hA_conv hA_comp hφ_lsc hφ_qconv hB_conv hφ_usc hφ_qconc

end AnalysisBase.Convex
