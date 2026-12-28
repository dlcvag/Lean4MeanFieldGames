/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Structure and Variational Characterizations of Saddle Points

Target statements for Propositions VI.1.4–VI.1.7 of Ekeland and Témam,
*Convex Analysis and Variational Problems* (1999), Chapter VI, Section 1 (pp. 168–171).
-/

namespace AnalysisBase.Convex

/-- **Proposition VI.1.4** (Ekeland and Témam 1999, Chapter VI, Section 1, p. 168):
for any function `L : E → F → β` into a preordered type `β` and any subsets `A ⊆ E` and `B ⊆ F`,
the set of saddle points of `L` on `A × B` equals the Cartesian product `A₀ ×ˢ B₀`, where
`A₀ = {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p} ⊆ A` and
`B₀ = {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p} ⊆ B`. -/
theorem saddlePointSet_eq_prod {E F β : Type*} [Preorder β]
    {A : Set E} {B : Set F} (L : E → F → β) :
    let A₀ : Set E := {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p}
    let B₀ : Set F := {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p}
    A₀ ⊆ A ∧ B₀ ⊆ B ∧
      {q : E × F | q.1 ∈ A ∧ q.2 ∈ B ∧ IsSaddlePointOn A B L q.1 q.2} = A₀ ×ˢ B₀ := by
  sorry

/-- **Proposition VI.1.5, convexity** (Ekeland and Témam 1999, Chapter VI, Section 1, p. 169):
if `A ⊆ V` and `B ⊆ Z` are convex subsets of real vector spaces and `L : V → Z → ℝ` is convex on
`A` in its first variable for each `p ∈ B` and concave on `B` in its second variable for each
`u ∈ A`, then the saddle-point component sets `A₀` and `B₀` and the saddle-point set `A₀ ×ˢ B₀`
are convex. -/
theorem convex_saddlePointComponents {V Z : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    {A : Set V} {B : Set Z} (hA : Convex ℝ A) (hB : Convex ℝ B) (L : V → Z → ℝ)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p)) :
    let A₀ : Set V := {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p}
    let B₀ : Set Z := {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p}
    Convex ℝ A₀ ∧ Convex ℝ B₀ ∧ Convex ℝ (A₀ ×ˢ B₀) := by
  sorry

/-- **Proposition VI.1.5, primal uniqueness** (Ekeland and Témam 1999, Chapter VI, Section 1,
p. 169): if `u ↦ L u p` is strictly convex on `A` for every `p ∈ B`, then the first saddle-point
component `A₀ = {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p}` contains at most one point. -/
theorem subsingleton_saddlePointFst_of_strictConvexOn {V Z : Type*}
    [AddCommGroup V] [Module ℝ V] {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hstrict : ∀ p ∈ B, StrictConvexOn ℝ A (fun u => L u p)) :
    {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p}.Subsingleton := by
  sorry

/-- **Proposition VI.1.5, dual uniqueness** (Ekeland and Témam 1999, Chapter VI, Section 1,
p. 169): if `p ↦ L u p` is strictly concave on `B` for every `u ∈ A`, then the second saddle-point
component `B₀ = {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p}` contains at most one point. -/
theorem subsingleton_saddlePointSnd_of_strictConcaveOn {V Z : Type*}
    [AddCommGroup Z] [Module ℝ Z] {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hstrict : ∀ u ∈ A, StrictConcaveOn ℝ B (fun p => L u p)) :
    {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p}.Subsingleton := by
  sorry

/-- **Proposition VI.1.6** (Ekeland and Témam 1999, Chapter VI, Section 1, pp. 169–170,
equations (1.19)–(1.20)): first-order variational inequality characterization of saddle points for
Gâteaux-differentiable convex–concave `L`. -/
theorem isSaddlePointOn_iff_variational_inequalities {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Set V} {B : Set Z} (hA : Convex ℝ A) (hB : Convex ℝ B) (L : V → Z → ℝ)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    {Lu' : V → Z → StrongDual ℝ V}
    (hLu : ∀ p ∈ B, ∀ u ∈ A, ∀ v : V,
      HasDerivAt (fun t : ℝ => L (u + t • v) p) (Lu' u p v) 0)
    {Lp' : V → Z → StrongDual ℝ Z}
    (hLp : ∀ u ∈ A, ∀ p ∈ B, ∀ q : Z,
      HasDerivAt (fun t : ℝ => L u (p + t • q)) (Lp' u p q) 0)
    {ubar : V} (hu : ubar ∈ A) {pbar : Z} (hp : pbar ∈ B) :
    IsSaddlePointOn A B L ubar pbar ↔
      (∀ u ∈ A, 0 ≤ Lu' ubar pbar (u - ubar)) ∧
        (∀ p ∈ B, Lp' ubar pbar (p - pbar) ≤ 0) := by
  sorry

/-- **Proposition VI.1.7** (Ekeland and Témam 1999, Chapter VI, Section 1, pp. 170–171,
equations (1.23)–(1.24)): mixed variational inequality characterization of saddle points for
`L = M + N` with `M` convex–concave and Gâteaux differentiable and `N` convex–concave. -/
theorem isSaddlePointOn_add_iff_mixed_variational_inequalities {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Set V} {B : Set Z} (hA : Convex ℝ A) (hB : Convex ℝ B) (M N : V → Z → ℝ)
    (hM_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => M u p))
    (hM_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => M u p))
    {Mu' : V → Z → StrongDual ℝ V}
    (hMu : ∀ p ∈ B, ∀ u ∈ A, ∀ v : V,
      HasDerivAt (fun t : ℝ => M (u + t • v) p) (Mu' u p v) 0)
    {Mp' : V → Z → StrongDual ℝ Z}
    (hMp : ∀ u ∈ A, ∀ p ∈ B, ∀ q : Z,
      HasDerivAt (fun t : ℝ => M u (p + t • q)) (Mp' u p q) 0)
    (hN_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => N u p))
    (hN_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => N u p))
    {ubar : V} (hu : ubar ∈ A) {pbar : Z} (hp : pbar ∈ B) :
    IsSaddlePointOn A B (fun u p => M u p + N u p) ubar pbar ↔
      (∀ u ∈ A, 0 ≤ Mu' ubar pbar (u - ubar) + N u pbar - N ubar pbar) ∧
        (∀ p ∈ B, Mp' ubar pbar (p - pbar) + N ubar p - N ubar pbar ≤ 0) := by
  sorry

end AnalysisBase.Convex
