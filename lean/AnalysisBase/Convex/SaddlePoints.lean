/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.EkelandTemamBasics

/-!
# Structure and Variational Characterizations of Saddle Points

This module formalizes Propositions VI.1.4–VI.1.7 of Ekeland and Témam,
*Convex Analysis and Variational Problems* (1999), Chapter VI, Section 1 (pp. 168–171), on the
product structure, convexity, uniqueness under strict convexity/concavity, and first-order
variational inequality characterizations of saddle points.

## Main results

* `AnalysisBase.Convex.saddlePointSet_eq_prod`: the set of saddle points of any `L` on `A × B`
  is the Cartesian product `A₀ ×ˢ B₀` of its projections `A₀ ⊆ A` and `B₀ ⊆ B`
  (Proposition VI.1.4, p. 168).
* `AnalysisBase.Convex.convex_saddlePointComponents`: for convex–concave `L` on convex sets
  `A` and `B`, `A₀`, `B₀`, and `A₀ ×ˢ B₀` are convex (Proposition VI.1.5, first part, p. 169).
* `AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn`,
  `AnalysisBase.Convex.subsingleton_saddlePointSnd_of_strictConcaveOn`: strict convexity in the
  first variable (respectively strict concavity in the second variable) implies `A₀` (respectively
  `B₀`) contains at most one point (Proposition VI.1.5, second part, p. 169).
* `AnalysisBase.Convex.isSaddlePointOn_iff_variational_inequalities`: first-order variational
  inequality characterization of saddle points for Gâteaux-differentiable convex–concave `L`
  (Proposition VI.1.6, pp. 169–170).
* `AnalysisBase.Convex.isSaddlePointOn_add_iff_mixed_variational_inequalities`: mixed variational
  inequality characterization of saddle points for `L = M + N` with `M` convex–concave and
  Gâteaux-differentiable and `N` convex–concave (Proposition VI.1.7, pp. 170–171).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnalysisBase.Convex

private theorem isSaddlePointOn_iff_min_max {E F β : Type*} [Preorder β]
    {A : Set E} {B : Set F} {L : E → F → β} {ubar : E} (hu : ubar ∈ A)
    {pbar : F} (hp : pbar ∈ B) :
    IsSaddlePointOn A B L ubar pbar ↔
      (∀ u ∈ A, L ubar pbar ≤ L u pbar) ∧ (∀ p ∈ B, L ubar p ≤ L ubar pbar) := by
  refine ⟨fun h => ⟨fun u hu' => h u hu' pbar hp, fun p hp' => h ubar hu p hp'⟩, ?_⟩
  rintro ⟨hmin, hmax⟩ u hu' p hp'
  exact (hmax p hp').trans (hmin u hu')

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
  refine ⟨fun _ h => h.1, fun _ h => h.1, ?_⟩
  ext ⟨u, p⟩
  constructor
  · rintro ⟨hu, hp, hsp⟩
    exact ⟨⟨hu, p, hp, hsp⟩, ⟨hp, u, hu, hsp⟩⟩
  · rintro ⟨⟨hu, p₁, hp₁, hsp₁⟩, ⟨hp, u₂, hu₂, hsp₂⟩⟩
    exact ⟨hu, hp, IsSaddlePointOn.swap_left hu₂ hp₁ hsp₁ hsp₂⟩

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
  dsimp only
  have hA₀ : Convex ℝ {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p} := by
    rintro u₁ ⟨hu₁, p₁, hp₁, hsp₁⟩ u₂ ⟨hu₂, p₂, hp₂, hsp₂⟩ a b ha hb hab
    have hsp₂₁ : IsSaddlePointOn A B L u₂ p₁ := IsSaddlePointOn.swap_left hu₁ hp₂ hsp₂ hsp₁
    refine ⟨hA hu₁ hu₂ ha hb hab, p₁, hp₁, fun x hx y hy => ?_⟩
    have hconv := (hL_conv y hy).2 hu₁ hu₂ ha hb hab
    simp only [smul_eq_mul] at hconv
    calc L (a • u₁ + b • u₂) y
        ≤ a * L u₁ y + b * L u₂ y := hconv
      _ ≤ a * L x p₁ + b * L x p₁ := add_le_add
          (mul_le_mul_of_nonneg_left (hsp₁ x hx y hy) ha)
          (mul_le_mul_of_nonneg_left (hsp₂₁ x hx y hy) hb)
      _ = (a + b) * L x p₁ := by ring
      _ = L x p₁ := by rw [hab, one_mul]
  have hB₀ : Convex ℝ {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p} := by
    rintro p₁ ⟨hp₁, u₁, hu₁, hsp₁⟩ p₂ ⟨hp₂, u₂, hu₂, hsp₂⟩ a b ha hb hab
    have hsp₁₂ : IsSaddlePointOn A B L u₁ p₂ := IsSaddlePointOn.swap_left hu₂ hp₁ hsp₁ hsp₂
    refine ⟨hB hp₁ hp₂ ha hb hab, u₁, hu₁, fun x hx y hy => ?_⟩
    have hconc := (hL_conc x hx).2 hp₁ hp₂ ha hb hab
    simp only [smul_eq_mul] at hconc
    calc L u₁ y
        = (a + b) * L u₁ y := by rw [hab, one_mul]
      _ = a * L u₁ y + b * L u₁ y := by ring
      _ ≤ a * L x p₁ + b * L x p₂ := add_le_add
          (mul_le_mul_of_nonneg_left (hsp₁ x hx y hy) ha)
          (mul_le_mul_of_nonneg_left (hsp₁₂ x hx y hy) hb)
      _ ≤ L x (a • p₁ + b • p₂) := hconc
  exact ⟨hA₀, hB₀, hA₀.prod hB₀⟩

/-- **Proposition VI.1.5, primal uniqueness** (Ekeland and Témam 1999, Chapter VI, Section 1,
p. 169): if `u ↦ L u p` is strictly convex on `A` for every `p ∈ B`, then the first saddle-point
component `A₀ = {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p}` contains at most one point
(correcting the misprint `𝒜` for `𝒜₀` in the printed statement on p. 169). -/
theorem subsingleton_saddlePointFst_of_strictConvexOn {V Z : Type*}
    [AddCommGroup V] [Module ℝ V] {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hstrict : ∀ p ∈ B, StrictConvexOn ℝ A (fun u => L u p)) :
    {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p}.Subsingleton := by
  rintro u₁ ⟨hu₁, p₁, hp₁, hsp₁⟩ u₂ ⟨hu₂, p₂, hp₂, hsp₂⟩
  by_contra hne
  have hsp₂₁ : IsSaddlePointOn A B L u₂ p₁ := IsSaddlePointOn.swap_left hu₁ hp₂ hsp₂ hsp₁
  have h₁₂ : L u₁ p₁ ≤ L u₂ p₁ := hsp₁ u₂ hu₂ p₁ hp₁
  have h₂₁ : L u₂ p₁ ≤ L u₁ p₁ := hsp₂₁ u₁ hu₁ p₁ hp₁
  have hm_mem : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ ∈ A :=
    (hstrict p₁ hp₁).1 hu₁ hu₂ (by positivity) (by positivity) (by norm_num)
  have hm_ge : L u₁ p₁ ≤ L ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) p₁ :=
    hsp₁ _ hm_mem p₁ hp₁
  have hsc := (hstrict p₁ hp₁).2
  have hm_lt := hsc hu₁ hu₂ hne (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  simp only [smul_eq_mul] at hm_lt
  linarith

/-- **Proposition VI.1.5, dual uniqueness** (Ekeland and Témam 1999, Chapter VI, Section 1,
p. 169): if `p ↦ L u p` is strictly concave on `B` for every `u ∈ A`, then the second saddle-point
component `B₀ = {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p}` contains at most one point. -/
theorem subsingleton_saddlePointSnd_of_strictConcaveOn {V Z : Type*}
    [AddCommGroup Z] [Module ℝ Z] {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hstrict : ∀ u ∈ A, StrictConcaveOn ℝ B (fun p => L u p)) :
    {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p}.Subsingleton := by
  rintro p₁ ⟨hp₁, u₁, hu₁, hsp₁⟩ p₂ ⟨hp₂, u₂, hu₂, hsp₂⟩
  by_contra hne
  have hsp₁₂ : IsSaddlePointOn A B L u₁ p₂ := IsSaddlePointOn.swap_left hu₂ hp₁ hsp₁ hsp₂
  have h₁₂ : L u₁ p₁ ≤ L u₁ p₂ := hsp₁₂ u₁ hu₁ p₁ hp₁
  have h₂₁ : L u₁ p₂ ≤ L u₁ p₁ := hsp₁ u₁ hu₁ p₂ hp₂
  have hm_mem : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ ∈ B :=
    (hstrict u₁ hu₁).1 hp₁ hp₂ (by positivity) (by positivity) (by norm_num)
  have hm_le : L u₁ ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ≤ L u₁ p₁ :=
    hsp₁ u₁ hu₁ _ hm_mem
  have hsc := (hstrict u₁ hu₁).2
  have hm_gt := hsc hp₁ hp₂ hne (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  simp only [smul_eq_mul] at hm_gt
  linarith

private theorem isMinOn_add_real_iff_mixed_variational_inequality {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
    {F₁ : E → ℝ} (hF₁ : ConvexOn ℝ C F₁) {F₁' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F₁ (x + t • v)) (F₁' x v) 0)
    {F₂ : E → ℝ} (hF₂ : ConvexOn ℝ C F₂) {u : E} (hu : u ∈ C) :
    (∀ v ∈ C, F₁ u + F₂ u ≤ F₁ v + F₂ v) ↔
      ∀ v ∈ C, 0 ≤ F₁' u (v - u) + F₂ v - F₂ u := by
  let G : E → EReal := fun x => (F₂ x : EReal)
  have hdom : {x | x ∈ C ∧ G x < ⊤} = C := by
    ext x
    simp [G, EReal.coe_lt_top]
  have hG_conv : ConvexOn ℝ {x | x ∈ C ∧ G x < ⊤} (fun x => (G x).toReal) := by
    rw [hdom]
    exact hF₂
  have hiff := isMinOn_add_iff_mixed_variational_inequality hC hF₁ hderiv
    (fun _ _ => EReal.coe_ne_bot _) hG_conv ⟨u, hu, EReal.coe_lt_top _⟩ hu
  constructor
  · intro hmin v hv
    have hereal : ∀ w ∈ C, (F₁ u : EReal) + G u ≤ (F₁ w : EReal) + G w := fun w hw => by
      dsimp only [G]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hmin w hw
    have hv' := (hiff.mp hereal).2 v hv
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hv'
    linarith
  · intro hvi v hv
    have hereal : G u < ⊤ ∧ ∀ w ∈ C, G u ≤ G w + ((F₁' u (w - u) : ℝ) : EReal) := by
      refine ⟨EReal.coe_lt_top _, fun w hw => ?_⟩
      dsimp only [G]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hvi w hw]
    have hv' := hiff.mpr hereal v hv
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hv'
    exact hv'

/-- **Proposition VI.1.6** (Ekeland and Témam 1999, Chapter VI, Section 1, pp. 169–170,
equations (1.19)–(1.20)): let `A ⊆ V` and `B ⊆ Z` be convex subsets of real normed spaces and let
`L : V → Z → ℝ` be convex and Gâteaux differentiable on `A` in its first variable (with partial
derivative `Lu' u p ∈ V*`) for each `p ∈ B`, and concave and Gâteaux differentiable on `B` in its
second variable (with partial derivative `Lp' u p ∈ Z*`) for each `u ∈ A`. Then `(ubar, pbar) ∈
A × B` is a saddle point of `L` on `A × B` if and only if
`0 ≤ ⟨Lu' ubar pbar, u - ubar⟩` for all `u ∈ A` and `⟨Lp' ubar pbar, p - pbar⟩ ≤ 0` for all
`p ∈ B` (correcting the misprint `∂L/∂v` for `∂L/∂p` in (1.20) on p. 170). -/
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
  rw [isSaddlePointOn_iff_min_max hu hp]
  have hprimal := isMinOn_iff_variational_inequality hA (hL_conv pbar hp) (hLu pbar hp) hu
  have hdual_min := isMinOn_iff_variational_inequality hB (hL_conc ubar hu).neg
    (F' := fun p => -Lp' ubar p) (fun p hp' q => (hLp ubar hu p hp' q).neg) hp
  have hdual :
      (∀ p ∈ B, L ubar p ≤ L ubar pbar) ↔ ∀ p ∈ B, Lp' ubar pbar (p - pbar) ≤ 0 := by
    refine ⟨fun h => ?_, fun h p hp' => ?_⟩
    · have h' := hdual_min.mp (fun p hp' => neg_le_neg (h p hp'))
      intro p hp'
      have hp'' := h' p hp'
      rw [neg_apply, neg_nonneg] at hp''
      exact hp''
    · have h' : ∀ p ∈ B, 0 ≤ (-Lp' ubar pbar) (p - pbar) := fun p hp' => by
        rw [neg_apply, neg_nonneg]
        exact h p hp'
      exact neg_le_neg_iff.mp (hdual_min.mpr h' p hp')
  exact and_congr hprimal hdual

/-- **Proposition VI.1.7** (Ekeland and Témam 1999, Chapter VI, Section 1, pp. 170–171,
equations (1.23)–(1.24)): let `A ⊆ V` and `B ⊆ Z` be convex subsets of real normed spaces, let
`M : V → Z → ℝ` (denoted `ℓ` in the book) be convex and Gâteaux differentiable on `A` in its first
variable for each `p ∈ B` and concave and Gâteaux differentiable on `B` in its second variable for
each `u ∈ A`, and let `N : V → Z → ℝ` (denoted `m` in the book) be convex on `A` in its first
variable for each `p ∈ B` and concave on `B` in its second variable for each `u ∈ A`. Then
`(ubar, pbar) ∈ A × B` is a saddle point of `L = M + N` on `A × B` if and only if
`0 ≤ ⟨Mu' ubar pbar, u - ubar⟩ + N u pbar - N ubar pbar` for all `u ∈ A` and
`⟨Mp' ubar pbar, p - pbar⟩ + N ubar p - N ubar pbar ≤ 0` for all `p ∈ B` (correcting the misprints
in equations (1.23)–(1.24) on p. 170). -/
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
  rw [isSaddlePointOn_iff_min_max hu hp]
  have hprimal := isMinOn_add_real_iff_mixed_variational_inequality hA (hM_conv pbar hp)
    (hMu pbar hp) (hN_conv pbar hp) hu
  have hdual_min := isMinOn_add_real_iff_mixed_variational_inequality hB (hM_conc ubar hu).neg
    (F₁' := fun p => -Mp' ubar p) (fun p hp' q => (hMp ubar hu p hp' q).neg)
    (hN_conc ubar hu).neg hp
  simp only [Pi.neg_apply, neg_apply] at hdual_min
  have hdual :
      (∀ p ∈ B, M ubar p + N ubar p ≤ M ubar pbar + N ubar pbar) ↔
        ∀ p ∈ B, Mp' ubar pbar (p - pbar) + N ubar p - N ubar pbar ≤ 0 := by
    refine ⟨fun h p hp' => ?_, fun h p hp' => ?_⟩
    · have hp'' := hdual_min.mp (fun q hq => by linarith [h q hq]) p hp'
      linarith
    · have hp'' := hdual_min.mpr (fun q hq => by linarith [h q hq]) p hp'
      linarith
  exact and_congr hprimal hdual

end AnalysisBase.Convex
