/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials
import AnalysisBase.Convex.SemiconcaveSupergradients

/-!
# Fréchet Subdifferentials and Superdifferentials

This file formalizes the Fréchet subdifferential `D⁻u(x)` and superdifferential `D⁺u(x)` and their
basic properties, following Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter1-HJ.tex`, Definition 1.7 at lines 392–399, and Proposition 1.10(a)–(c) at lines 491–507
with proof at lines 511–538).

## Representation notes

* `AnalysisBase.Convex.IsSupergradient` (in `Spec/Convex/FrechetDifferentials.lean`) is already
  the membership predicate for `D⁺u(x)` on a real inner product space `E`, written with an explicit
  `ε > 0` instead of a real `limsup` (which produces junk values for unbounded quotients). Here we
  add the mirror predicate `IsSubgradient` for `D⁻u(x)`, the sets `frechetSuperdiff` and
  `frechetSubdiff`, and prove equivalence with the book's `Filter.limsup` / `Filter.liminf`
  formulation in `EReal`.
* `frechetSubdiff` is the local Fréchet subdifferential of viscosity solution theory, distinct from
  `AnalysisBase.Convex.subdifferential` (`Spec/Convex/Basic.lean`, line 30), which is the global
  subdifferential of convex analysis.
* Proposition 1.10(d) (density of the points where `D⁺f` and `D⁻f` are nonempty for continuous `f`)
  is left to another packet.

## Main definitions and results

* `AnalysisBase.Convex.IsSubgradient`: Fréchet subgradient predicate (Definition 1.7).
* `AnalysisBase.Convex.frechetSuperdiff`, `AnalysisBase.Convex.frechetSubdiff`: `D⁺u(x)` and
  `D⁻u(x)` (Definition 1.7, `chapter1-HJ.tex` lines 392–399).
* `AnalysisBase.Convex.frechetSuperdiff_eq_neg_frechetSubdiff_neg`: Proposition 1.10(a).
* `AnalysisBase.Convex.convex_frechetSuperdiff`, `AnalysisBase.Convex.convex_frechetSubdiff`:
  Proposition 1.10(b).
* `AnalysisBase.Convex.frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt`,
  `AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient`:
  Proposition 1.10(c).
* `AnalysisBase.Convex.isSupergradient_iff_limsup_ereal_le_zero`,
  `AnalysisBase.Convex.isSubgradient_iff_zero_le_liminf_ereal`: equivalence with the book's
  `EReal` `limsup`/`liminf` definition.
-/

set_option autoImplicit false

open Filter Topology Set

namespace AnalysisBase.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
lemma mem_frechetSuperdiff {u : E → ℝ} {x p : E} :
    p ∈ frechetSuperdiff u x ↔ IsSupergradient u x p := Iff.rfl

@[simp]
lemma mem_frechetSubdiff {u : E → ℝ} {x p : E} :
    p ∈ frechetSubdiff u x ↔ IsSubgradient u x p := Iff.rfl

/-- Sign rule at the predicate level: `p` is a Fréchet supergradient of `u` at `x` iff `-p` is a
Fréchet subgradient of `-u` at `x`.

Tran, Proposition 1.10(a) (`chapter1-HJ.tex`, lines 491–495). -/
theorem isSupergradient_iff_neg_isSubgradient_neg (u : E → ℝ) (x p : E) :
    IsSupergradient u x p ↔ IsSubgradient (fun y => -u y) x (-p) := by
  constructor <;> intro hp ε hε
  · filter_upwards [hp ε hε] with h hh
    rw [inner_neg_left]
    linarith
  · filter_upwards [hp ε hε] with h hh
    rw [inner_neg_left] at hh
    linarith

/-- **Proposition 1.10(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 491–495, proof line 511):
`D⁺u(x) = -D⁻(-u)(x)`. -/
theorem frechetSuperdiff_eq_neg_frechetSubdiff_neg (u : E → ℝ) (x : E) :
    frechetSuperdiff u x = -frechetSubdiff (fun y => -u y) x := by
  ext p
  simp only [mem_frechetSuperdiff, Set.mem_neg, mem_frechetSubdiff]
  exact isSupergradient_iff_neg_isSubgradient_neg u x p

/-- **Proposition 1.10(b), superdifferential** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 491–496, proof line 511):
`D⁺u(x)` is a convex subset of `E` (possibly empty). -/
theorem convex_frechetSuperdiff (u : E → ℝ) (x : E) :
    Convex ℝ (frechetSuperdiff u x) := by
  intro p hp q hq a b ha hb hab ε hε
  filter_upwards [hp ε hε, hq ε hε] with h hph hqh
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 := mul_le_mul_of_nonneg_left hph ha
  have h2 := mul_le_mul_of_nonneg_left hqh hb
  have hsum : a * u (x + h) + b * u (x + h) = u (x + h) := by
    rw [← add_mul, hab, one_mul]
  have hsum2 : a * u x + b * u x = u x := by
    rw [← add_mul, hab, one_mul]
  have hsum3 : a * (ε * ‖h‖) + b * (ε * ‖h‖) = ε * ‖h‖ := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Proposition 1.10(b), subdifferential** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 491–496, proof line 511):
`D⁻u(x)` is a convex subset of `E` (possibly empty). -/
theorem convex_frechetSubdiff (u : E → ℝ) (x : E) :
    Convex ℝ (frechetSubdiff u x) := by
  intro p hp q hq a b ha hb hab ε hε
  filter_upwards [hp ε hε, hq ε hε] with h hph hqh
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 := mul_le_mul_of_nonneg_left hph ha
  have h2 := mul_le_mul_of_nonneg_left hqh hb
  have hsum : a * u (x + h) + b * u (x + h) = u (x + h) := by
    rw [← add_mul, hab, one_mul]
  have hsum2 : a * u x + b * u x = u x := by
    rw [← add_mul, hab, one_mul]
  have hsum3 : a * (ε * ‖h‖) + b * (ε * ‖h‖) = ε * ‖h‖ := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma eq_zero_of_forall_eventually_inner_le' {a : E}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0 : E), inner ℝ a z ≤ ε * ‖z‖) : a = 0 := by
  by_contra ha
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hT : Tendsto (fun t : ℝ => t • a) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 ((0 : ℝ) • a)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hT.eventually (h (‖a‖ / 2) (by positivity))).and
    self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht0'] at ht
  nlinarith [mul_pos ht0' (mul_pos hpos hpos)]

section Gradient

variable [CompleteSpace E]

/-- If `u` has gradient `d` at `x`, then `D⁺u(x) = {d}`.

Half of Tran, Proposition 1.10(c) (`chapter1-HJ.tex`, lines 497–498). -/
theorem frechetSuperdiff_eq_singleton_of_hasGradientAt {u : E → ℝ} {x d : E}
    (hd : HasGradientAt u d x) : frechetSuperdiff u x = {d} := by
  ext p
  simp only [mem_frechetSuperdiff, mem_singleton_iff]
  constructor
  · exact eq_of_isSupergradient_of_hasGradientAt hd
  · rintro rfl ε hε
    have hlo := (hasGradientAt_iff_isLittleO_nhds_zero.1 hd).def hε
    filter_upwards [hlo] with h hh
    rw [Real.norm_eq_abs, abs_le] at hh
    linarith [hh.2]

/-- If `u` has gradient `d` at `x`, then `D⁻u(x) = {d}`.

Half of Tran, Proposition 1.10(c) (`chapter1-HJ.tex`, lines 497–498). -/
theorem frechetSubdiff_eq_singleton_of_hasGradientAt {u : E → ℝ} {x d : E}
    (hd : HasGradientAt u d x) : frechetSubdiff u x = {d} := by
  have hd_neg : HasGradientAt (fun y => -u y) (-d) x := by
    rw [HasGradientAt, HasGradientAtFilter, map_neg]
    exact HasFDerivAt.neg hd
  ext p
  simp only [mem_frechetSubdiff, mem_singleton_iff]
  constructor
  · intro hp
    have hsup : IsSupergradient (fun y => -u y) x (-p) := by
      rw [isSupergradient_iff_neg_isSubgradient_neg]
      simpa using hp
    have heq := eq_of_isSupergradient_of_hasGradientAt hd_neg hsup
    exact neg_inj.mp heq
  · rintro rfl ε hε
    have hlo := (hasGradientAt_iff_isLittleO_nhds_zero.1 hd).def hε
    filter_upwards [hlo] with h hh
    rw [Real.norm_eq_abs, abs_le] at hh
    linarith [hh.1]

/-- **Proposition 1.10(c), equivalence** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 497–498, proof lines 514–537):
`D⁺u(x)` and `D⁻u(x)` are both nonempty if and only if `u` is differentiable at `x`.

Note: the book's proof invokes Theorem 1.8 (touching `C¹` test functions, which requires continuity
of `u`); here we prove the equivalence directly from the `ε`-definitions of `IsSupergradient` and
`IsSubgradient`, so no extra continuity hypothesis is needed. -/
theorem frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt
    (u : E → ℝ) (x : E) :
    ((frechetSuperdiff u x).Nonempty ∧ (frechetSubdiff u x).Nonempty) ↔
      DifferentiableAt ℝ u x := by
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    have hpq : q = p := by
      have hzero : q - p = 0 := by
        refine eq_zero_of_forall_eventually_inner_le' fun ε hε => ?_
        filter_upwards [hp (ε / 2) (half_pos hε), hq (ε / 2) (half_pos hε)] with h h1 h2
        rw [inner_sub_left]
        linarith
      exact sub_eq_zero.mp hzero
    subst hpq
    have hgrad : HasGradientAt u q x := by
      rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [hp ε hε, hq ε hε] with h h1 h2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    exact hgrad.differentiableAt
  · intro hd
    have hgrad : HasGradientAt u (gradient u x) x := hd.hasGradientAt
    refine ⟨⟨gradient u x, ?_⟩, ⟨gradient u x, ?_⟩⟩
    · rw [frechetSuperdiff_eq_singleton_of_hasGradientAt hgrad]
      exact mem_singleton _
    · rw [frechetSubdiff_eq_singleton_of_hasGradientAt hgrad]
      exact mem_singleton _

/-- **Proposition 1.10(c), singleton formula** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 497–498):
if `u` is differentiable at `x`, then `D⁺u(x) = D⁻u(x) = {Du(x)}`. -/
theorem frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient
    {u : E → ℝ} {x : E} (hd : DifferentiableAt ℝ u x) :
    frechetSuperdiff u x = {gradient u x} ∧ frechetSubdiff u x = {gradient u x} :=
  ⟨frechetSuperdiff_eq_singleton_of_hasGradientAt hd.hasGradientAt,
    frechetSubdiff_eq_singleton_of_hasGradientAt hd.hasGradientAt⟩

end Gradient

section ERealEquivalence

/-- Equivalence between `IsSupergradient u x p` and Tran's Definition 1.7 (`chapter1-HJ.tex`,
line 396) written with `Filter.limsup` in `EReal`:
`limsup_{y → x, y ≠ x} (u(y) - u(x) - ⟪p, y - x⟫) / ‖y - x‖ ≤ 0`. -/
theorem isSupergradient_iff_limsup_ereal_le_zero (u : E → ℝ) (x p : E) :
    IsSupergradient u x p ↔
      Filter.limsup
        (fun y : E => (((u y - u x - inner ℝ p (y - x)) / ‖y - x‖ : ℝ) : EReal))
        (𝓝[≠] x) ≤ 0 := by
  let q : E → ℝ := fun y => (u y - u x - inner ℝ p (y - x)) / ‖y - x‖
  constructor
  · intro hp
    have hbound : ∀ ε : ℝ, 0 < ε →
        Filter.limsup (fun y : E => (q y : EReal)) (𝓝[≠] x) ≤ (ε : EReal) := fun ε hε => by
      have hT : Tendsto (fun y : E => y - x) (𝓝[≠] x) (𝓝 0) := by
        have h1 : Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 (x - x)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ y in 𝓝[≠] x, (q y : EReal) ≤ (ε : EReal) := by
        filter_upwards [hT.eventually (hp ε hε), self_mem_nhdsWithin] with y hy hne
        have hne' : y - x ≠ 0 := sub_ne_zero.mpr hne
        have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr hne'
        have hadd : x + (y - x) = y := add_sub_cancel x y
        rw [hadd] at hy
        exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hnorm_pos).mpr (by linarith))
      exact Filter.limsup_le_of_le (by isBoundedDefault) hev
    generalize hL : Filter.limsup (fun y : E => (q y : EReal)) (𝓝[≠] x) = L at hbound ⊢
    cases L with
    | bot => exact bot_le
    | top =>
      exact absurd (hbound 1 one_pos) (not_le_of_gt (EReal.coe_lt_top 1))
    | coe r =>
      exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε => by
        simpa using EReal.coe_le_coe_iff.mp (hbound ε hε))
  · intro hlim ε hε
    have hlt : Filter.limsup (fun y : E => (q y : EReal)) (𝓝[≠] x) < (ε : EReal) :=
      lt_of_le_of_lt hlim (EReal.coe_pos.mpr hε)
    have hev_ne : ∀ᶠ y in 𝓝[≠] x, (q y : EReal) < (ε : EReal) :=
      Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    have hev_y : ∀ᶠ y in 𝓝 x, u y ≤ u x + inner ℝ p (y - x) + ε * ‖y - x‖ := by
      rw [eventually_nhdsWithin_iff] at hev_ne
      filter_upwards [hev_ne] with y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · have hqy : q y < ε := EReal.coe_lt_coe_iff.mp (hy hyx)
        have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        have := (div_lt_iff₀ hnorm_pos).mp hqy
        linarith
    have hT : Tendsto (fun h : E => x + h) (𝓝 (0 : E)) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : E)))
    filter_upwards [hT.eventually hev_y] with h hh
    simpa [add_sub_cancel_left] using hh

/-- Equivalence between `IsSubgradient u x p` and Tran's Definition 1.7 (`chapter1-HJ.tex`,
line 395) written with `Filter.liminf` in `EReal`:
`0 ≤ liminf_{y → x, y ≠ x} (u(y) - u(x) - ⟪p, y - x⟫) / ‖y - x‖`. -/
theorem isSubgradient_iff_zero_le_liminf_ereal (u : E → ℝ) (x p : E) :
    IsSubgradient u x p ↔
      0 ≤ Filter.liminf
        (fun y : E => (((u y - u x - inner ℝ p (y - x)) / ‖y - x‖ : ℝ) : EReal))
        (𝓝[≠] x) := by
  let q : E → ℝ := fun y => (u y - u x - inner ℝ p (y - x)) / ‖y - x‖
  have hfun : (fun y : E =>
      ((((-u y - -u x - inner ℝ (-p) (y - x)) / ‖y - x‖ : ℝ) : EReal))) =
      -(fun y : E => (q y : EReal)) := by
    ext y
    simp only [Pi.neg_apply, ← EReal.coe_neg]
    congr 1
    dsimp only [q]
    rw [inner_neg_left]
    ring
  constructor
  · intro hp
    have hsup : IsSupergradient (fun y => -u y) x (-p) := by
      rw [isSupergradient_iff_neg_isSubgradient_neg]
      simpa using hp
    have hlim := (isSupergradient_iff_limsup_ereal_le_zero (fun y => -u y) x (-p)).mp hsup
    rw [hfun, EReal.limsup_neg] at hlim
    have h0 : -(0 : EReal) = 0 := by simp
    have := EReal.neg_le_neg_iff.mp (h0.symm ▸ hlim)
    exact this
  · intro hlim
    have hsup : IsSupergradient (fun y => -u y) x (-p) := by
      rw [isSupergradient_iff_limsup_ereal_le_zero, hfun, EReal.limsup_neg]
      have h0 : -(0 : EReal) = 0 := by simp
      have := EReal.neg_le_neg_iff.mpr hlim
      rwa [h0] at this
    rw [isSupergradient_iff_neg_isSubgradient_neg] at hsup
    simpa using hsup

end ERealEquivalence

end AnalysisBase.Convex
