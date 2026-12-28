/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate
import AnalysisBase.Convex.Duality

/-!
# Biconjugation and the Fenchel–Moreau Theorem

This module proves the affine minorant existence and representation theorems, properness of the
Fenchel conjugate, the Fenchel–Moreau biconjugation theorem on general real normed spaces (without
completeness or reflexivity), the characterization of the restricted biconjugate as the greatest
proper convex lower semicontinuous minorant, and the inverse subgradient relation.

## Main results

* `AnalysisBase.Convex.exists_affine_minorant`: every proper convex lower semicontinuous function
  admits a continuous affine minorant.
* `AnalysisBase.Convex.affine_minorant_representation`: every proper convex lower semicontinuous
  function is the pointwise supremum of its continuous affine minorants.
* `AnalysisBase.Convex.conjugate_proper`: the Fenchel conjugate of a proper convex lower
  semicontinuous function is proper.
* `AnalysisBase.Convex.fenchel_moreau`: for proper convex lower semicontinuous `f`,
  `conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x) = f x`.
* `AnalysisBase.Convex.biconjugate_greatest_minorant`: the restricted biconjugate of a proper
  function with a continuous affine minorant is its greatest proper convex lower semicontinuous
  minorant.
* `AnalysisBase.Convex.inverse_subgradient`: for proper convex lower semicontinuous `f`,
  `p ∈ subdifferential f x` holds if and only if
  `NormedSpace.inclusionInDoubleDual ℝ E x ∈ subdifferential (conjugate f) p`.
-/

open Set Filter Topology
open scoped NNReal

namespace AnalysisBase.Convex

/-! ### Private epigraph and conjugate helpers -/

/-- If `f` never takes `⊥` and has convex real epigraph, then `f` is `ConvexOn` its effective
domain `{x | f x < ⊤}`. -/
private theorem convexOn_of_convex_epigraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hepi : Convex ℝ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)}) :
    ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hx_mem : (x, (f x).toReal) ∈ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hx.ne (hbot x)]
    have hy_mem : (y, (f y).toReal) ∈ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hy.ne (hbot y)]
    have h_comb := hepi hx_mem hy_mem ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h_comb
    exact lt_of_le_of_lt h_comb (EReal.coe_lt_top _)
  · intro x hx y hy a b ha hb hab
    have hx_mem : (x, (f x).toReal) ∈ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hx.ne (hbot x)]
    have hy_mem : (y, (f y).toReal) ∈ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hy.ne (hbot y)]
    have h_comb := hepi hx_mem hy_mem ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h_comb
    have h_top : f (a • x + b • y) < ⊤ := lt_of_le_of_lt h_comb (EReal.coe_lt_top _)
    rw [← EReal.coe_toReal h_top.ne (hbot _), EReal.coe_le_coe_iff] at h_comb
    simpa [smul_eq_mul] using h_comb

/-- If `f` never takes `⊥` and is `ConvexOn` its effective domain `{x | f x < ⊤}`, then its real
epigraph `{q : E × ℝ | f q.1 ≤ (q.2 : EReal)}` is convex. -/
private theorem convex_epigraph_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal)) :
    Convex ℝ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  have hx_top : f x < ⊤ := lt_of_le_of_lt hx (EReal.coe_lt_top s)
  have hy_top : f y < ⊤ := lt_of_le_of_lt hy (EReal.coe_lt_top t)
  have hx_dom : x ∈ {z | f z < ⊤} := hx_top
  have hy_dom : y ∈ {z | f z < ⊤} := hy_top
  have hxy_dom : a • x + b • y ∈ {z | f z < ⊤} := hc.1 hx_dom hy_dom ha hb hab
  have h_ineq := hc.2 hx_dom hy_dom ha hb hab
  simp only [smul_eq_mul] at h_ineq
  have hxs : (f x).toReal ≤ s := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hx_top.ne (hbot x)]
    exact hx
  have hyt : (f y).toReal ≤ t := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hy_top.ne (hbot y)]
    exact hy
  have h_le : (f (a • x + b • y)).toReal ≤ a * s + b * t := by
    nlinarith
  rw [← EReal.coe_toReal hxy_dom.ne (hbot _), EReal.coe_le_coe_iff]
  exact h_le

/-- If `f : E → EReal` is lower semicontinuous, then its real epigraph
`{q : E × ℝ | f q.1 ≤ (q.2 : EReal)}` is closed. -/
private theorem isClosed_epigraph_of_lsc {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hl : LowerSemicontinuous f) :
    IsClosed {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ hxt
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hxt
  obtain ⟨s, hts, hsf⟩ : ∃ s : ℝ, t < s ∧ (s : EReal) < f x := by
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · exact ⟨t + 1, lt_add_one t, hfx ▸ EReal.coe_lt_top (t + 1)⟩
    · have hfx_bot : f x ≠ ⊥ := ne_bot_of_gt hxt
      lift f x to ℝ using ⟨hfx, hfx_bot⟩ with r hr
      rw [EReal.coe_lt_coe_iff] at hxt
      refine ⟨(t + r) / 2, by linarith, ?_⟩
      rw [EReal.coe_lt_coe_iff]
      linarith
  have hU : {y : E | (s : EReal) < f y} ∈ 𝓝 x :=
    (hl.isOpen_preimage (s : EReal)).mem_nhds hsf
  have hV : Iio s ∈ 𝓝 t := Iio_mem_nhds hts
  refine mem_of_superset (prod_mem_nhds hU hV) ?_
  rintro ⟨y, u⟩ ⟨hy, hu⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  exact (EReal.coe_lt_coe_iff.mpr hu).trans hy

/-- Pointwise affine minorant equivalence: `(∀ y, ((p y - c : ℝ) : EReal) ≤ f y)` holds if and only
if `conjugate f p ≤ (c : EReal)`. -/
private theorem minorant_iff_conjugate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hbot : ∀ y, f y ≠ ⊥) (p : StrongDual ℝ E) (c : ℝ) :
    (∀ y, ((p y - c : ℝ) : EReal) ≤ f y) ↔ conjugate f p ≤ (c : EReal) := by
  rw [conjugate, iSup_le_iff]
  refine forall_congr' fun y => ?_
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · simp [hy_top]
  · lift f y to ℝ using ⟨hy_top, hbot y⟩ with r hr
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- Antitonicity of the Fenchel conjugate. -/
private theorem conjugate_antitone_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EReal} (h : ∀ x, f x ≤ g x) (p : StrongDual ℝ E) :
    conjugate g p ≤ conjugate f p :=
  iSup_mono fun x => EReal.sub_le_sub le_rfl (h x)

/-- Fenchel–Young inequality at a point. -/
private theorem sub_conjugate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hf : IsProper f) (x : E) (p : StrongDual ℝ E) :
    (p x : EReal) - conjugate f p ≤ f x := by
  have h_le : (p x : EReal) - f x ≤ conjugate f p :=
    le_iSup (fun y => (p y : EReal) - f y) x
  rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
  · rw [hfx_top]
    exact le_top
  rcases eq_or_ne (conjugate f p) ⊤ with hcp_top | hcp_top
  · rw [hcp_top, EReal.sub_top]
    exact bot_le
  lift f x to ℝ using ⟨hfx_top, hf.1 x⟩ with rx hrx
  lift conjugate f p to ℝ using ⟨hcp_top, conjugate_ne_bot _ hf p⟩ with rc hrc
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h_le ⊢
  linarith

/-- Subdifferential membership is equivalent to equality in the Fenchel–Young inequality. -/
private theorem mem_subdifferential_iff_fenchel_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} (hf : IsProper f)
    (x : E) (p : StrongDual ℝ E) :
    p ∈ subdifferential f x ↔ f x + conjugate f p = (p x : EReal) := by
  constructor
  · rintro ⟨hfx_bot, hfx_top, hsub⟩
    lift f x to ℝ using ⟨hfx_top, hfx_bot⟩ with rx hrx
    have h_conj : conjugate f p = ((p x - rx : ℝ) : EReal) := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun y => ?_
        rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
        · rw [hy_top, EReal.sub_top]
          exact bot_le
        have h_ineq := hsub y
        lift f y to ℝ using ⟨hy_top, hf.1 y⟩ with ry hry
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, map_sub] at h_ineq
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      · have h_le := le_iSup (fun y => (p y : EReal) - f y) x
        rwa [← hrx, ← EReal.coe_sub] at h_le
    rw [h_conj, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  · intro h_eq
    have hfx_bot : f x ≠ ⊥ := hf.1 x
    have hcp_bot : conjugate f p ≠ ⊥ := conjugate_ne_bot _ hf p
    have hfx_top : f x ≠ ⊤ := by
      intro h_top
      rw [h_top, EReal.top_add_of_ne_bot hcp_bot] at h_eq
      exact EReal.coe_ne_top _ h_eq.symm
    have hcp_top : conjugate f p ≠ ⊤ := by
      intro h_top
      rw [h_top, EReal.add_top_of_ne_bot hfx_bot] at h_eq
      exact EReal.coe_ne_top _ h_eq.symm
    refine ⟨hfx_bot, hfx_top, fun y => ?_⟩
    lift f x to ℝ using ⟨hfx_top, hfx_bot⟩ with rx hrx
    lift conjugate f p to ℝ using ⟨hcp_top, hcp_bot⟩ with rc hrc
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h_eq
    rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
    · rw [hy_top]
      exact le_top
    lift f y to ℝ using ⟨hy_top, hf.1 y⟩ with ry hry
    have h_le : ((p y - ry : ℝ) : EReal) ≤ (rc : EReal) := by
      rw [EReal.coe_sub, hry, hrc]
      exact le_iSup (fun z => (p z : EReal) - f z) y
    rw [EReal.coe_le_coe_iff] at h_le
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, map_sub]
    linarith

/-! ### Main results -/

/-- **Representation by affine minorants.** Every proper convex lower semicontinuous function is
the pointwise supremum of its continuous affine minorants. -/
theorem affine_minorant_representation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) :
    f x = ⨆ (p : StrongDual ℝ E) (c : ℝ)
      (_ : ∀ y, ((p y - c : ℝ) : EReal) ≤ f y), ((p x - c : ℝ) : EReal) := by
  have hconv := convex_epigraph_of_convexOn hf.1 hc
  have hclosed := isClosed_epigraph_of_lsc hl
  rw [eq_iSup_affine_minorants hconv hclosed hf.1 x]
  congr 1 with p
  exact ((Equiv.neg ℝ).iSup_comp (g := fun c : ℝ =>
    ⨆ (_ : ∀ y, ((p y + c : ℝ) : EReal) ≤ f y), ((p x + c : ℝ) : EReal))).symm

/-- **Existence of an affine minorant.** Every proper convex lower semicontinuous function admits a
continuous affine minorant. -/
theorem exists_affine_minorant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) :
    ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x := by
  obtain ⟨x₀, hx₀_top⟩ := hf.2
  have hx₀_bot : f x₀ ≠ ⊥ := hf.1 x₀
  lift f x₀ to ℝ using ⟨hx₀_top, hx₀_bot⟩ with r₀ hr₀
  have h_rep := affine_minorant_representation f hf hc hl x₀
  rw [← hr₀] at h_rep
  have h_lt : ((r₀ - 1 : ℝ) : EReal) < (r₀ : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [h_rep, lt_iSup_iff] at h_lt
  obtain ⟨p, hp⟩ := h_lt
  rw [lt_iSup_iff] at hp
  obtain ⟨c, hc_lt⟩ := hp
  rw [lt_iSup_iff] at hc_lt
  obtain ⟨hmin, _⟩ := hc_lt
  exact ⟨p, c, hmin⟩

/-- **The conjugate is proper.** For any proper convex lower semicontinuous function `f`, its
Fenchel conjugate `conjugate f` is proper. -/
theorem conjugate_proper {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) : IsProper (conjugate f) := by
  refine ⟨conjugate_ne_bot _ hf, ?_⟩
  obtain ⟨p, c, hmin⟩ := exists_affine_minorant f hf hc hl
  refine ⟨p, ?_⟩
  have h_le : conjugate f p ≤ (c : EReal) := (minorant_iff_conjugate_le hf.1 p c).mp hmin
  exact ne_top_of_le_ne_top (EReal.coe_ne_top c) h_le

/-- **Fenchel–Moreau biconjugation.** Every proper convex lower semicontinuous function on a real
normed space coincides with its biconjugate along the canonical inclusion into the bidual. -/
theorem fenchel_moreau {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) :
    conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x) = f x := by
  rw [affine_minorant_representation f hf hc hl x, conjugate]
  congr 1 with p
  have h_eval : NormedSpace.inclusionInDoubleDual ℝ E x p = p x := rfl
  rw [h_eval]
  have hcp_bot : conjugate f p ≠ ⊥ := conjugate_ne_bot _ hf p
  rcases eq_or_ne (conjugate f p) ⊤ with hcp_top | hcp_top
  · rw [hcp_top, EReal.sub_top]
    symm
    rw [iSup_eq_bot]
    intro c
    rw [iSup_eq_bot]
    intro hmin
    have h_le : conjugate f p ≤ (c : EReal) := (minorant_iff_conjugate_le hf.1 p c).mp hmin
    rw [hcp_top] at h_le
    exact (not_le_of_gt (EReal.coe_lt_top c) h_le).elim
  · lift conjugate f p to ℝ using ⟨hcp_top, hcp_bot⟩ with r hr
    rw [← EReal.coe_sub]
    refine le_antisymm ?_ ?_
    · have hmin_r : ∀ y, ((p y - r : ℝ) : EReal) ≤ f y :=
        (minorant_iff_conjugate_le hf.1 p r).mpr (by rw [← hr])
      exact le_iSup_of_le r (le_iSup_of_le hmin_r le_rfl)
    · refine iSup_le fun c => iSup_le fun hmin => ?_
      have h_le : (r : EReal) ≤ (c : EReal) := by
        rw [hr]
        exact (minorant_iff_conjugate_le hf.1 p c).mp hmin
      rw [EReal.coe_le_coe_iff] at h_le
      rw [EReal.coe_le_coe_iff]
      linarith

/-- **The biconjugate as the greatest minorant.** If a proper function `f` has a continuous affine
minorant, then its restricted biconjugate is proper, convex, and lower semicontinuous, lies below
`f`, and dominates every proper convex lower semicontinuous minorant of `f`. -/
theorem biconjugate_greatest_minorant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (ha : ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x) :
    let b := fun x => conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x)
    IsProper b ∧ ConvexOn ℝ {x | b x < ⊤} (fun x => (b x).toReal) ∧
      LowerSemicontinuous b ∧ (∀ x, b x ≤ f x) ∧
      ∀ k : E → EReal, IsProper k →
        ConvexOn ℝ {x | k x < ⊤} (fun x => (k x).toReal) → LowerSemicontinuous k →
        (∀ x, k x ≤ f x) → ∀ x, k x ≤ b x := by
  intro b
  have hb_eq : ∀ x, b x = ⨆ p : StrongDual ℝ E, ((p x : EReal) - conjugate f p) := fun x => rfl
  have hb_le_f : ∀ x, b x ≤ f x := fun x => iSup_le fun p => sub_conjugate_le hf x p
  obtain ⟨p₀, c₀, hmin₀⟩ := ha
  have hcp₀_le : conjugate f p₀ ≤ (c₀ : EReal) := (minorant_iff_conjugate_le hf.1 p₀ c₀).mp hmin₀
  have hcp₀_top : conjugate f p₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top c₀) hcp₀_le
  have hcp₀_bot : conjugate f p₀ ≠ ⊥ := conjugate_ne_bot _ hf p₀
  lift conjugate f p₀ to ℝ using ⟨hcp₀_top, hcp₀_bot⟩ with r₀ hr₀
  have hb_ne_bot : ∀ x, b x ≠ ⊥ := by
    intro x
    have h_le : ((p₀ x - r₀ : ℝ) : EReal) ≤ b x := by
      rw [EReal.coe_sub, hr₀]
      exact le_iSup (fun p : StrongDual ℝ E => (p x : EReal) - conjugate f p) p₀
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h_le
  have hb_proper : IsProper b := by
    refine ⟨hb_ne_bot, ?_⟩
    obtain ⟨x₀, hx₀_top⟩ := hf.2
    exact ⟨x₀, ne_top_of_le_ne_top hx₀_top (hb_le_f x₀)⟩
  have hb_lsc : LowerSemicontinuous b := by
    have h_fun : b = fun x => ⨆ p : StrongDual ℝ E, ((p x : EReal) - conjugate f p) := rfl
    rw [h_fun]
    refine lowerSemicontinuous_iSup fun p => ?_
    rcases eq_or_ne (conjugate f p) ⊤ with hcp_top | hcp_top
    · have : (fun x : E => (p x : EReal) - conjugate f p) = fun _ => ⊥ := by
        ext x
        rw [hcp_top, EReal.sub_top]
      rw [this]
      exact continuous_const.lowerSemicontinuous
    · lift conjugate f p to ℝ using ⟨hcp_top, conjugate_ne_bot _ hf p⟩ with r hr
      have : (fun x : E => (p x : EReal) - (r : EReal)) = fun x => ((p x - r : ℝ) : EReal) := by
        ext x
        rw [EReal.coe_sub]
      rw [this]
      exact (EReal.continuous_coe_iff.mpr (p.continuous.sub continuous_const)).lowerSemicontinuous
  have hb_epi_conv : Convex ℝ {q : E × ℝ | b q.1 ≤ (q.2 : EReal)} := by
    have h_inter :
        {q : E × ℝ | b q.1 ≤ (q.2 : EReal)} =
          ⋂ p : StrongDual ℝ E, {q : E × ℝ | (p q.1 : EReal) - conjugate f p ≤ (q.2 : EReal)} := by
      ext ⟨x, t⟩
      simp [hb_eq x, iSup_le_iff]
    rw [h_inter]
    refine convex_iInter fun p => ?_
    rcases eq_or_ne (conjugate f p) ⊤ with hcp_top | hcp_top
    · have : {q : E × ℝ | (p q.1 : EReal) - conjugate f p ≤ (q.2 : EReal)} = univ := by
        ext ⟨x, t⟩
        simp [hcp_top]
      rw [this]
      exact convex_univ
    · lift conjugate f p to ℝ using ⟨hcp_top, conjugate_ne_bot _ hf p⟩ with r hr
      rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ u v hu hv huv
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, map_add, map_smul] at h₁ h₂ ⊢
      have : u * (p x₁ - r) + v * (p x₂ - r) = u * p x₁ + v * p x₂ - (u + v) * r := by ring
      rw [huv, one_mul] at this
      nlinarith
  have hb_conv : ConvexOn ℝ {x | b x < ⊤} (fun x => (b x).toReal) :=
    convexOn_of_convex_epigraph hb_ne_bot hb_epi_conv
  refine ⟨hb_proper, hb_conv, hb_lsc, hb_le_f, ?_⟩
  intro k hk hkc hkl hk_le_f x
  rw [← fenchel_moreau k hk hkc hkl x]
  exact conjugate_antitone_of_le (conjugate_antitone_of_le hk_le_f)
    (NormedSpace.inclusionInDoubleDual ℝ E x)

/-- **Inverse subgradient relation.** For a proper convex lower semicontinuous function `f`,
`p ∈ subdifferential f x` if and only if the canonical evaluation functional at `x` belongs to
`subdifferential (conjugate f) p`. -/
theorem inverse_subgradient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (p : StrongDual ℝ E) :
    p ∈ subdifferential f x ↔
      NormedSpace.inclusionInDoubleDual ℝ E x ∈ subdifferential (conjugate f) p := by
  have hcf_prop : IsProper (conjugate f) := conjugate_proper f hf hc hl
  rw [mem_subdifferential_iff_fenchel_eq hf x p,
    mem_subdifferential_iff_fenchel_eq hcf_prop p (NormedSpace.inclusionInDoubleDual ℝ E x),
    fenchel_moreau f hf hc hl x, add_comm]
  rfl

end AnalysisBase.Convex
