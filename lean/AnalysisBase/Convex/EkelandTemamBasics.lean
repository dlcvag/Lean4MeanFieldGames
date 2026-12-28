/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.FunctionalAnalysis.WeakClosure
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Basic facts of convex analysis (Ekeland and Temam, Chapters I and II)

Results of Ekeland and Temam, *Convex Analysis and Variational Problems* (1999), on conjugates,
subdifferentials and improper convex functions, for functions `E → EReal` on a real normed space.

## Main results

* `AnalysisBase.Convex.conjugate_biconjugate_eq`: `F*** = F*` for every `F` (Corollary I.4.1).
* `AnalysisBase.Convex.convex_subdifferential`, `isClosed_weakDual_subdifferential`,
  `isClosed_subdifferential`: the subdifferential is convex and weak-star closed
  (Corollary I.5.1).
* `AnalysisBase.Convex.eq_bot_or_eq_top_of_lsc_convex`: a lower semicontinuous convex function
  that takes the value `-∞` takes no finite value (Proposition I.2.4).
-/

open Set Filter Topology

namespace AnalysisBase.Convex

/-! ### Corollary I.4.1: `F*** = F*` -/

private theorem sub_sub_self_le' (r : ℝ) (c : EReal) :
    (r : EReal) - ((r : EReal) - c) ≤ c := by
  induction c using EReal.rec with
  | bot => simp
  | top => simp
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- The restricted biconjugate lies below the function (`F** ≤ F`). -/
theorem biconjugate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → EReal) (x : E) :
    conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E x) ≤ F x := by
  rw [conjugate]
  refine iSup_le fun p => ?_
  have h_eval : NormedSpace.inclusionInDoubleDual ℝ E x p = p x := rfl
  rw [h_eval]
  have hle : (p x : EReal) - F x ≤ conjugate F p :=
    le_iSup (fun y => (p y : EReal) - F y) x
  induction hF : F x using EReal.rec with
  | top => exact le_top
  | bot =>
    rw [hF] at hle
    have hc : conjugate F p = ⊤ := by
      rw [EReal.sub_bot (EReal.coe_ne_bot _)] at hle
      exact top_le_iff.mp hle
    rw [hc, EReal.sub_top]
  | coe r =>
    rw [hF] at hle
    exact (EReal.sub_le_sub le_rfl hle).trans (sub_sub_self_le' _ _)

/-- **Corollary I.4.1** (Ekeland and Temam 1999, Chapter I, Section 4.2, p. 18): for every
`F : E → EReal`, `F*** = F*`, where `F**` is the biconjugate restricted to `E` and `F***` is its
conjugate on the dual. -/
theorem conjugate_biconjugate_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → EReal) (p : StrongDual ℝ E) :
    conjugate (fun x => conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E x)) p =
      conjugate F p := by
  refine le_antisymm ?_ ?_
  · rw [conjugate]
    refine iSup_le fun x => ?_
    have hB : (p x : EReal) - conjugate F p ≤
        conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E x) :=
      le_iSup (fun q : StrongDual ℝ E => (NormedSpace.inclusionInDoubleDual ℝ E x q : EReal) -
        conjugate F q) p
    exact (EReal.sub_le_sub le_rfl hB).trans (sub_sub_self_le' _ _)
  · exact iSup_mono fun x => EReal.sub_le_sub le_rfl (biconjugate_le F x)

/-! ### Corollary I.5.1: the subdifferential is convex and weak-star closed -/

/-- **Corollary I.5.1, convexity** (Ekeland and Temam 1999, Chapter I, Section 5.1, p. 21): for
every `F : E → EReal` and `u`, the subdifferential `∂F(u)` (possibly empty) is convex. -/
theorem convex_subdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → EReal) (u : E) : Convex ℝ (subdifferential F u) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hbot, htop, hp'⟩ := hp
  obtain ⟨-, -, hq'⟩ := hq
  refine ⟨hbot, htop, fun y => ?_⟩
  have hpy := hp' y
  have hqy := hq' y
  lift F u to ℝ using ⟨htop, hbot⟩ with c hc
  by_cases hy : F y = ⊤
  · rw [hy]
    exact le_top
  · have hybot : F y ≠ ⊥ := by
      intro h
      rw [h, ← EReal.coe_add] at hpy
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hpy)
    lift F y to ℝ using ⟨hy, hybot⟩ with d hd
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hpy hqy
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hpy ha
    have h2 := mul_le_mul_of_nonneg_left hqy hb
    have e1 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    have e2 : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
    rw [mul_add] at h1 h2
    linarith

private theorem isClosed_preimage_subdifferential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : Type*} [TopologicalSpace T] (F : E → EReal) (u : E)
    (toDual : T → StrongDual ℝ E) (hcont : ∀ y, Continuous fun t => toDual t y) :
    IsClosed {t | toDual t ∈ subdifferential F u} := by
  by_cases hu : F u ≠ ⊥ ∧ F u ≠ ⊤
  · lift F u to ℝ using ⟨hu.2, hu.1⟩ with c hc
    have hset : {t | toDual t ∈ subdifferential F u} =
        ⋂ y, {t | ((c + toDual t (y - u) : ℝ) : EReal) ≤ F y} := by
      ext t
      simp only [subdifferential, mem_ofPred_eq, mem_iInter]
      constructor
      · rintro ⟨-, -, h⟩ y
        have := h y
        rwa [← hc, ← EReal.coe_add] at this
      · intro h
        refine ⟨by rw [← hc]; exact EReal.coe_ne_bot c, by rw [← hc]; exact EReal.coe_ne_top c,
          fun y => ?_⟩
        rw [← hc, ← EReal.coe_add]
        exact h y
    rw [hset]
    refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
    exact continuous_coe_real_ereal.comp (continuous_const.add (hcont (y - u)))
  · have : {t | toDual t ∈ subdifferential F u} = ∅ := by
      ext t
      simp only [subdifferential, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      exact hu ⟨h1, h2⟩
    rw [this]
    exact isClosed_empty

/-- **Corollary I.5.1, weak-star closedness** (Ekeland and Temam 1999, Chapter I, Section 5.1,
p. 21): the subdifferential `∂F(u)` is closed for the weak-star topology `σ(E*, E)`. -/
theorem isClosed_weakDual_subdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → EReal) (u : E) :
    IsClosed {p : WeakDual ℝ E | p.toStrongDual ∈ subdifferential F u} :=
  isClosed_preimage_subdifferential F u WeakDual.toStrongDual fun y => by
    simpa only [WeakDual.toStrongDual_apply] using WeakDual.eval_continuous (𝕜 := ℝ) y

/-- The subdifferential `∂F(u)` is norm closed in the dual (a consequence of weak-star
closedness, Corollary I.5.1). -/
theorem isClosed_subdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → EReal) (u : E) : IsClosed (subdifferential F u) :=
  isClosed_preimage_subdifferential (T := StrongDual ℝ E) F u id fun y =>
    (ContinuousLinearMap.apply ℝ ℝ y).continuous

/-! ### Proposition I.2.4: improper lower semicontinuous convex functions -/

private theorem isClosed_epigraph_of_lsc' {E : Type*} [TopologicalSpace E] {f : E → EReal}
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

/-- **Proposition I.2.4** (Ekeland and Temam 1999, Chapter I, Section 2.2, p. 11): a lower
semicontinuous convex function `F : E → EReal` that takes the value `-∞` somewhere takes no finite
value. Convexity of `F` is convexity of its epigraph in `E × ℝ` (the book's definition), since
`ConvexOn` of the real values does not make sense where `F = ⊥`. -/
theorem eq_bot_or_eq_top_of_lsc_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → EReal) (hconv : Convex ℝ {q : E × ℝ | F q.1 ≤ (q.2 : EReal)})
    (hl : LowerSemicontinuous F) (hbot : ∃ x, F x = ⊥) (x : E) :
    F x = ⊥ ∨ F x = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hbot
  by_contra h
  rw [not_or] at h
  lift F x to ℝ using ⟨h.2, h.1⟩ with r hr
  have hnot : (x, r - 1) ∉ {q : E × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    simp only [mem_ofPred_eq, not_le]
    rw [← hr]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨f, c, hfx, hfb⟩ :=
    geometric_hahn_banach_point_closed hconv (isClosed_epigraph_of_lsc' hl) hnot
  have hdec : ∀ (y : E) (t : ℝ), f (y, t) = f (y, 0) + t * f (0, 1) := by
    intro y t
    have : (y, t) = (y, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have hxr : (x, r) ∈ {q : E × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    simp only [mem_ofPred_eq]
    rw [← hr]
  have h1 := hfb _ hxr
  rw [hdec] at hfx h1
  have hα : 0 < f (0, 1) := by nlinarith
  have hmem : (x₀, (c - f (x₀, 0)) / f (0, 1)) ∈ {q : E × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    simp only [mem_ofPred_eq]
    rw [hx₀]
    exact bot_le
  have h2 := hfb _ hmem
  rw [hdec, div_mul_cancel₀ _ hα.ne'] at h2
  linarith

/-! ### Propositions II.1.1 and II.1.2: minimizers of convex functions -/

private theorem convex_sublevel_ereal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → EReal} (hbot : ∀ x, F x ≠ ⊥)
    (hconv : ConvexOn ℝ {x | F x < ⊤} (fun x => (F x).toReal)) (t : EReal) :
    Convex ℝ {x | F x ≤ t} := by
  induction t using EReal.rec with
  | top =>
    have : {x | F x ≤ ⊤} = univ := by
      ext x
      simp
    rw [this]
    exact convex_univ
  | bot =>
    have : {x | F x ≤ ⊥} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, le_bot_iff, mem_empty_iff_false, iff_false]
      exact hbot x
    rw [this]
    exact convex_empty
  | coe c =>
    have hS : {x | F x ≤ (c : EReal)} = {x ∈ {y | F y < ⊤} | (F x).toReal ≤ c} := by
      ext v
      constructor
      · intro hv
        exact ⟨lt_of_le_of_lt hv (EReal.coe_lt_top c),
          by simpa using EReal.toReal_le_toReal hv (hbot v) (EReal.coe_ne_top c)⟩
      · rintro ⟨hvt, hvr⟩
        change F v ≤ (c : EReal)
        rw [← EReal.coe_toReal hvt.ne (hbot v)]
        exact EReal.coe_le_coe_iff.mpr hvr
    rw [hS]
    exact hconv.convex_le c

/-- **Proposition II.1.1** (Ekeland and Temam 1999, Chapter II, Section 1, p. 35): the set of
solutions of the minimization problem `inf_{u ∈ C} F(u)` is closed and convex. As in the book,
`F` is a proper convex lower semicontinuous function on `C`, here extended by `⊤` outside `C`
(`Fh` is the book's `F̂`, equation (1.4)); the closedness and convexity of `C` are then implicit
in the properties of `Fh`. -/
theorem isClosed_convex_minimizers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (Fh : E → EReal) (hout : ∀ x, x ∉ C → Fh x = ⊤) (hproper : IsProper Fh)
    (hconv : ConvexOn ℝ {x | Fh x < ⊤} (fun x => (Fh x).toReal))
    (hlsc : LowerSemicontinuous Fh) :
    IsClosed {u | u ∈ C ∧ ∀ v ∈ C, Fh u ≤ Fh v} ∧
      Convex ℝ {u | u ∈ C ∧ ∀ v ∈ C, Fh u ≤ Fh v} := by
  obtain ⟨x₀, hx₀⟩ := hproper.2
  have hset : {u | u ∈ C ∧ ∀ v ∈ C, Fh u ≤ Fh v} = ⋂ v, {u | Fh u ≤ Fh v} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨huC, hu⟩ v
      by_cases hv : v ∈ C
      · exact hu v hv
      · rw [hout v hv]
        exact le_top
    · intro hu
      refine ⟨?_, fun v _ => hu v⟩
      by_contra huC
      have := hu x₀
      rw [hout u huC] at this
      exact hx₀ (top_le_iff.mp this)
  rw [hset]
  exact ⟨isClosed_iInter fun v => hlsc.isClosed_preimage (Fh v),
    convex_iInter fun v => convex_sublevel_ereal hproper.1 hconv (Fh v)⟩

/-- **Proposition II.1.2, existence** (Ekeland and Temam 1999, Chapter II, Section 1, p. 35): on a
reflexive Banach space, a proper convex lower semicontinuous function on `C`, extended by `⊤`
outside `C`, has a minimizer on `C` if `C` is bounded or `F` is coercive over `C`
(`F(u) → +∞` as `u ∈ C`, `‖u‖ → ∞`). -/
theorem exists_minimizer_of_reflexive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (Fh : E → EReal) (hout : ∀ x, x ∉ C → Fh x = ⊤) (hproper : IsProper Fh)
    (hconv : ConvexOn ℝ {x | Fh x < ⊤} (fun x => (Fh x).toReal))
    (hlsc : LowerSemicontinuous Fh)
    (hcoer : Bornology.IsBounded C ∨
      ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ C, R < ‖u‖ → (M : EReal) < Fh u) :
    ∃ u ∈ C, ∀ v ∈ C, Fh u ≤ Fh v := by
  obtain ⟨x₀, hx₀⟩ := hproper.2
  have hmemC : ∀ x, Fh x ≠ ⊤ → x ∈ C := fun x hx => by
    by_contra h
    exact hx (hout x h)
  set L : Set E := {x | Fh x ≤ Fh x₀} with hL
  have hx₀L : x₀ ∈ L := show Fh x₀ ≤ Fh x₀ from le_rfl
  have hLC : ∀ x ∈ L, x ∈ C := fun x hx => hmemC x (ne_top_of_le_ne_top hx₀ hx)
  have hLbdd : Bornology.IsBounded L := by
    rcases hcoer with hb | hc
    · exact hb.subset hLC
    · obtain ⟨R, hR⟩ := hc (Fh x₀).toReal
      refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx => ?_
      rw [mem_closedBall_zero_iff]
      by_contra hxR
      have h1 := hR x (hLC x hx) (not_le.mp hxR)
      rw [EReal.coe_toReal hx₀ (hproper.1 x₀)] at h1
      exact absurd hx (not_le.mpr h1)
  set α : EReal := ⨅ x, Fh x with hα
  have hglb : IsGLB (Fh '' L) α := by
    refine ⟨?_, fun b hb => le_iInf fun x => ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact iInf_le Fh x
    · by_cases hx : x ∈ L
      · exact hb ⟨x, hx, rfl⟩
      · exact (hb ⟨x₀, hx₀L, rfl⟩).trans (not_le.mp hx).le
  obtain ⟨z, hzmem, hz⟩ := mem_closure_iff_seq_limit.mp (hglb.mem_closure ⟨_, x₀, hx₀L, rfl⟩)
  choose u huL huz using hzmem
  have hbdd : Bornology.IsBounded (range u) := hLbdd.subset (range_subset_iff.mpr huL)
  obtain ⟨x, φ, hφ, hweak⟩ := FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive hE hbdd
  have hlim : Tendsto (fun n => Fh (u (φ n))) atTop (𝓝 α) := by
    have := hz.comp hφ.tendsto_atTop
    simpa only [Function.comp_def, huz] using this
  have hle := FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convexOn hproper.1 hconv hlsc
    (u := fun n => u (φ n)) hweak
  rw [hlim.liminf_eq] at hle
  have hxC : x ∈ C := hmemC x (ne_top_of_le_ne_top hx₀ (hle.trans (iInf_le Fh x₀)))
  exact ⟨x, hxC, fun v _ => hle.trans (iInf_le Fh v)⟩

/-- **Proposition II.1.2, uniqueness** (Ekeland and Temam 1999, Chapter II, Section 1, p. 35):
if the extension `Fh` is strictly convex on its effective domain, two solutions of the
minimization problem on `C` coincide. -/
theorem minimizer_unique_of_strictConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (Fh : E → EReal) (hout : ∀ x, x ∉ C → Fh x = ⊤) (hproper : IsProper Fh)
    (hstrict : StrictConvexOn ℝ {x | Fh x < ⊤} (fun x => (Fh x).toReal))
    {u₁ u₂ : E} (h₁ : u₁ ∈ C) (h₂ : u₂ ∈ C)
    (hm₁ : ∀ v ∈ C, Fh u₁ ≤ Fh v) (hm₂ : ∀ v ∈ C, Fh u₂ ≤ Fh v) : u₁ = u₂ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := hproper.2
  have hx₀C : x₀ ∈ C := by
    by_contra h
    exact hx₀ (hout x₀ h)
  have h1t : Fh u₁ < ⊤ := lt_of_le_of_lt (hm₁ x₀ hx₀C) (lt_top_iff_ne_top.mpr hx₀)
  have h2t : Fh u₂ < ⊤ := lt_of_le_of_lt (hm₂ x₀ hx₀C) (lt_top_iff_ne_top.mpr hx₀)
  have heq : Fh u₁ = Fh u₂ := le_antisymm (hm₁ u₂ h₂) (hm₂ u₁ h₁)
  have hlt := hstrict.2 h1t h2t hne (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hmt : Fh ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) < ⊤ :=
    hstrict.1 h1t h2t (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
  have hmC : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ ∈ C := by
    by_contra h
    exact hmt.ne (hout _ h)
  have hge := EReal.toReal_le_toReal (hm₁ _ hmC) (hproper.1 _) hmt.ne
  have : (Fh u₁).toReal = (Fh u₂).toReal := by rw [heq]
  simp only [smul_eq_mul] at hlt
  linarith

/-! ### Propositions II.2.1 and II.2.2: characterization of solutions -/

section Gateaux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem slope_le_of_hasDerivAt {g : ℝ → ℝ} {d c : ℝ} (hg : HasDerivAt g d 0)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, g t - g 0 ≤ c * t) : d ≤ c := by
  refine le_of_tendsto hg.tendsto_slope_zero_right
    (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t htm => ?_)
  have := h t htm
  simp only [zero_add, smul_eq_mul, mem_ofPred_eq]
  rw [inv_mul_le_iff₀ htm.1]
  linarith

private theorem le_slope_of_hasDerivAt {g : ℝ → ℝ} {d c : ℝ} (hg : HasDerivAt g d 0)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, c * t ≤ g t - g 0) : c ≤ d := by
  refine ge_of_tendsto hg.tendsto_slope_zero_right
    (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t htm => ?_)
  have := h t htm
  simp only [zero_add, smul_eq_mul, mem_ofPred_eq]
  rw [le_inv_mul_iff₀ htm.1]
  linarith

private theorem segment_mem {C : Set E} (hC : Convex ℝ C) {u w : E} (hu : u ∈ C) (hw : w ∈ C)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : u + s • (w - u) ∈ C := by
  have := hC hu hw (sub_nonneg.2 hs.2) hs.1 (by ring)
  convert this using 1
  module

private theorem hasDerivAt_segment {C : Set E} (hC : Convex ℝ C) {F : E → ℝ}
    {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0)
    {u w : E} (hu : u ∈ C) (hw : w ∈ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => F (u + t • (w - u))) (F' (u + s • (w - u)) (w - u)) s := by
  have h := hderiv _ (segment_mem hC hu hw hs) (w - u)
  have h' : HasDerivAt (fun t : ℝ => F (u + s • (w - u) + t • (w - u)))
      (F' (u + s • (w - u)) (w - u)) (s - s) := by
    rwa [sub_self]
  have h'' := h'.comp_sub_const s s
  have hfun : (fun t : ℝ => F (u + t • (w - u))) =
      fun t => F (u + s • (w - u) + (t - s) • (w - u)) := by
    funext t
    congr 1
    module
  rw [hfun]
  exact h''

private theorem nonneg_at_zero_of_nonneg_on_Ioo {φ d : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (d t) t) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ d t) :
    0 ≤ d 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmono : MonotoneOn φ (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hφ t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hφ t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hφ t (Ioo_subset_Icc_self ht)).deriv]
      exact hd t ht
  refine le_slope_of_hasDerivAt (c := 0) (hφ 0 h0) fun t ht => ?_
  have := hmono h0 (Ioo_subset_Icc_self ht) ht.1.le
  linarith

private theorem gradient_inequality {C : Set E} {F : E → ℝ}
    (hF : ConvexOn ℝ C F) {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) : F' u (v - u) ≤ F v - F u := by
  refine slope_le_of_hasDerivAt (hderiv u hu (v - u)) (c := F v - F u) fun t ht => ?_
  have hconv := hF.2 hu hv (sub_nonneg.2 ht.2.le) ht.1.le (by ring : (1 - t) + t = 1)
  have e : u + t • (v - u) = (1 - t) • u + t • v := by module
  simp only [zero_smul, add_zero]
  rw [e]
  simp only [smul_eq_mul] at hconv
  linarith

private theorem monotone_gradient {C : Set E} {F : E → ℝ}
    (hF : ConvexOn ℝ C F) {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) : F' u (v - u) ≤ F' v (v - u) := by
  have h1 := gradient_inequality hF hderiv hu hv
  have h2 := gradient_inequality hF hderiv hv hu
  have e : F' v (u - v) = - F' v (v - u) := by rw [← map_neg, neg_sub]
  rw [e] at h2
  linarith

/-- **Proposition II.2.1, first equivalence** (Ekeland and Temam 1999, Chapter II, Section 2,
p. 36): for a convex function `F` that is Gâteaux differentiable on a convex set `C` (with
derivative `F' x ∈ E*`), a point `u ∈ C` minimizes `F` over `C` if and only if
`⟨F'(u), v - u⟩ ≥ 0` for all `v ∈ C`. -/
theorem isMinOn_iff_variational_inequality {C : Set E} (hC : Convex ℝ C) {F : E → ℝ}
    (hF : ConvexOn ℝ C F) {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0)
    {u : E} (hu : u ∈ C) :
    (∀ v ∈ C, F u ≤ F v) ↔ ∀ v ∈ C, 0 ≤ F' u (v - u) := by
  constructor
  · intro hmin v hv
    refine le_slope_of_hasDerivAt (hderiv u hu (v - u)) (c := 0) fun t ht => ?_
    have := hmin _ (segment_mem hC hu hv (Ioo_subset_Icc_self ht))
    simp only [zero_smul, add_zero]
    linarith
  · intro h v hv
    have := gradient_inequality hF hderiv hu hv
    linarith [h v hv]

/-- **Proposition II.2.1, second equivalence** (Ekeland and Temam 1999, Chapter II, Section 2,
p. 36-37): under the same hypotheses, `⟨F'(u), v - u⟩ ≥ 0` for all `v ∈ C` if and only if
`⟨F'(v), v - u⟩ ≥ 0` for all `v ∈ C` (the Minty form). -/
theorem variational_inequality_iff_minty {C : Set E} (hC : Convex ℝ C) {F : E → ℝ}
    (hF : ConvexOn ℝ C F) {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0)
    {u : E} (hu : u ∈ C) :
    (∀ v ∈ C, 0 ≤ F' u (v - u)) ↔ ∀ v ∈ C, 0 ≤ F' v (v - u) := by
  constructor
  · intro h v hv
    exact (h v hv).trans (monotone_gradient hF hderiv hu hv)
  · intro h w hw
    have key := nonneg_at_zero_of_nonneg_on_Ioo
      (φ := fun t : ℝ => F (u + t • (w - u)))
      (d := fun t : ℝ => F' (u + t • (w - u)) (w - u))
      (fun t ht => hasDerivAt_segment hC hderiv hu hw ht) (fun t ht => ?_)
    · simpa using key
    · have h1 := h _ (segment_mem hC hu hw (Ioo_subset_Icc_self ht))
      have e : u + t • (w - u) - u = t • (w - u) := by abel
      rw [e, map_smul, smul_eq_mul] at h1
      exact nonneg_of_mul_nonneg_right h1 ht.1

private theorem ereal_le_add_coe_iff {a b : EReal} (ha : a < ⊤) (hbot : a ≠ ⊥) (hb : b ≠ ⊥)
    (r : ℝ) : a ≤ b + (r : EReal) ↔ b = ⊤ ∨ (a.toReal ≤ b.toReal + r) := by
  lift a to ℝ using ⟨ha.ne, hbot⟩ with a' ha'
  induction b using EReal.rec with
  | bot => exact absurd rfl hb
  | top => simp
  | coe b' =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp

/-- **Proposition II.2.2, first equivalence** (Ekeland and Temam 1999, Chapter II, Section 2,
p. 38): let `F₁` be convex and Gâteaux differentiable on a convex set `C`, and `F₂ : E → EReal` a
convex function on `C` (never `⊥` there, finite somewhere). A point `u ∈ C` minimizes `F₁ + F₂`
over `C` if and only if `F₂ u` is finite and
`⟨F₁'(u), v - u⟩ + F₂(v) - F₂(u) ≥ 0` for all `v ∈ C` (written `F₂ u ≤ F₂ v + ⟨F₁'(u), v - u⟩`
so that no `∞ - ∞` occurs). -/
theorem isMinOn_add_iff_mixed_variational_inequality {C : Set E} (hC : Convex ℝ C)
    {F₁ : E → ℝ} (hF₁ : ConvexOn ℝ C F₁) {F₁' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F₁ (x + t • v)) (F₁' x v) 0)
    {F₂ : E → EReal} (hbot : ∀ x ∈ C, F₂ x ≠ ⊥)
    (hF₂ : ConvexOn ℝ {x | x ∈ C ∧ F₂ x < ⊤} (fun x => (F₂ x).toReal))
    (hproper : ∃ x ∈ C, F₂ x < ⊤) {u : E} (hu : u ∈ C) :
    (∀ v ∈ C, (F₁ u : EReal) + F₂ u ≤ (F₁ v : EReal) + F₂ v) ↔
      (F₂ u < ⊤ ∧ ∀ v ∈ C, F₂ u ≤ F₂ v + ((F₁' u (v - u) : ℝ) : EReal)) := by
  constructor
  · intro h
    obtain ⟨x₀, hx₀C, hx₀⟩ := hproper
    have hu_top : F₂ u < ⊤ := by
      by_contra hn
      have hut : F₂ u = ⊤ := not_lt_top_iff.mp hn
      have h1 := h x₀ hx₀C
      rw [hut, EReal.coe_add_top] at h1
      exact (EReal.add_ne_top (EReal.coe_ne_top _) hx₀.ne) (top_le_iff.mp h1)
    refine ⟨hu_top, fun v hv => ?_⟩
    rw [ereal_le_add_coe_iff hu_top (hbot u hu) (hbot v hv)]
    by_cases hvt : F₂ v = ⊤
    · exact Or.inl hvt
    right
    have hdu : u ∈ {x | x ∈ C ∧ F₂ x < ⊤} := ⟨hu, hu_top⟩
    have hdv : v ∈ {x | x ∈ C ∧ F₂ x < ⊤} := ⟨hv, lt_top_iff_ne_top.mpr hvt⟩
    have key : ∀ t ∈ Ioo (0 : ℝ) 1, ((F₂ u).toReal - (F₂ v).toReal) * t ≤
        F₁ (u + t • (v - u)) - F₁ (u + (0 : ℝ) • (v - u)) := by
      intro t ht
      have hxt := segment_mem hC hu hv (Ioo_subset_Icc_self ht)
      have e : (1 - t) • u + t • v = u + t • (v - u) := by module
      have hdom := hF₂.1 hdu hdv (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      have hc := hF₂.2 hdu hdv (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      rw [e] at hdom hc
      have hmin := h _ hxt
      rw [← EReal.coe_toReal hu_top.ne (hbot u hu),
        ← EReal.coe_toReal hdom.2.ne (hbot _ hxt), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin
      simp only [zero_smul, add_zero]
      simp only [smul_eq_mul] at hc
      linarith
    have := le_slope_of_hasDerivAt (hderiv u hu (v - u)) key
    linarith
  · rintro ⟨hu_top, h⟩ v hv
    by_cases hvt : F₂ v = ⊤
    · rw [hvt, EReal.coe_add_top]
      exact le_top
    have h1 := (ereal_le_add_coe_iff hu_top (hbot u hu) (hbot v hv) _).mp (h v hv)
    have hvt' : F₂ v < ⊤ := lt_top_iff_ne_top.mpr hvt
    have hg := gradient_inequality hF₁ hderiv hu hv
    rw [← EReal.coe_toReal hu_top.ne (hbot u hu), ← EReal.coe_toReal hvt (hbot v hv),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rcases h1 with h1 | h1
    · exact absurd h1 hvt
    · linarith

/-- **Proposition II.2.2, second equivalence** (Ekeland and Temam 1999, Chapter II, Section 2,
p. 38-39): under the hypotheses of the first equivalence, the mixed variational inequality
`⟨F₁'(u), v - u⟩ + F₂(v) - F₂(u) ≥ 0` for all `v ∈ C` is equivalent to its Minty form
`⟨F₁'(v), v - u⟩ + F₂(v) - F₂(u) ≥ 0` for all `v ∈ C`. -/
theorem mixed_variational_inequality_iff_minty {C : Set E} (hC : Convex ℝ C)
    {F₁ : E → ℝ} (hF₁ : ConvexOn ℝ C F₁) {F₁' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F₁ (x + t • v)) (F₁' x v) 0)
    {F₂ : E → EReal} (hbot : ∀ x ∈ C, F₂ x ≠ ⊥)
    (hF₂ : ConvexOn ℝ {x | x ∈ C ∧ F₂ x < ⊤} (fun x => (F₂ x).toReal))
    {u : E} (hu : u ∈ C) (hu_top : F₂ u < ⊤) :
    (∀ v ∈ C, F₂ u ≤ F₂ v + ((F₁' u (v - u) : ℝ) : EReal)) ↔
      (∀ v ∈ C, F₂ u ≤ F₂ v + ((F₁' v (v - u) : ℝ) : EReal)) := by
  constructor
  · intro h v hv
    rw [ereal_le_add_coe_iff hu_top (hbot u hu) (hbot v hv)]
    rcases (ereal_le_add_coe_iff hu_top (hbot u hu) (hbot v hv) _).mp (h v hv) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (h1.trans (by linarith [monotone_gradient hF₁ hderiv hu hv]))
  · intro h w hw
    rw [ereal_le_add_coe_iff hu_top (hbot u hu) (hbot w hw)]
    by_cases hwt : F₂ w = ⊤
    · exact Or.inl hwt
    right
    have hdu : u ∈ {x | x ∈ C ∧ F₂ x < ⊤} := ⟨hu, hu_top⟩
    have hdw : w ∈ {x | x ∈ C ∧ F₂ x < ⊤} := ⟨hw, lt_top_iff_ne_top.mpr hwt⟩
    have key := nonneg_at_zero_of_nonneg_on_Ioo
      (φ := fun t : ℝ => F₁ (u + t • (w - u)) + t * ((F₂ w).toReal - (F₂ u).toReal))
      (d := fun t : ℝ => F₁' (u + t • (w - u)) (w - u) + ((F₂ w).toReal - (F₂ u).toReal))
      (fun t ht => ((hasDerivAt_segment hC hderiv hu hw ht).add
        ((hasDerivAt_id t).mul_const ((F₂ w).toReal - (F₂ u).toReal))).congr_deriv (by ring))
      (fun t ht => ?_)
    · simp only [zero_smul, add_zero] at key
      linarith
    · have hxt := segment_mem hC hu hw (Ioo_subset_Icc_self ht)
      have e : (1 - t) • u + t • w = u + t • (w - u) := by module
      have hdom := hF₂.1 hdu hdw (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      have hc := hF₂.2 hdu hdw (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      rw [e] at hdom hc
      have h1 := (ereal_le_add_coe_iff hu_top (hbot u hu) (hbot _ hxt) _).mp (h _ hxt)
      have e2 : u + t • (w - u) - u = t • (w - u) := by abel
      rw [e2, map_smul, smul_eq_mul] at h1
      simp only [smul_eq_mul] at hc
      rcases h1 with h1 | h1
      · exact absurd h1 hdom.2.ne
      · have h2 : 0 ≤ t * (F₁' (u + t • (w - u)) (w - u) +
            ((F₂ w).toReal - (F₂ u).toReal)) := by nlinarith
        exact nonneg_of_mul_nonneg_right h2 ht.1

end Gateaux

end AnalysisBase.Convex
