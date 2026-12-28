/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Minimax
import AnalysisBase.Convex.EkelandTemamBasics
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.FunctionalAnalysis.Kakutani
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral
import AnalysisBase.FunctionalAnalysis.WeakClosure

/-!
# Minimax Theorems on Unbounded Sets in Reflexive Spaces

This module formalizes the minimax and saddle-point theorems on unbounded closed convex subsets of
reflexive normed spaces from Ekeland and Témam, *Convex Analysis and Variational Problems* (1999),
Chapter VI, Section 2 (pp. 173–177):

* `AnalysisBase.Convex.exists_isSaddlePointOn_of_coercive` (Proposition VI.2.2, p. 173):
  existence of a saddle point and `min sup = max inf` under pointwise coercivity in each variable.
* `AnalysisBase.Convex.minimax_min_sup_of_coercive_left` (Proposition VI.2.3, p. 175):
  the one-sided minimax theorem `min_u sup_p L(u, p) = sup_p inf_u L(u, p)` when `A` is bounded or
  `u ↦ L(u, p₀)` is coercive for some `p₀ ∈ B`.
* `AnalysisBase.Convex.exists_isSaddlePointOn_of_weak_coercive` (Proposition VI.2.4, p. 176):
  existence of a saddle point and `min sup = max inf` when `A` is bounded or `u ↦ L(u, p₀)` is
  coercive for some `p₀ ∈ B`, and `B` is bounded or `p ↦ inf_{u ∈ A} L(u, p)` tends to `-∞` as
  `‖p‖ → ∞`.

All suprema and infima are stated in `EReal` so that unbounded suprema or infima evaluate to `⊤` or
`⊥` rather than defaulting to `0 : ℝ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology

namespace AnalysisBase.Convex

/-! ### Private auxiliary lemmas -/

private theorem isClosed_inter_sublevel_of_lscOn {E : Type*} [TopologicalSpace E]
    {C : Set E} {f : E → ℝ} (hC : IsClosed C) (hf : LowerSemicontinuousOn f C) (b : ℝ) :
    IsClosed (C ∩ f ⁻¹' Set.Iic b) := by
  obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf b
  rw [hv_eq]
  exact hC.inter hv_closed

private theorem isClosed_inter_suplevel_of_uscOn {E : Type*} [TopologicalSpace E]
    {C : Set E} {f : E → ℝ} (hC : IsClosed C) (hf : UpperSemicontinuousOn f C) (b : ℝ) :
    IsClosed (C ∩ f ⁻¹' Set.Ici b) := by
  obtain ⟨v, hv_closed, hv_eq⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp hf b
  rw [hv_eq]
  exact hC.inter hv_closed

private theorem convex_inter_suplevel_of_concaveOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ C f) (b : ℝ) :
    Convex ℝ (C ∩ f ⁻¹' Set.Ici b) := by
  rintro x ⟨hxC, hxb⟩ y ⟨hyC, hyb⟩ a c ha hc hac
  refine ⟨hf.1 hxC hyC ha hc hac, ?_⟩
  have hconc := hf.2 hxC hyC ha hc hac
  simp only [Set.mem_preimage, Set.mem_Ici, smul_eq_mul] at hxb hyb hconc ⊢
  have hab : a * b + c * b = b := by
    calc
      a * b + c * b = (a + c) * b := (add_mul a c b).symm
      _ = 1 * b := by rw [hac]
      _ = b := one_mul b
  have h1 : a * b ≤ a * f x := mul_le_mul_of_nonneg_left hxb ha
  have h2 : c * b ≤ c * f y := mul_le_mul_of_nonneg_left hyb hc
  linarith

private theorem extendTop_proper_convex_lsc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} [DecidablePred (· ∈ C)] {f : E → ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hf_conv : ConvexOn ℝ C f)
    (hf_lsc : LowerSemicontinuousOn f C) :
    (∀ x, x ∉ C → (if x ∈ C then (f x : EReal) else ⊤) = ⊤) ∧
      IsProper (fun x => if x ∈ C then (f x : EReal) else ⊤) ∧
      ConvexOn ℝ {x | (if x ∈ C then (f x : EReal) else ⊤) < ⊤}
        (fun x => (if x ∈ C then (f x : EReal) else ⊤).toReal) ∧
      LowerSemicontinuous (fun x => if x ∈ C then (f x : EReal) else ⊤) := by
  let Fh : E → EReal := fun x => if x ∈ C then (f x : EReal) else ⊤
  have hout : ∀ x, x ∉ C → Fh x = ⊤ := fun x hx => by simp [Fh, hx]
  have hbot : ∀ x, Fh x ≠ ⊥ := fun x => by
    by_cases hx : x ∈ C <;> simp [Fh, hx]
  have hproper : IsProper Fh := by
    obtain ⟨x₀, hx₀⟩ := hC_ne
    exact ⟨hbot, ⟨x₀, by simp [Fh, hx₀]⟩⟩
  have hdom : {x | Fh x < ⊤} = C := by
    ext x
    by_cases hx : x ∈ C <;> simp [Fh, hx, EReal.coe_lt_top]
  have hconv : ConvexOn ℝ {x | Fh x < ⊤} (fun x => (Fh x).toReal) := by
    rw [hdom]
    refine ⟨hf_conv.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a • x + b • y ∈ C := hf_conv.1 hx hy ha hb hab
    have hval := hf_conv.2 hx hy ha hb hab
    simpa [Fh, hx, hy, hxy] using hval
  have hlsc : LowerSemicontinuous Fh := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro t
    induction t using EReal.rec with
    | top =>
      have hset : Fh ⁻¹' Set.Iic ⊤ = Set.univ := by
        ext x
        simp
      rw [hset]
      exact isClosed_univ
    | bot =>
      have hset : Fh ⁻¹' Set.Iic ⊥ = ∅ := by
        ext x
        simp [hbot x]
      rw [hset]
      exact isClosed_empty
    | coe r =>
      have hset : Fh ⁻¹' Set.Iic (r : EReal) = C ∩ f ⁻¹' Set.Iic r := by
        ext x
        by_cases hx : x ∈ C <;> simp [Fh, hx]
      rw [hset]
      exact isClosed_inter_sublevel_of_lscOn hC_closed hf_lsc r
  exact ⟨hout, hproper, hconv, hlsc⟩

private theorem exists_min_on_of_bdd_or_coercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} {f : E → ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hf_conv : ConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C)
    (hcoer : Bornology.IsBounded C ∨ ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ C, R < ‖u‖ → M < f u) :
    ∃ u₀ ∈ C, ∀ u ∈ C, f u₀ ≤ f u := by
  classical
  obtain ⟨hout, hproper, hconv, hlsc⟩ := extendTop_proper_convex_lsc hC_ne hC_closed hf_conv hf_lsc
  have hcoer' : Bornology.IsBounded C ∨
      ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ C, R < ‖u‖ →
        (M : EReal) < (if u ∈ C then (f u : EReal) else ⊤) := by
    rcases hcoer with hbdd | hc
    · exact Or.inl hbdd
    · refine Or.inr fun M => ?_
      obtain ⟨R, hR⟩ := hc M
      refine ⟨R, fun u hu huR => ?_⟩
      simpa [hu] using EReal.coe_lt_coe_iff.mpr (hR u hu huR)
  obtain ⟨u₀, hu₀C, hmin⟩ :=
    exists_minimizer_of_reflexive hE _ hout hproper hconv hlsc hcoer'
  refine ⟨u₀, hu₀C, fun u huC => ?_⟩
  have h := hmin u huC
  simpa [hu₀C, huC] using h

private theorem lscOn_neg_of_uscOn {E : Type*} [TopologicalSpace E] {C : Set E} {g : E → ℝ}
    (hC_closed : IsClosed C) (hg_usc : UpperSemicontinuousOn g C) :
    LowerSemicontinuousOn (fun x => -g x) C := by
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  intro b
  refine ⟨C ∩ g ⁻¹' Set.Ici (-b), isClosed_inter_suplevel_of_uscOn hC_closed hg_usc (-b), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
  constructor
  · rintro ⟨hxC, hgx⟩
    exact ⟨hxC, hxC, by linarith⟩
  · rintro ⟨hxC, -, hgx⟩
    exact ⟨hxC, by linarith⟩

private theorem exists_affine_majorant_of_concaveOn_uscOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {g : E → ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hg_conc : ConcaveOn ℝ C g) (hg_usc : UpperSemicontinuousOn g C) :
    ∃ ℓ : StrongDual ℝ E, ∃ c : ℝ, ∀ x ∈ C, g x ≤ c + ‖ℓ‖ * ‖x‖ := by
  classical
  have hf_conv : ConvexOn ℝ C (fun x => -g x) := hg_conc.neg
  have hf_lsc : LowerSemicontinuousOn (fun x => -g x) C := lscOn_neg_of_uscOn hC_closed hg_usc
  obtain ⟨-, hproper, hconv, hlsc⟩ := extendTop_proper_convex_lsc hC_ne hC_closed hf_conv hf_lsc
  obtain ⟨ℓ, c, hmin⟩ := exists_affine_minorant _ hproper hconv hlsc
  refine ⟨ℓ, c, fun x hxC => ?_⟩
  have h1 := hmin x
  simp only [hxC, ↓reduceIte, EReal.coe_le_coe_iff] at h1
  have h2 : -ℓ x ≤ ‖ℓ‖ * ‖x‖ := by
    calc
      -ℓ x ≤ |ℓ x| := neg_le_abs (ℓ x)
      _ = ‖ℓ x‖ := (Real.norm_eq_abs (ℓ x)).symm
      _ ≤ ‖ℓ‖ * ‖x‖ := ℓ.le_opNorm x
  linarith

private theorem weak_lscOn_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} (hC_closed : IsClosed C) (hf_conv : ConvexOn ℝ C f)
    (hf_lsc : LowerSemicontinuousOn f C) :
    LowerSemicontinuousOn (fun x => f ((toWeakSpace ℝ E).symm x)) (toWeakSpace ℝ E '' C) := by
  let W := toWeakSpace ℝ E
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  intro b
  let S : Set E := C ∩ f ⁻¹' Set.Iic b
  have hS_closed : IsClosed S := isClosed_inter_sublevel_of_lscOn hC_closed hf_lsc b
  have hS_conv : Convex ℝ S := hf_conv.convex_le b
  have hWS_closed : IsClosed (W '' S) := by
    have hcl : closure (W '' S) = W '' S := by
      rw [← hS_conv.toWeakSpace_closure ℝ, hS_closed.closure_eq]
    rw [← hcl]
    exact isClosed_closure
  refine ⟨W '' S, hWS_closed, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, hxC, rfl⟩, hyb⟩
    refine ⟨⟨x, hxC, rfl⟩, ⟨x, ⟨hxC, ?_⟩, rfl⟩⟩
    simpa [W] using hyb
  · rintro ⟨-, ⟨x, ⟨hxC, hxb⟩, rfl⟩⟩
    exact ⟨⟨x, hxC, rfl⟩, by simpa [W] using hxb⟩

private theorem weak_uscOn_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} (hC_closed : IsClosed C) (hf_conc : ConcaveOn ℝ C f)
    (hf_usc : UpperSemicontinuousOn f C) :
    UpperSemicontinuousOn (fun x => f ((toWeakSpace ℝ E).symm x)) (toWeakSpace ℝ E '' C) := by
  let W := toWeakSpace ℝ E
  rw [upperSemicontinuousOn_iff_preimage_Ici]
  intro b
  let S : Set E := C ∩ f ⁻¹' Set.Ici b
  have hS_closed : IsClosed S := isClosed_inter_suplevel_of_uscOn hC_closed hf_usc b
  have hS_conv : Convex ℝ S := convex_inter_suplevel_of_concaveOn hf_conc b
  have hWS_closed : IsClosed (W '' S) := by
    have hcl : closure (W '' S) = W '' S := by
      rw [← hS_conv.toWeakSpace_closure ℝ, hS_closed.closure_eq]
    rw [← hcl]
    exact isClosed_closure
  refine ⟨W '' S, hWS_closed, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, hxC, rfl⟩, hyb⟩
    refine ⟨⟨x, hxC, rfl⟩, ⟨x, ⟨hxC, ?_⟩, rfl⟩⟩
    simpa [W] using hyb
  · rintro ⟨-, ⟨x, ⟨hxC, hxb⟩, rfl⟩⟩
    exact ⟨⟨x, hxC, rfl⟩, by simpa [W] using hxb⟩

/-- Proposition VI.2.1 (p. 171): existence of a saddle point on bounded closed convex subsets of
reflexive normed spaces. -/
private theorem exists_isSaddlePointOn_of_isBounded {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hA_bdd : Bornology.IsBounded A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hB_bdd : Bornology.IsBounded B)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B) :
    ∃ u_bar ∈ A, ∃ p_bar ∈ B, IsSaddlePointOn A B L u_bar p_bar := by
  let Wv := toWeakSpace ℝ V
  let Wz := toWeakSpace ℝ Z
  let Aw : Set (WeakSpace ℝ V) := Wv '' A
  let Bw : Set (WeakSpace ℝ Z) := Wz '' B
  let Lw : WeakSpace ℝ V → WeakSpace ℝ Z → ℝ := fun x y => L (Wv.symm x) (Wz.symm y)
  have hAw_ne : Aw.Nonempty := hA_ne.image Wv
  have hAw_conv : Convex ℝ Aw := hA_conv.linear_image Wv.toLinearMap
  have hAw_comp : IsCompact Aw :=
    AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact hV hA_closed hA_conv
      hA_bdd
  have hBw_ne : Bw.Nonempty := hB_ne.image Wz
  have hBw_conv : Convex ℝ Bw := hB_conv.linear_image Wz.toLinearMap
  have hBw_comp : IsCompact Bw :=
    AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact hZ hB_closed hB_conv
      hB_bdd
  have hLw_lsc : ∀ y ∈ Bw, LowerSemicontinuousOn (fun x => Lw x y) Aw := by
    rintro _ ⟨p, hpB, rfl⟩
    simpa [Lw, Wz] using weak_lscOn_image hA_closed (hL_conv p hpB) (hL_lsc p hpB)
  have hLw_qconv : ∀ y ∈ Bw, QuasiconvexOn ℝ Aw (fun x => Lw x y) := by
    rintro _ ⟨p, hpB, rfl⟩
    refine ConvexOn.quasiconvexOn ⟨hAw_conv, ?_⟩
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
    have h := (hL_conv p hpB).2 hu₁ hu₂ ha hb hab
    have hlin : Wv.symm (a • Wv u₁ + b • Wv u₂) = a • u₁ + b • u₂ := by
      simp [map_add, map_smul]
    simpa [Lw, hlin] using h
  have hLw_usc : ∀ x ∈ Aw, UpperSemicontinuousOn (fun y => Lw x y) Bw := by
    rintro _ ⟨u, huA, rfl⟩
    simpa [Lw, Wv] using weak_uscOn_image hB_closed (hL_conc u huA) (hL_usc u huA)
  have hLw_qconc : ∀ x ∈ Aw, QuasiconcaveOn ℝ Bw (fun y => Lw x y) := by
    rintro _ ⟨u, huA, rfl⟩
    refine ConcaveOn.quasiconcaveOn ⟨hBw_conv, ?_⟩
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    have h := (hL_conc u huA).2 hp₁ hp₂ ha hb hab
    have hlin : Wz.symm (a • Wz p₁ + b • Wz p₂) = a • p₁ + b • p₂ := by
      simp [map_add, map_smul]
    simpa [Lw, hlin] using h
  obtain ⟨_, ⟨u_bar, hu_bar, rfl⟩, _, ⟨p_bar, hp_bar, rfl⟩, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hAw_ne hAw_conv hAw_comp hLw_lsc hLw_qconv hBw_conv hBw_ne
      hBw_comp hLw_usc hLw_qconc
  refine ⟨u_bar, hu_bar, p_bar, hp_bar, fun u hu p hp => ?_⟩
  have h := hsaddle (Wv u) ⟨u, hu, rfl⟩ (Wz p) ⟨p, hp, rfl⟩
  simpa [Lw] using h

private theorem weak_mem_of_eventually_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {u : ℕ → E} {x : E}
    (hweak : ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (𝓝 (φ x)))
    (huS : ∀ᶠ n in atTop, u n ∈ S) : x ∈ S := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp huS
  obtain ⟨y, hy_mem, hy_tendsto⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_tail_of_weakly_tendsto hweak
  refine hS_closed.mem_of_tendsto hy_tendsto ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine convexHull_min ?_ hS_conv (hy_mem n)
  rintro _ ⟨k, hk, rfl⟩
  exact hN k (le_trans hn hk)

private theorem le_of_weak_tendsto_of_convexOn_lscOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} (hC_closed : IsClosed C)
    (hf_conv : ConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C)
    {u : ℕ → E} {x : E} (huC : ∀ n, u n ∈ C)
    (hweak : ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (𝓝 (φ x)))
    {a : ℕ → ℝ} {α : ℝ} (ha : Tendsto a atTop (𝓝 α))
    (hle : ∀ᶠ n in atTop, f (u n) ≤ a n) : f x ≤ α := by
  by_contra! hlt
  set ε : ℝ := (f x - α) / 2 with hε_def
  have hε : 0 < ε := by linarith
  have ha_ev : ∀ᶠ n in atTop, a n < α + ε := ha.eventually (eventually_lt_nhds (by linarith))
  have hu_sub : ∀ᶠ n in atTop, u n ∈ C ∩ f ⁻¹' Set.Iic (α + ε) := by
    filter_upwards [hle, ha_ev] with n hn₁ hn₂
    exact ⟨huC n, le_of_lt (lt_of_le_of_lt hn₁ hn₂)⟩
  have hx_mem : x ∈ C ∩ f ⁻¹' Set.Iic (α + ε) :=
    weak_mem_of_eventually_mem (isClosed_inter_sublevel_of_lscOn hC_closed hf_lsc (α + ε))
      (hf_conv.convex_le (α + ε)) hweak hu_sub
  have hfx : f x ≤ α + ε := hx_mem.2
  linarith

private theorem ge_of_weak_tendsto_of_concaveOn_uscOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} (hC_closed : IsClosed C)
    (hf_conc : ConcaveOn ℝ C f) (hf_usc : UpperSemicontinuousOn f C)
    {u : ℕ → E} {x : E} (huC : ∀ n, u n ∈ C)
    (hweak : ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (𝓝 (φ x)))
    {a : ℕ → ℝ} {α : ℝ} (ha : Tendsto a atTop (𝓝 α))
    (hge : ∀ᶠ n in atTop, a n ≤ f (u n)) : α ≤ f x := by
  by_contra! hlt
  set ε : ℝ := (α - f x) / 2 with hε_def
  have hε : 0 < ε := by linarith
  have ha_ev : ∀ᶠ n in atTop, α - ε < a n := ha.eventually (eventually_gt_nhds (by linarith))
  have hu_sup : ∀ᶠ n in atTop, u n ∈ C ∩ f ⁻¹' Set.Ici (α - ε) := by
    filter_upwards [hge, ha_ev] with n hn₁ hn₂
    exact ⟨huC n, le_of_lt (lt_of_lt_of_le hn₂ hn₁)⟩
  have hx_mem : x ∈ C ∩ f ⁻¹' Set.Ici (α - ε) :=
    weak_mem_of_eventually_mem (isClosed_inter_suplevel_of_uscOn hC_closed hf_usc (α - ε))
      (convex_inter_suplevel_of_concaveOn hf_conc (α - ε)) hweak hu_sup
  have hfx : α - ε ≤ f x := hx_mem.2
  linarith

/-- Combined Proposition VI.2.2 and Remark VI.2.1 (pp. 173–174): existence of a saddle point when
each set is either bounded or admits a pointwise coercivity witness in the other set. -/
private theorem exists_isSaddlePointOn_of_bdd_or_coercive {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
    (hcoer_u : Bornology.IsBounded A ∨
      ∃ p₀ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀)
    (hcoer_p : Bornology.IsBounded B ∨
      ∃ u₀ ∈ A, ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → L u₀ p < M) :
    ∃ u_bar ∈ A, ∃ p_bar ∈ B, IsSaddlePointOn A B L u_bar p_bar := by
  obtain ⟨p₀, hp₀B, hp₀_coer⟩ :
      ∃ p₀ ∈ B, Bornology.IsBounded A ∨ ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀ := by
    rcases hcoer_u with hA_bdd | ⟨p₀, hp₀B, hc⟩
    · obtain ⟨p₀, hp₀B⟩ := hB_ne
      exact ⟨p₀, hp₀B, Or.inl hA_bdd⟩
    · exact ⟨p₀, hp₀B, Or.inr hc⟩
  obtain ⟨u₀, hu₀A, hu₀_coer⟩ :
      ∃ u₀ ∈ A, Bornology.IsBounded B ∨ ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → L u₀ p < M := by
    rcases hcoer_p with hB_bdd | ⟨u₀, hu₀A, hc⟩
    · obtain ⟨u₀, hu₀A⟩ := hA_ne
      exact ⟨u₀, hu₀A, Or.inl hB_bdd⟩
    · exact ⟨u₀, hu₀A, Or.inr hc⟩
  obtain ⟨u_min, -, hu_min⟩ :=
    exists_min_on_of_bdd_or_coercive hV hA_ne hA_closed (hL_conv p₀ hp₀B) (hL_lsc p₀ hp₀B) hp₀_coer
  have hneg_lsc : LowerSemicontinuousOn (fun p => -L u₀ p) B :=
    lscOn_neg_of_uscOn hB_closed (hL_usc u₀ hu₀A)
  have hu₀_coer_neg : Bornology.IsBounded B ∨
      ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → M < -L u₀ p := by
    rcases hu₀_coer with hB_bdd | hc
    · exact Or.inl hB_bdd
    · refine Or.inr fun M => ?_
      obtain ⟨R, hR⟩ := hc (-M)
      refine ⟨R, fun p hp hpR => ?_⟩
      have := hR p hp hpR
      linarith
  obtain ⟨p_max, -, hp_max_neg⟩ :=
    exists_min_on_of_bdd_or_coercive hZ hB_ne hB_closed (hL_conc u₀ hu₀A).neg hneg_lsc
      hu₀_coer_neg
  set m₁ : ℝ := L u_min p₀ with hm₁_def
  set m₂ : ℝ := L u₀ p_max with hm₂_def
  have hm₁ : ∀ u ∈ A, m₁ ≤ L u p₀ := hu_min
  have hm₂ : ∀ p ∈ B, L u₀ p ≤ m₂ := fun p hp => by
    have h := hp_max_neg p hp
    change -L u₀ p_max ≤ -L u₀ p at h
    linarith
  let R₀ : ℝ := max ‖u₀‖ ‖p₀‖
  let An : ℕ → Set V := fun n => A ∩ Metric.closedBall 0 (R₀ + (n : ℝ))
  let Bn : ℕ → Set Z := fun n => B ∩ Metric.closedBall 0 (R₀ + (n : ℝ))
  have hu₀_An : ∀ n, u₀ ∈ An n := fun n => by
    refine ⟨hu₀A, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖u₀‖ ≤ R₀ := le_max_left _ _
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hp₀_Bn : ∀ n, p₀ ∈ Bn n := fun n => by
    refine ⟨hp₀B, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖p₀‖ ≤ R₀ := le_max_right _ _
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hAn_saddle : ∀ n, ∃ un ∈ An n, ∃ pn ∈ Bn n, IsSaddlePointOn (An n) (Bn n) L un pn := by
    intro n
    exact exists_isSaddlePointOn_of_isBounded hV hZ L
      ⟨u₀, hu₀_An n⟩ (hA_closed.inter Metric.isClosed_closedBall)
      (hA_conv.inter (convex_closedBall 0 _))
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
      ⟨p₀, hp₀_Bn n⟩ (hB_closed.inter Metric.isClosed_closedBall)
      (hB_conv.inter (convex_closedBall 0 _))
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
      (fun p hp => ⟨hA_conv.inter (convex_closedBall 0 _),
        fun _ hu₁ _ hu₂ _ _ ha hb hab => (hL_conv p hp.1).2 hu₁.1 hu₂.1 ha hb hab⟩)
      (fun p hp => (hL_lsc p hp.1).mono Set.inter_subset_left)
      (fun u hu => ⟨hB_conv.inter (convex_closedBall 0 _),
        fun _ hp₁ _ hp₂ _ _ ha hb hab => (hL_conc u hu.1).2 hp₁.1 hp₂.1 ha hb hab⟩)
      (fun u hu => (hL_usc u hu.1).mono Set.inter_subset_left)
  choose un hun pn hpn hsaddle_n using hAn_saddle
  have hunA : ∀ n, un n ∈ A := fun n => (hun n).1
  have hpnB : ∀ n, pn n ∈ B := fun n => (hpn n).1
  have hval_bounds : ∀ n, m₁ ≤ L (un n) p₀ ∧ L (un n) p₀ ≤ L (un n) (pn n) ∧
      L (un n) (pn n) ≤ L u₀ (pn n) ∧ L u₀ (pn n) ≤ m₂ := by
    intro n
    refine ⟨hm₁ (un n) (hunA n), ?_, ?_, hm₂ (pn n) (hpnB n)⟩
    · exact hsaddle_n n (un n) (hun n) p₀ (hp₀_Bn n)
    · exact hsaddle_n n u₀ (hu₀_An n) (pn n) (hpn n)
  have hun_bdd : Bornology.IsBounded (Set.range un) := by
    rcases hp₀_coer with hA_bdd | hc
    · exact hA_bdd.subset (by rintro _ ⟨n, rfl⟩; exact hunA n)
    · obtain ⟨R, hR⟩ := hc m₂
      refine (Metric.isBounded_closedBall (x := (0 : V)) (r := R)).subset ?_
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      have hlt := hR (un n) (hunA n) hgt
      obtain ⟨-, h2, h3, h4⟩ := hval_bounds n
      linarith
  have hpn_bdd : Bornology.IsBounded (Set.range pn) := by
    rcases hu₀_coer with hB_bdd | hc
    · exact hB_bdd.subset (by rintro _ ⟨n, rfl⟩; exact hpnB n)
    · obtain ⟨R, hR⟩ := hc m₁
      refine (Metric.isBounded_closedBall (x := (0 : Z)) (r := R)).subset ?_
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      have hlt := hR (pn n) (hpnB n) hgt
      obtain ⟨h1, h2, h3, -⟩ := hval_bounds n
      linarith
  obtain ⟨u_bar, φ₁, hφ₁_mono, hu_weak₁⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive hV hun_bdd
  have hpn_sub_bdd : Bornology.IsBounded (Set.range fun k => pn (φ₁ k)) :=
    hpn_bdd.subset (by rintro _ ⟨k, rfl⟩; exact ⟨φ₁ k, rfl⟩)
  obtain ⟨p_bar, φ₂, hφ₂_mono, hp_weak₂⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive hZ hpn_sub_bdd
  have hL_Icc : ∀ k, L (un (φ₁ (φ₂ k))) (pn (φ₁ (φ₂ k))) ∈ Set.Icc m₁ m₂ := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := hval_bounds (φ₁ (φ₂ k))
    exact ⟨by linarith, by linarith⟩
  obtain ⟨α, -, φ₃, hφ₃_mono, hL_tendsto⟩ := isCompact_Icc.tendsto_subseq hL_Icc
  let ψ : ℕ → ℕ := fun k => φ₁ (φ₂ (φ₃ k))
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono)
  have hu_weak : ∀ f : StrongDual ℝ V, Tendsto (fun k => f (un (ψ k))) atTop (𝓝 (f u_bar)) :=
    fun f => (hu_weak₁ f).comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  have hp_weak : ∀ g : StrongDual ℝ Z, Tendsto (fun k => g (pn (ψ k))) atTop (𝓝 (g p_bar)) :=
    fun g => (hp_weak₂ g).comp hφ₃_mono.tendsto_atTop
  have hu_bar_mem : u_bar ∈ A :=
    weak_mem_of_eventually_mem hA_closed hA_conv hu_weak (Eventually.of_forall fun k => hunA (ψ k))
  have hp_bar_mem : p_bar ∈ B :=
    weak_mem_of_eventually_mem hB_closed hB_conv hp_weak (Eventually.of_forall fun k => hpnB (ψ k))
  refine ⟨u_bar, hu_bar_mem, p_bar, hp_bar_mem, fun u hu p hp => ?_⟩
  let K : ℕ := Nat.ceil (max ‖u‖ ‖p‖)
  have hu_ev : ∀ᶠ k in atTop, u ∈ An (ψ k) := by
    filter_upwards [eventually_ge_atTop K] with k hk
    refine ⟨hu, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hK₁ : ‖u‖ ≤ max ‖u‖ ‖p‖ := le_max_left _ _
    have hK₂ : max ‖u‖ ‖p‖ ≤ (K : ℝ) := Nat.le_ceil _
    have hK₃ : (K : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.mpr (le_trans hk (hψ_mono.id_le k))
    have hR₀ : 0 ≤ R₀ := le_trans (norm_nonneg u₀) (le_max_left _ _)
    linarith
  have hp_ev : ∀ᶠ k in atTop, p ∈ Bn (ψ k) := by
    filter_upwards [eventually_ge_atTop K] with k hk
    refine ⟨hp, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hK₁ : ‖p‖ ≤ max ‖u‖ ‖p‖ := le_max_right _ _
    have hK₂ : max ‖u‖ ‖p‖ ≤ (K : ℝ) := Nat.le_ceil _
    have hK₃ : (K : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.mpr (le_trans hk (hψ_mono.id_le k))
    have hR₀ : 0 ≤ R₀ := le_trans (norm_nonneg u₀) (le_max_left _ _)
    linarith
  have hle_ev : ∀ᶠ k in atTop, L (un (ψ k)) p ≤ L (un (ψ k)) (pn (ψ k)) := by
    filter_upwards [hp_ev] with k hpk
    exact hsaddle_n (ψ k) (un (ψ k)) (hun (ψ k)) p hpk
  have hge_ev : ∀ᶠ k in atTop, L (un (ψ k)) (pn (ψ k)) ≤ L u (pn (ψ k)) := by
    filter_upwards [hu_ev] with k huk
    exact hsaddle_n (ψ k) u huk (pn (ψ k)) (hpn (ψ k))
  have hleft : L u_bar p ≤ α :=
    le_of_weak_tendsto_of_convexOn_lscOn hA_closed (hL_conv p hp) (hL_lsc p hp)
      (fun k => hunA (ψ k)) hu_weak hL_tendsto hle_ev
  have hright : α ≤ L u p_bar :=
    ge_of_weak_tendsto_of_concaveOn_uscOn hB_closed (hL_conc u hu) (hL_usc u hu)
      (fun k => hpnB (ψ k)) hp_weak hL_tendsto hge_ev
  exact le_trans hleft hright

private theorem saddlePoint_ereal_values {V Z : Type*} {A : Set V} {B : Set Z}
    {L : V → Z → ℝ} {u_bar : V} (hu_bar : u_bar ∈ A) {p_bar : Z} (hp_bar : p_bar ∈ B)
    (hsaddle : IsSaddlePointOn A B L u_bar p_bar) :
    (L u_bar p_bar : EReal) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) ∧
      (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal) := by
  have hsaddle_ereal : IsSaddlePointOn A B (fun u p => (L u p : EReal)) u_bar p_bar :=
    fun u hu p hp => EReal.coe_le_coe_iff.mpr (hsaddle u hu p hp)
  obtain ⟨hinfsup, hsupinf⟩ := isSaddlePointOn_value hu_bar hp_bar hsaddle_ereal
  exact ⟨hinfsup.symm, hinfsup.trans hsupinf.symm⟩

private theorem concaveOn_sub_mul_norm_sq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : Set Z} {g : Z → ℝ} (hg : ConcaveOn ℝ B g) {ε : ℝ} (hε : 0 ≤ ε) :
    ConcaveOn ℝ B (fun p => g p - ε * ‖p‖ ^ 2) := by
  refine ⟨hg.1, fun p hp q hq a b ha hb hab => ?_⟩
  have hg_ineq := hg.2 hp hq ha hb hab
  simp only [smul_eq_mul] at hg_ineq ⊢
  have hnorm_tri : ‖a • p + b • q‖ ≤ a * ‖p‖ + b * ‖q‖ := by
    calc
      ‖a • p + b • q‖ ≤ ‖a • p‖ + ‖b • q‖ := norm_add_le _ _
      _ = a * ‖p‖ + b * ‖q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq₁ : ‖a • p + b • q‖ ^ 2 ≤ (a * ‖p‖ + b * ‖q‖) ^ 2 := by
    have h0 : 0 ≤ ‖a • p + b • q‖ := norm_nonneg _
    nlinarith
  have hsq₂ : (a * ‖p‖ + b * ‖q‖) ^ 2 ≤ a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 := by
    have hprod : 0 ≤ a * b * (‖p‖ - ‖q‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - (a * ‖p‖ + b * ‖q‖) ^ 2 =
        a * b * (‖p‖ - ‖q‖) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    linarith
  have hmul : ε * ‖a • p + b • q‖ ^ 2 ≤ ε * (a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_trans hsq₁ hsq₂) hε
  linarith

private theorem uscOn_sub_continuous {Z : Type*} [TopologicalSpace Z] {B : Set Z}
    {g h : Z → ℝ} (hg : UpperSemicontinuousOn g B) (hh : Continuous h) :
    UpperSemicontinuousOn (fun p => g p - h p) B := by
  intro p hp y hy
  change g p - h p < y at hy
  set δ : ℝ := (y - (g p - h p)) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  have hg_ev : ∀ᶠ q in 𝓝[B] p, g q < g p + δ := hg p hp (g p + δ) (by linarith)
  have hh_cont : ContinuousWithinAt (fun q => -h q) B p :=
    (hh.neg).continuousAt.continuousWithinAt
  have hh_ev : ∀ᶠ q in 𝓝[B] p, -h q < -h p + δ := hh_cont (Iio_mem_nhds (by linarith))
  filter_upwards [hg_ev, hh_ev] with q hq₁ hq₂
  change g q - h q < y
  linarith

private theorem neg_biInf_coe_eq_biSup_neg {V : Type*} (A : Set V) (f : V → ℝ) :
    -(⨅ u ∈ A, (f u : EReal)) = ⨆ u ∈ A, ((-f u : ℝ) : EReal) := by
  apply le_antisymm
  · rw [EReal.neg_le]
    refine le_iInf₂ fun u hu => ?_
    rw [EReal.neg_le]
    exact le_iSup₂_of_le u hu (by simp)
  · refine iSup₂_le fun u hu => ?_
    rw [EReal.le_neg]
    exact iInf₂_le_of_le u hu (by simp)

/-! ### Main theorems (Ekeland and Témam, Chapter VI, Section 2) -/

/-- **Coercive Saddle-Point Theorem in Reflexive Spaces**
(`Saddle-Point-Coercive-Reflexive`, Ekeland and Témam 1999, Chapter VI, Section 2.1,
Proposition 2.2, p. 173): let `A ⊆ V` and `B ⊆ Z` be nonempty closed convex subsets of reflexive
real normed spaces, and let `L : V → Z → ℝ` be convex and lower semicontinuous on `A` in its first
argument and concave and upper semicontinuous on `B` in its second argument. If there exist
`p₀ ∈ B` with `L(u, p₀) → +∞` as `‖u‖ → ∞` (`u ∈ A`) and `u₀ ∈ A` with `L(u₀, p) → -∞` as
`‖p‖ → ∞` (`p ∈ B`), then `L` admits at least one saddle point `(u_bar, p_bar) ∈ A × B`, and
`L(u_bar, p_bar) = inf_{u ∈ A} sup_{p ∈ B} L(u, p) = sup_{p ∈ B} inf_{u ∈ A} L(u, p)`. -/
theorem exists_isSaddlePointOn_of_coercive {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
    (hcoer_u : ∃ p₀ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀)
    (hcoer_p : ∃ u₀ ∈ A, ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → L u₀ p < M) :
    ∃ u_bar ∈ A, ∃ p_bar ∈ B, IsSaddlePointOn A B L u_bar p_bar ∧
      (L u_bar p_bar : EReal) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) ∧
      (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal) := by
  obtain ⟨u_bar, hu_bar, p_bar, hp_bar, hsaddle⟩ :=
    exists_isSaddlePointOn_of_bdd_or_coercive hV hZ L hA_ne hA_closed hA_conv hB_ne hB_closed
      hB_conv hL_conv hL_lsc hL_conc hL_usc (Or.inr hcoer_u) (Or.inr hcoer_p)
  obtain ⟨hval₁, hval₂⟩ := saddlePoint_ereal_values hu_bar hp_bar hsaddle
  exact ⟨u_bar, hu_bar, p_bar, hp_bar, hsaddle, hval₁, hval₂⟩

/-- **One-Sided Coercive Minimax Theorem**
(`Minimax-One-Sided-Coercive`, Ekeland and Témam 1999, Chapter VI, Section 2.2, Proposition 2.3,
p. 175): let `A ⊆ V` and `B ⊆ Z` be nonempty closed convex subsets of reflexive real normed
spaces, and let `L : V → Z → ℝ` be convex and lower semicontinuous on `A` in its first argument
and concave and upper semicontinuous on `B` in its second argument. If `A` is bounded or there
exists `p₀ ∈ B` with `L(u, p₀) → +∞` as `‖u‖ → ∞` (`u ∈ A`), then there exists `u_bar ∈ A`
attaining `min_{u ∈ A} sup_{p ∈ B} L(u, p)` and
`min_{u ∈ A} sup_{p ∈ B} L(u, p) = sup_{p ∈ B} inf_{u ∈ A} L(u, p)`. -/
theorem minimax_min_sup_of_coercive_left {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
    (hcoer_u : Bornology.IsBounded A ∨
      ∃ p₀ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀) :
    ∃ u_bar ∈ A, (⨆ p ∈ B, (L u_bar p : EReal)) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) ∧
      (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal) := by
  set γ : EReal := ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal)
  set β_val : EReal := ⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)
  have hγ_le_β : γ ≤ β_val := iSup₂_iInf₂_le_iInf₂_iSup₂ A B fun u p => (L u p : EReal)
  obtain ⟨p₀, hp₀B, hp₀_coer⟩ :
      ∃ p₀ ∈ B, Bornology.IsBounded A ∨ ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀ := by
    rcases hcoer_u with hA_bdd | ⟨p₀, hp₀B, hc⟩
    · obtain ⟨p₀, hp₀B⟩ := hB_ne
      exact ⟨p₀, hp₀B, Or.inl hA_bdd⟩
    · exact ⟨p₀, hp₀B, Or.inr hc⟩
  obtain ⟨u_min, -, hu_min⟩ :=
    exists_min_on_of_bdd_or_coercive hV hA_ne hA_closed (hL_conv p₀ hp₀B) (hL_lsc p₀ hp₀B) hp₀_coer
  have hγ_bot : γ ≠ ⊥ := by
    have hle : ((L u_min p₀ : ℝ) : EReal) ≤ γ := by
      refine le_trans ?_ (le_iSup₂ (f := fun p _ => ⨅ u ∈ A, (L u p : EReal)) p₀ hp₀B)
      exact le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr (hu_min u hu)
    intro hbot
    rw [hbot] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  by_cases hγ_top : γ = ⊤
  · obtain ⟨u_bar, hu_bar⟩ := hA_ne
    have hβ_top : β_val = ⊤ := top_le_iff.mp (hγ_top ▸ hγ_le_β)
    have hsup_top : (⨆ p ∈ B, (L u_bar p : EReal)) = ⊤ :=
      top_le_iff.mp (hβ_top ▸ iInf₂_le (f := fun u _ => ⨆ p ∈ B, (L u p : EReal)) u_bar hu_bar)
    exact ⟨u_bar, hu_bar, hsup_top.trans hβ_top.symm, hβ_top.trans hγ_top.symm⟩
  · lift γ to ℝ using ⟨hγ_top, hγ_bot⟩ with cγ hcγ
    obtain ⟨u₀, hu₀A⟩ := id hA_ne
    obtain ⟨ℓ, c, hmaj⟩ :=
      exists_affine_majorant_of_concaveOn_uscOn hB_ne hB_closed (hL_conc u₀ hu₀A) (hL_usc u₀ hu₀A)
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
    let L_reg : ℕ → V → Z → ℝ := fun n u p => L u p - ε n * ‖p‖ ^ 2
    have hreg_saddle : ∀ n, ∃ un ∈ A, ∃ pn ∈ B, IsSaddlePointOn A B (L_reg n) un pn := by
      intro n
      have hconv_n : ∀ p ∈ B, ConvexOn ℝ A (fun u => L_reg n u p) := by
        intro p hp
        refine ⟨hA_conv, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
        have h := (hL_conv p hp).2 hu₁ hu₂ ha hb hab
        simp only [L_reg, smul_eq_mul] at h ⊢
        have hab' : (a + b) * (ε n * ‖p‖ ^ 2) = ε n * ‖p‖ ^ 2 := by rw [hab, one_mul]
        linarith
      have hlsc_n : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L_reg n u p) A := by
        intro p hp u hu y hy
        have h := (hL_lsc p hp) u hu (y + ε n * ‖p‖ ^ 2) (by dsimp [L_reg] at hy; linarith)
        filter_upwards [h] with v hv
        dsimp [L_reg]
        linarith
      have hconc_n : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L_reg n u p) :=
        fun u hu => concaveOn_sub_mul_norm_sq (hL_conc u hu) (hε_pos n).le
      have husc_n : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L_reg n u p) B := fun u hu =>
        uscOn_sub_continuous (hL_usc u hu) (continuous_const.mul (continuous_norm.pow 2))
      have hcoer_un : Bornology.IsBounded A ∨
          ∃ p₁ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L_reg n u p₁ := by
        rcases hp₀_coer with hA_bdd | hc
        · exact Or.inl hA_bdd
        · refine Or.inr ⟨p₀, hp₀B, fun M => ?_⟩
          obtain ⟨R, hR⟩ := hc (M + ε n * ‖p₀‖ ^ 2)
          refine ⟨R, fun u hu huR => ?_⟩
          have h := hR u hu huR
          dsimp [L_reg]
          linarith
      have hcoer_pn : ∃ u₁ ∈ A, ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → L_reg n u₁ p < M := by
        refine ⟨u₀, hu₀A, fun M => ?_⟩
        let R : ℝ := max 1 ((‖ℓ‖ + |c - M| + 1) / ε n)
        refine ⟨R, fun p hp hpR => ?_⟩
        have ht₁ : 1 < ‖p‖ := lt_of_le_of_lt (le_max_left _ _) hpR
        have ht_pos : 0 < ‖p‖ := by linarith
        have hdiv : (‖ℓ‖ + |c - M| + 1) / ε n < ‖p‖ := lt_of_le_of_lt (le_max_right _ _) hpR
        have hmul₁ : ‖ℓ‖ + |c - M| + 1 < ‖p‖ * ε n := (div_lt_iff₀ (hε_pos n)).mp hdiv
        have hmul₂ : (‖ℓ‖ + |c - M| + 1) * ‖p‖ < (‖p‖ * ε n) * ‖p‖ :=
          mul_lt_mul_of_pos_right hmul₁ ht_pos
        have habs₁ : c - M ≤ |c - M| := le_abs_self (c - M)
        have habs₂ : |c - M| ≤ |c - M| * ‖p‖ := le_mul_of_one_le_right (abs_nonneg _) ht₁.le
        have hmaj_p : L u₀ p ≤ c + ‖ℓ‖ * ‖p‖ := hmaj p hp
        have hsq : (‖p‖ * ε n) * ‖p‖ = ε n * ‖p‖ ^ 2 := by ring
        have hexp : (‖ℓ‖ + |c - M| + 1) * ‖p‖ = ‖ℓ‖ * ‖p‖ + |c - M| * ‖p‖ + ‖p‖ := by ring
        dsimp [L_reg]
        linarith
      exact exists_isSaddlePointOn_of_bdd_or_coercive hV hZ (L_reg n) hA_ne hA_closed hA_conv
        hB_ne hB_closed hB_conv hconv_n hlsc_n hconc_n husc_n hcoer_un (Or.inr hcoer_pn)
    choose un hunA pn hpnB hsaddle_n using hreg_saddle
    have hval_le_cγ : ∀ n, L_reg n (un n) (pn n) ≤ cγ := by
      intro n
      have hle_u : ∀ u ∈ A, L_reg n (un n) (pn n) ≤ L u (pn n) := by
        intro u hu
        have h := hsaddle_n n u hu (pn n) (hpnB n)
        dsimp [L_reg] at h
        have hnn : 0 ≤ ε n * ‖pn n‖ ^ 2 := mul_nonneg (hε_pos n).le (sq_nonneg _)
        linarith
      have hle_ereal : ((L_reg n (un n) (pn n) : ℝ) : EReal) ≤ (cγ : EReal) := by
        rw [hcγ]
        refine le_trans ?_ (le_iSup₂ (f := fun p _ => ⨅ u ∈ A, (L u p : EReal)) (pn n) (hpnB n))
        exact le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr (hle_u u hu)
      exact EReal.coe_le_coe_iff.mp hle_ereal
    have hun_bound : ∀ n, ∀ p ∈ B, L (un n) p ≤ cγ + ε n * ‖p‖ ^ 2 := by
      intro n p hp
      have h1 := hsaddle_n n (un n) (hunA n) p hp
      have h2 := hval_le_cγ n
      dsimp [L_reg] at h1
      linarith
    have hun_bdd : Bornology.IsBounded (Set.range un) := by
      rcases hp₀_coer with hA_bdd | hc
      · exact hA_bdd.subset (by rintro _ ⟨n, rfl⟩; exact hunA n)
      · obtain ⟨R, hR⟩ := hc (cγ + ‖p₀‖ ^ 2)
        refine (Metric.isBounded_closedBall (x := (0 : V)) (r := R)).subset ?_
        rintro _ ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra! hgt
        have hlt := hR (un n) (hunA n) hgt
        have hbd := hun_bound n p₀ hp₀B
        have hε_le_one : ε n ≤ 1 := by
          dsimp [ε]
          exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        have hmul : ε n * ‖p₀‖ ^ 2 ≤ 1 * ‖p₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hε_le_one (sq_nonneg _)
        linarith
    obtain ⟨u_bar, φ, hφ_mono, hu_weak⟩ :=
      AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive hV hun_bdd
    have hu_bar_mem : u_bar ∈ A :=
      weak_mem_of_eventually_mem hA_closed hA_conv hu_weak
        (Eventually.of_forall fun k => hunA (φ k))
    have hu_bar_le : ∀ p ∈ B, L u_bar p ≤ cγ := by
      intro p hp
      have hε_tendsto : Tendsto (fun k => cγ + ε (φ k) * ‖p‖ ^ 2) atTop (𝓝 cγ) := by
        have h0 : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
      exact le_of_weak_tendsto_of_convexOn_lscOn hA_closed (hL_conv p hp) (hL_lsc p hp)
        (fun k => hunA (φ k)) hu_weak hε_tendsto
        (Eventually.of_forall fun k => hun_bound (φ k) p hp)
    have hsup_le_γ : (⨆ p ∈ B, (L u_bar p : EReal)) ≤ (cγ : EReal) :=
      iSup₂_le fun p hp => EReal.coe_le_coe_iff.mpr (hu_bar_le p hp)
    have hβ_le_sup : β_val ≤ ⨆ p ∈ B, (L u_bar p : EReal) :=
      iInf₂_le (f := fun u _ => ⨆ p ∈ B, (L u p : EReal)) u_bar hu_bar_mem
    have hsup_eq_β : (⨆ p ∈ B, (L u_bar p : EReal)) = β_val :=
      le_antisymm (le_trans hsup_le_γ hγ_le_β) hβ_le_sup
    have hβ_eq_γ : β_val = (cγ : EReal) :=
      le_antisymm (le_trans hβ_le_sup hsup_le_γ) hγ_le_β
    exact ⟨u_bar, hu_bar_mem, hsup_eq_β, hβ_eq_γ⟩

/-- **Weakly Coercive Saddle-Point Theorem in Reflexive Spaces**
(`Saddle-Point-Weak-Coercive-Reflexive`, Ekeland and Témam 1999, Chapter VI, Section 2.2,
Proposition 2.4, p. 176): let `A ⊆ V` and `B ⊆ Z` be nonempty closed convex subsets of reflexive
real normed spaces, and let `L : V → Z → ℝ` be convex and lower semicontinuous on `A` in its first
argument and concave and upper semicontinuous on `B` in its second argument. Assume that `A` is
bounded or there exists `p₀ ∈ B` with `L(u, p₀) → +∞` as `‖u‖ → ∞` (`u ∈ A`), and that `B` is
bounded or `inf_{u ∈ A} L(u, p) → -∞` as `‖p‖ → ∞` (`p ∈ B`). Then `L` admits at least one saddle
point `(u_bar, p_bar) ∈ A × B`, and
`L(u_bar, p_bar) = inf_{u ∈ A} sup_{p ∈ B} L(u, p) = sup_{p ∈ B} inf_{u ∈ A} L(u, p)`. -/
theorem exists_isSaddlePointOn_of_weak_coercive {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
    (hcoer_u : Bornology.IsBounded A ∨
      ∃ p₀ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀)
    (hcoer_p : Bornology.IsBounded B ∨
      ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → (⨅ u ∈ A, (L u p : EReal)) < (M : EReal)) :
    ∃ u_bar ∈ A, ∃ p_bar ∈ B, IsSaddlePointOn A B L u_bar p_bar ∧
      (L u_bar p_bar : EReal) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) ∧
      (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal) := by
  classical
  obtain ⟨u_bar, hu_bar, hu_opt, hminmax⟩ :=
    minimax_min_sup_of_coercive_left hV hZ L hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv
      hL_conv hL_lsc hL_conc hL_usc hcoer_u
  obtain ⟨p₀, hp₀B, hp₀_coer⟩ :
      ∃ p₀ ∈ B, Bornology.IsBounded A ∨ ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀ := by
    rcases hcoer_u with hA_bdd | ⟨p₀, hp₀B, hc⟩
    · obtain ⟨p₀, hp₀B⟩ := hB_ne
      exact ⟨p₀, hp₀B, Or.inl hA_bdd⟩
    · exact ⟨p₀, hp₀B, Or.inr hc⟩
  obtain ⟨u_min, -, hu_min⟩ :=
    exists_min_on_of_bdd_or_coercive hV hA_ne hA_closed (hL_conv p₀ hp₀B) (hL_lsc p₀ hp₀B) hp₀_coer
  obtain ⟨u₀, hu₀A⟩ := id hA_ne
  let G : Z → EReal := fun p => if p ∈ B then ⨆ u ∈ A, ((-L u p : ℝ) : EReal) else ⊤
  have hG_out : ∀ p, p ∉ B → G p = ⊤ := fun p hp => by simp [G, hp]
  have hG_bot : ∀ p, G p ≠ ⊥ := by
    intro p
    by_cases hp : p ∈ B
    · have hle : ((-L u₀ p : ℝ) : EReal) ≤ G p := by
        simp only [G, hp, ↓reduceIte]
        exact le_iSup₂ (f := fun u _ => ((-L u p : ℝ) : EReal)) u₀ hu₀A
      intro hbot
      rw [hbot] at hle
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    · simp [G, hp]
  have hG_proper : IsProper G := by
    refine ⟨hG_bot, ⟨p₀, ?_⟩⟩
    have hle : G p₀ ≤ ((-L u_min p₀ : ℝ) : EReal) := by
      simp only [G, hp₀B, ↓reduceIte]
      refine iSup₂_le fun u hu => EReal.coe_le_coe_iff.mpr ?_
      have := hu_min u hu
      linarith
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hG_conv : ConvexOn ℝ {p | G p < ⊤} (fun p => (G p).toReal) := by
    have hdom_sub : ∀ p, G p < ⊤ → p ∈ B := by
      intro p hp
      by_contra hnot
      simp [G, hnot] at hp
    have hG_comb : ∀ {p₁ p₂ : Z} (hp₁ : G p₁ < ⊤) (hp₂ : G p₂ < ⊤) {a b : ℝ},
        0 ≤ a → 0 ≤ b → a + b = 1 →
        G (a • p₁ + b • p₂) ≤ ((a * (G p₁).toReal + b * (G p₂).toReal : ℝ) : EReal) := by
      intro p₁ p₂ hp₁ hp₂ a b ha hb hab
      have hp₁B : p₁ ∈ B := hdom_sub p₁ hp₁
      have hp₂B : p₂ ∈ B := hdom_sub p₂ hp₂
      have hpB : a • p₁ + b • p₂ ∈ B := hB_conv hp₁B hp₂B ha hb hab
      have hGp₁ : G p₁ = ((G p₁).toReal : EReal) := (EReal.coe_toReal hp₁.ne (hG_bot p₁)).symm
      have hGp₂ : G p₂ = ((G p₂).toReal : EReal) := (EReal.coe_toReal hp₂.ne (hG_bot p₂)).symm
      simp only [G, hpB, ↓reduceIte]
      refine iSup₂_le fun u hu => ?_
      have h1 : -L u p₁ ≤ (G p₁).toReal := by
        apply EReal.coe_le_coe_iff.mp
        rw [← hGp₁]
        simp only [G, hp₁B, ↓reduceIte]
        exact le_iSup₂ (f := fun v _ => ((-L v p₁ : ℝ) : EReal)) u hu
      have h2 : -L u p₂ ≤ (G p₂).toReal := by
        apply EReal.coe_le_coe_iff.mp
        rw [← hGp₂]
        simp only [G, hp₂B, ↓reduceIte]
        exact le_iSup₂ (f := fun v _ => ((-L v p₂ : ℝ) : EReal)) u hu
      have hconc := (hL_conc u hu).2 hp₁B hp₂B ha hb hab
      simp only [smul_eq_mul] at hconc
      have h3 : -L u (a • p₁ + b • p₂) ≤ a * (-L u p₁) + b * (-L u p₂) := by linarith
      have h4 : a * (-L u p₁) + b * (-L u p₂) ≤ a * (G p₁).toReal + b * (G p₂).toReal := by
        have ha' := mul_le_mul_of_nonneg_left h1 ha
        have hb' := mul_le_mul_of_nonneg_left h2 hb
        linarith
      exact EReal.coe_le_coe_iff.mpr (le_trans h3 h4)
    refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab =>
      lt_of_le_of_lt (hG_comb hp₁ hp₂ ha hb hab) (EReal.coe_lt_top _),
      fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_⟩
    let rhs : ℝ := a * (G p₁).toReal + b * (G p₂).toReal
    have hle : G (a • p₁ + b • p₂) ≤ (rhs : EReal) := hG_comb hp₁ hp₂ ha hb hab
    have htr := EReal.toReal_le_toReal hle (hG_bot _) (EReal.coe_ne_top rhs)
    rw [EReal.toReal_coe] at htr
    simpa [rhs, smul_eq_mul] using htr
  have hG_lsc : LowerSemicontinuous G := by
    let Gu : V → Z → EReal := fun u p => if p ∈ B then ((-L u p : ℝ) : EReal) else ⊤
    have hGu_lsc : ∀ u ∈ A, LowerSemicontinuous (Gu u) := fun u hu =>
      (extendTop_proper_convex_lsc hB_ne hB_closed (hL_conc u hu).neg
        (lscOn_neg_of_uscOn hB_closed (hL_usc u hu))).2.2.2
    have hG_eq : ∀ p, G p = ⨆ u ∈ A, Gu u p := by
      intro p
      by_cases hp : p ∈ B
      · simp [G, Gu, hp]
      · simp only [G, Gu, hp, ↓reduceIte]
        exact (top_le_iff.mp (le_iSup₂_of_le u₀ hu₀A le_rfl)).symm
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro t
    have hpre : G ⁻¹' Set.Iic t = ⋂ u, ⋂ (_ : u ∈ A), Gu u ⁻¹' Set.Iic t := by
      ext p
      simp [hG_eq p]
    rw [hpre]
    exact isClosed_iInter fun u => isClosed_iInter fun hu => (hGu_lsc u hu).isClosed_preimage t
  have hG_eq_neg : ∀ p ∈ B, G p = -(⨅ u ∈ A, (L u p : EReal)) := by
    intro p hp
    simp only [G, hp, ↓reduceIte]
    exact (neg_biInf_coe_eq_biSup_neg A fun u => L u p).symm
  have hG_coer :
      Bornology.IsBounded B ∨ ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → (M : EReal) < G p := by
    rcases hcoer_p with hB_bdd | hc
    · exact Or.inl hB_bdd
    · refine Or.inr fun M => ?_
      obtain ⟨R, hR⟩ := hc (-M)
      refine ⟨R, fun p hp hpR => ?_⟩
      rw [hG_eq_neg p hp]
      have hlt := EReal.neg_lt_neg_iff.mpr (hR p hp hpR)
      simpa using hlt
  obtain ⟨p_bar, hp_bar, hp_min⟩ :=
    exists_minimizer_of_reflexive hZ G hG_out hG_proper hG_conv hG_lsc hG_coer
  have hp_opt : (⨅ u ∈ A, (L u p_bar : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal) := by
    refine le_antisymm (le_iSup₂ (f := fun p _ => ⨅ u ∈ A, (L u p : EReal)) p_bar hp_bar) ?_
    refine iSup₂_le fun p hp => ?_
    have h := hp_min p hp
    rw [hG_eq_neg p_bar hp_bar, hG_eq_neg p hp, EReal.neg_le_neg_iff] at h
    exact h
  have hsaddle_ereal : IsSaddlePointOn A B (fun u p => (L u p : EReal)) u_bar p_bar :=
    (isSaddlePointOn_iff_primal_dual_optimal (fun u p => (L u p : EReal)) hu_bar hp_bar).mpr
      ⟨hu_opt, hp_opt, hminmax⟩
  have hsaddle : IsSaddlePointOn A B L u_bar p_bar :=
    fun u hu p hp => EReal.coe_le_coe_iff.mp (hsaddle_ereal u hu p hp)
  obtain ⟨hval₁, hval₂⟩ := saddlePoint_ereal_values hu_bar hp_bar hsaddle
  exact ⟨u_bar, hu_bar, p_bar, hp_bar, hsaddle, hval₁, hval₂⟩

end AnalysisBase.Convex
