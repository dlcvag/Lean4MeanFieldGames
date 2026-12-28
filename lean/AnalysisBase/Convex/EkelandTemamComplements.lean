/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Interfaces
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Convex.Ekeland

/-!
# Complements from Ekeland and Témam, Chapter I

This module formalizes four results from Chapter I of Ivar Ekeland and Roger Témam,
*Convex Analysis and Variational Problems* (SIAM Classics in Applied Mathematics, 1999):

* `AnalysisBase.Convex.exists_supporting_hyperplane_of_mem_frontier` (Corollary I.1.3, p. 5):
  a convex set with nonempty interior admits a closed supporting hyperplane at every boundary
  point.
* `AnalysisBase.Convex.ekeland_gateaux_sqrt` (Corollary I.6.1, p. 30): Ekeland's variational
  principle for a Gâteaux-differentiable lower semicontinuous function bounded below on a Banach
  space, producing near any `ε`-minimizer `u` a point `v` with `F v ≤ F u`, `‖u - v‖ ≤ √ε`, and
  `‖F' v‖ ≤ √ε`.
* `AnalysisBase.Convex.exists_cone_maximal` (Proposition I.6.1, p. 29): a closed nonempty subset
  of `E × ℝ` bounded below in height admits a maximal element for the Bishop–Phelps conical order
  `(u, a) ≤ (v, b) ↔ (b - a) + m * ‖v - u‖ ≤ 0` (`m > 0`).
* `AnalysisBase.Convex.real_epigraph_biconjugate_eq_closure_convexHull` (Proposition I.3.2, p. 16):
  if `F : E → EReal` admits a continuous affine minorant, the real epigraph of its restricted
  biconjugate (`Γ`-regularization) equals the closed convex hull of the real epigraph of `F`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Topology

namespace AnalysisBase.Convex

/-- **Supporting hyperplane at a boundary point** (`Convex-Boundary-Supporting-Hyperplane`,
Ekeland and Témam 1999, Chapter I, Section 1.2, Corollary 1.3, p. 5): if `A` is a convex subset
of a real normed space `E` with nonempty interior, then through every boundary point
`u ∈ frontier A` passes a closed supporting hyperplane `{z : E | p z = p u}` with `p ≠ 0`,
`p y ≤ p u` for all `y ∈ A`, and `sSup (p '' A) = p u`.

When `A` is not closed, a boundary point `u ∈ frontier A` belongs to `closure A` rather than
necessarily to `A` itself (for example `A = Ioo 0 1 ⊆ ℝ` and `u = 0`), so the supporting property
is stated via `sSup (p '' A) = p u`; if `u ∈ A` (in particular when `A` is closed), `u` attains
the supremum on `A`. -/
theorem exists_supporting_hyperplane_of_mem_frontier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} (hA : Convex ℝ A)
    (hint : (interior A).Nonempty) {u : E} (hu : u ∈ frontier A) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ (∀ y ∈ A, p y ≤ p u) ∧ sSup (p '' A) = p u := by
  obtain ⟨p, hp_ne, hp_le⟩ := geometric_hahn_banach_of_nonempty_interior_point hA hu.2 hint
  have hAne : A.Nonempty := hint.mono interior_subset
  have hpA_ne : (p '' A).Nonempty := hAne.image p
  have hpA_bdd : BddAbove (p '' A) := ⟨p u, by rintro _ ⟨y, hy, rfl⟩; exact hp_le y hy⟩
  have hpu_cl : p u ∈ closure (p '' A) :=
    image_closure_subset_closure_image p.continuous ⟨u, hu.1, rfl⟩
  have hcl_sub : closure (p '' A) ⊆ Iic (sSup (p '' A)) :=
    closure_minimal (fun _ hz => le_csSup hpA_bdd hz) isClosed_Iic
  refine ⟨p, hp_ne, hp_le, le_antisymm ?_ (hcl_sub hpu_cl)⟩
  exact csSup_le hpA_ne (by rintro _ ⟨y, hy, rfl⟩; exact hp_le y hy)

/-- Dual-norm bound at a minimum of the Ekeland-perturbed functional `w ↦ F w + δ * dist v w`
(Ekeland and Témam 1999, Chapter I, Section 6.2, eq. (6.11)–(6.13), p. 30). -/
private lemma norm_gateaux_le_of_ekeland_min {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {F' : E → StrongDual ℝ E} {v : E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmin : ∀ w : E, F v ≤ F w + δ * dist v w)
    (hderiv : ∀ w : E, HasDerivAt (fun t : ℝ => F (v + t • w)) (F' v w) 0) :
    ‖F' v‖ ≤ δ := by
  have h_lower : ∀ w : E, -(δ * ‖w‖) ≤ F' v w := by
    intro w
    have h_tendsto :
        Tendsto (fun t : ℝ => t⁻¹ • (F (v + (0 + t) • w) - F (v + (0 : ℝ) • w)))
          (𝓝[>] 0) (𝓝 (F' v w)) :=
      (hderiv w).tendsto_slope_zero_right
    refine ge_of_tendsto h_tendsto (eventually_nhdsWithin_of_forall fun t ht => ?_)
    change 0 < t at ht
    have hvw := hmin (v + t • w)
    have hdist : dist v (v + t • w) = t * ‖w‖ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    rw [hdist] at hvw
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound (F' v) hδ fun w => ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨h_lower w, ?_⟩
  have h_neg := h_lower (-w)
  simp only [norm_neg, map_neg] at h_neg
  linarith

/-- **Ekeland's variational principle for Gâteaux-differentiable functions**
(`Ekeland-Gateaux-Almost-Minimizer`, Ekeland and Témam 1999, Chapter I, Section 6.2,
Corollary 6.1, p. 30, eq. (6.14)–(6.17)): if `F : E → ℝ` is lower semicontinuous, bounded below,
and Gâteaux-differentiable on a Banach space `E` with derivative `F' : E → StrongDual ℝ E`, then
for every `ε > 0` and every `u : E` satisfying `F u ≤ sInf (Set.range F) + ε` there exists `v : E`
such that `F v ≤ F u`, `‖u - v‖ ≤ √ε`, and `‖F' v‖ ≤ √ε`. -/
theorem ekeland_gateaux_sqrt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} {F' : E → StrongDual ℝ E} (hlsc : LowerSemicontinuous F)
    (hbdd : BddBelow (Set.range F))
    (hderiv : ∀ x v : E, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0)
    {ε : ℝ} (hε : 0 < ε) {u : E} (hu : F u ≤ sInf (Set.range F) + ε) :
    ∃ v : E, F v ≤ F u ∧ ‖u - v‖ ≤ Real.sqrt ε ∧ ‖F' v‖ ≤ Real.sqrt ε := by
  set δ : ℝ := Real.sqrt ε
  have hδ : 0 < δ := Real.sqrt_pos.mpr hε
  obtain ⟨v, hv_le, hv_min⟩ := ekeland_variational_principle_real F hlsc hbdd hδ u
  have hv_fu : F v ≤ F u := by
    have hnonneg : 0 ≤ δ * dist u v := mul_nonneg hδ.le dist_nonneg
    linarith
  have hv_norm : ‖u - v‖ ≤ δ := by
    have hinf_le : sInf (Set.range F) ≤ F v := csInf_le hbdd (mem_range_self v)
    rw [dist_eq_norm] at hv_le
    have hsq : δ * δ = ε := Real.mul_self_sqrt hε.le
    have hmul : δ * ‖u - v‖ ≤ δ * δ := by linarith
    exact le_of_mul_le_mul_left hmul hδ
  have hv_min_all : ∀ w : E, F v ≤ F w + δ * dist v w := by
    intro w
    by_cases hw : w = v
    · subst hw; simp
    · exact (hv_min w hw).le
  exact ⟨v, hv_fu, hv_norm, norm_gateaux_le_of_ekeland_min hδ.le hv_min_all (hderiv v)⟩

/-- **Maximal element for the conical ordering on `E × ℝ`** (`Bishop-Phelps-Conical-Maximal`,
Ekeland and Témam 1999, Chapter I, Section 6.1, Proposition 6.1, p. 29): let `E` be a Banach
space, `m > 0`, and `S ⊆ E × ℝ` be a closed nonempty set whose heights `Prod.snd '' S` are
bounded below. Then `S` has a maximal element `p` for the ordering
`(u, a) ≤ (v, b) ↔ (b - a) + m * ‖v - u‖ ≤ 0` of (6.1)–(6.2), meaning that any `q ∈ S` with
`p ≤ q` equals `p`.

The hypothesis `S.Nonempty` makes explicit what Ekeland and Témam assume tacitly when taking an
upper bound in `S` for the empty chain: `S = ∅` is closed and `Prod.snd '' ∅ = ∅` is bounded below
(in `ℝ̄`, `inf ∅ = +∞ > -∞`), yet `∅` has no element. -/
theorem exists_cone_maximal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set (E × ℝ)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hbdd : BddBelow (Prod.snd '' S)) {m : ℝ} (hm : 0 < m) :
    ∃ p ∈ S, ∀ q ∈ S, (q.2 - p.2) + m * ‖q.1 - p.1‖ ≤ 0 → q = p := by
  have : CompleteSpace S := hS_closed.completeSpace_coe
  obtain ⟨p₀, hp₀⟩ := hS_ne
  set φ : S → ℝ := fun x => x.1.2
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_snd.comp continuous_subtype_val).lowerSemicontinuous
  have hφ_bdd : BddBelow (Set.range φ) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hB ⟨x.1, x.2, rfl⟩
  set δ : ℝ := min m (1 / 2)
  have hδ : 0 < δ := lt_min hm (by norm_num)
  obtain ⟨p, _, hp_min⟩ := ekeland_variational_principle_real φ hφ_lsc hφ_bdd hδ ⟨p₀, hp₀⟩
  refine ⟨p.1, p.2, fun q hq hcone => ?_⟩
  by_contra hne
  have hsub_ne : (⟨q, hq⟩ : S) ≠ p := fun h => hne (congrArg Subtype.val h)
  have hlt : p.1.2 < q.2 + δ * dist p.1 q := hp_min ⟨q, hq⟩ hsub_ne
  have hnorm_nonneg : 0 ≤ m * ‖q.1 - p.1.1‖ := mul_nonneg hm.le (norm_nonneg _)
  have hdiff_nonneg : 0 ≤ p.1.2 - q.2 := by linarith
  have hδ_le_m : δ ≤ m := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd1 : δ * dist p.1.1 q.1 ≤ p.1.2 - q.2 := by
    rw [dist_comm, dist_eq_norm]
    have hmul : δ * ‖q.1 - p.1.1‖ ≤ m * ‖q.1 - p.1.1‖ :=
      mul_le_mul_of_nonneg_right hδ_le_m (norm_nonneg _)
    linarith
  have hd2 : δ * dist p.1.2 q.2 ≤ p.1.2 - q.2 := by
    rw [Real.dist_eq, abs_of_nonneg hdiff_nonneg]
    calc
      δ * (p.1.2 - q.2) ≤ 1 * (p.1.2 - q.2) :=
        mul_le_mul_of_nonneg_right hδ_le_one hdiff_nonneg
      _ = p.1.2 - q.2 := one_mul _
  have hdist_le : δ * dist p.1 q ≤ p.1.2 - q.2 := by
    rw [Prod.dist_eq, mul_max_of_nonneg _ _ hδ.le]
    exact max_le hd1 hd2
  linarith

/-- **Epigraph of the `Γ`-regularization as closed convex hull**
(`Biconjugate-Epigraph-Closed-Convex-Hull`, Ekeland and Témam 1999, Chapter I, Section 3.2,
Proposition 3.2, p. 16): if `F : E → EReal` admits a continuous affine minorant on a real normed
space `E`, then the real epigraph of its restricted biconjugate (`Γ`-regularization,
Proposition I.4.1) equals the closure of the convex hull of the real epigraph of `F`. -/
theorem real_epigraph_biconjugate_eq_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → EReal)
    (ha : ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ F x) :
    {q : E × ℝ |
        conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E q.1) ≤ (q.2 : EReal)} =
      closure (convexHull ℝ {q : E × ℝ | F q.1 ≤ (q.2 : EReal)}) := by
  by_cases htop : ∀ x, F x = ⊤
  · have hepi_empty : {q : E × ℝ | F q.1 ≤ (q.2 : EReal)} = ∅ := by
      ext ⟨x, t⟩
      simp [htop x]
    have hconj_bot : ∀ p : StrongDual ℝ E, conjugate F p = ⊥ := by
      intro p
      simp [conjugate, htop, EReal.sub_top]
    have hbiconj_top :
        ∀ x : E, conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E x) = ⊤ := by
      intro x
      rw [conjugate, eq_top_iff]
      have h0 :=
        le_iSup (fun p : StrongDual ℝ E =>
          (NormedSpace.inclusionInDoubleDual ℝ E x p : EReal) - conjugate F p) 0
      exact (by simp [hconj_bot 0] : (⊤ : EReal) ≤
        (NormedSpace.inclusionInDoubleDual ℝ E x 0 : EReal) - conjugate F 0).trans h0
    have hb_empty :
        {q : E × ℝ |
          conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E q.1) ≤ (q.2 : EReal)} =
          ∅ := by
      ext ⟨x, t⟩
      simp [hbiconj_top x]
    rw [hepi_empty, hb_empty, convexHull_empty, closure_empty]
  · push Not at htop
    obtain ⟨p₀, c₀, hmin₀⟩ := ha
    have hf_bot : ∀ x, F x ≠ ⊥ := fun x =>
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hmin₀ x)
    have hf : IsProper F := ⟨hf_bot, htop⟩
    set epiF : Set (E × ℝ) := {q : E × ℝ | F q.1 ≤ (q.2 : EReal)}
    set K : Set (E × ℝ) := closure (convexHull ℝ epiF)
    have hK_closed : IsClosed K := isClosed_closure
    have hK_conv : Convex ℝ K := (convex_convexHull ℝ epiF).closure
    have hK_minorant : ∀ q ∈ K, p₀ q.1 - c₀ ≤ q.2 := by
      have hepi_min : epiF ⊆ {q : E × ℝ | p₀ q.1 - c₀ ≤ q.2} := by
        rintro ⟨x, t⟩ hxt
        exact EReal.coe_le_coe_iff.mp ((hmin₀ x).trans hxt)
      have hmin_conv : Convex ℝ {q : E × ℝ | p₀ q.1 - c₀ ≤ q.2} := by
        rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
        simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add,
          map_smul] at h₁ h₂ ⊢
        have hc : c₀ = (a + b) * c₀ := by rw [hab, one_mul]
        nlinarith
      have hmin_closed : IsClosed {q : E × ℝ | p₀ q.1 - c₀ ≤ q.2} :=
        isClosed_le ((p₀.continuous.comp continuous_fst).sub continuous_const) continuous_snd
      exact fun q hq => closure_minimal (convexHull_min hepi_min hmin_conv) hmin_closed hq
    have hK_up : ∀ x : E, ∀ t d : ℝ, (x, t) ∈ K → 0 ≤ d → (x, t + d) ∈ K := by
      intro x t d hxt hd
      set S : Set (E × ℝ) := {q : E × ℝ | (q.1, q.2 + d) ∈ K}
      have hS_closed : IsClosed S :=
        hK_closed.preimage (continuous_fst.prodMk (continuous_snd.add continuous_const))
      have hS_conv : Convex ℝ S := by
        rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
        change (a • x₁ + b • x₂, a * t₁ + b * t₂ + d) ∈ K
        have heq :
            (a • x₁ + b • x₂, a * t₁ + b * t₂ + d) =
              a • (x₁, t₁ + d) + b • (x₂, t₂ + d) := by
          ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
          calc
            a * t₁ + b * t₂ + d = a * t₁ + b * t₂ + (a + b) * d := by rw [hab, one_mul]
            _ = a * (t₁ + d) + b * (t₂ + d) := by ring
        rw [heq]
        exact hK_conv h₁ h₂ ha hb hab
      have hepi_sub_S : epiF ⊆ S := by
        rintro ⟨y, s⟩ hys
        refine subset_closure (subset_convexHull ℝ epiF ?_)
        change F y ≤ ((s + d : ℝ) : EReal)
        exact hys.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      exact closure_minimal (convexHull_min hepi_sub_S hS_conv) hS_closed hxt
    set k : E → EReal := fun x => ⨅ (t : ℝ) (_ : (x, t) ∈ K), (t : EReal)
    have hk_ne_bot : ∀ x : E, k x ≠ ⊥ := by
      intro x
      have hle : ((p₀ x - c₀ : ℝ) : EReal) ≤ k x :=
        le_iInf₂ fun t hxt => EReal.coe_le_coe_iff.mpr (hK_minorant (x, t) hxt)
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
    have hk_le_F : ∀ x : E, k x ≤ F x := by
      intro x
      rcases eq_or_ne (F x) ⊤ with hfx | hfx
      · rw [hfx]; exact le_top
      · lift F x to ℝ using ⟨hfx, hf_bot x⟩ with r hr
        have hxr : (x, r) ∈ K :=
          subset_closure (subset_convexHull ℝ epiF (by simp [epiF, ← hr]))
        exact iInf₂_le r hxr
    have hk_proper : IsProper k := by
      refine ⟨hk_ne_bot, ?_⟩
      obtain ⟨x₀, hx₀⟩ := htop
      exact ⟨x₀, ne_top_of_le_ne_top hx₀ (hk_le_F x₀)⟩
    have hepi_k : {q : E × ℝ | k q.1 ≤ (q.2 : EReal)} = K := by
      ext ⟨x, s⟩
      simp only [mem_ofPred_eq]
      constructor
      · intro hks
        have hseq : ∀ n : ℕ, (x, s + 1 / ((n : ℝ) + 1)) ∈ K := by
          intro n
          have hlt : k x < ((s + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
            hks.trans_lt (EReal.coe_lt_coe_iff.mpr (by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith))
          rw [iInf_lt_iff] at hlt
          obtain ⟨t, ht⟩ := hlt
          rw [iInf_lt_iff] at ht
          obtain ⟨hxt, hts⟩ := ht
          rw [EReal.coe_lt_coe_iff] at hts
          have hd : 0 ≤ s + 1 / ((n : ℝ) + 1) - t := by linarith
          simpa using hK_up x t (s + 1 / ((n : ℝ) + 1) - t) hxt hd
        have htend :
            Tendsto (fun n : ℕ => (x, s + 1 / ((n : ℝ) + 1))) atTop (𝓝 (x, s)) := by
          refine tendsto_const_nhds.prodMk_nhds ?_
          have h_inv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [add_zero] using tendsto_const_nhds.add h_inv
        exact hK_closed.mem_of_tendsto htend (Eventually.of_forall hseq)
      · exact fun hxs => iInf₂_le s hxs
    have hk_conv : ConvexOn ℝ {x | k x < ⊤} (fun x => (k x).toReal) :=
      (convexOn_iff_convex_real_epigraph k hk_proper).mpr (hepi_k.symm ▸ hK_conv)
    have hk_lsc : LowerSemicontinuous k :=
      (lowerSemicontinuous_iff_closed_real_epigraph k hk_proper).mpr (hepi_k.symm ▸ hK_closed)
    obtain ⟨hb_prop, hb_conv, hb_lsc, hb_le_F, hb_max⟩ :=
      biconjugate_greatest_minorant F hf ⟨p₀, c₀, hmin₀⟩
    set b : E → EReal :=
      fun x => conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E x)
    have hk_le_b : ∀ x, k x ≤ b x := hb_max k hk_proper hk_conv hk_lsc hk_le_F
    refine Subset.antisymm ?_ ?_
    · intro q hq
      rw [← hepi_k]
      exact (hk_le_b q.1).trans hq
    · have hb_epi_conv : Convex ℝ {q : E × ℝ | b q.1 ≤ (q.2 : EReal)} :=
        (convexOn_iff_convex_real_epigraph b hb_prop).mp hb_conv
      have hb_epi_closed : IsClosed {q : E × ℝ | b q.1 ≤ (q.2 : EReal)} :=
        (lowerSemicontinuous_iff_closed_real_epigraph b hb_prop).mp hb_lsc
      have hepi_sub_b : epiF ⊆ {q : E × ℝ | b q.1 ≤ (q.2 : EReal)} := fun q hq =>
        (hb_le_F q.1).trans hq
      exact closure_minimal (convexHull_min hepi_sub_b hb_epi_conv) hb_epi_closed

end AnalysisBase.Convex
