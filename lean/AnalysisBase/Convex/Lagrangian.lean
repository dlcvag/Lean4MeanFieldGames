/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate
import AnalysisBase.Convex.Interfaces
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Convex.Minimax
import AnalysisBase.Spec.Convex.Lagrangian

/-!
# Lagrangians and Saddle Points in Ekeland–Témam Perturbation Duality

This module formalizes results from Chapter III, Sections 2 and 3 of Ekeland and Témam,
*Convex Analysis and Variational Problems* (1999), on general perturbation duality
`Φ : V × Y → EReal` between real normed spaces `V` and `Y`:

* `AnalysisBase.Convex.normal_solvable_iff_stable`: Corollary III.2.1 (p. 52), equivalence for
  `Φ ∈ Γ₀(V × Y)` of (i) normality and solvability of both `𝒫` and `𝒫*`, (ii) stability of both
  `𝒫` and `𝒫*`, and (iii) stability and solvability of `𝒫`.
* `AnalysisBase.Convex.lagrangian`: Definition III.3.1 (pp. 54–55), the Lagrangian
  `L(u, p*) = -⨆ p, ((p* p : EReal) - Φ (u, p))` associated with the perturbation function `Φ`.
* `AnalysisBase.Convex.lagrangian_concave_and_upperSemicontinuous` and
  `AnalysisBase.Convex.lagrangian_convex_fst`: Lemma III.3.1 (p. 55), concavity and norm/weak-star
  upper semicontinuity of `p* ↦ L(u, p*)` and convexity of `u ↦ L(u, p*)` when `Φ` is convex.
* `AnalysisBase.Convex.isSaddlePointOn_lagrangian_iff`: Proposition III.3.1 (p. 57), saddle-point
  characterization of primal and dual solutions with zero duality gap for `Φ ∈ Γ₀(V × Y)`.
* `AnalysisBase.Convex.primal_optimal_iff_exists_saddlePoint_of_stable`: Proposition III.3.2
  (pp. 57–58), characterization of primal solutions via existence of a dual multiplier forming a
  saddle point when `Φ ∈ Γ₀(V × Y)` and `𝒫` is stable.

Note: Corollary I.4.1 (`F*** = F*`, p. 18) is already formalized as
`AnalysisBase.Convex.conjugate_biconjugate_eq` in `AnalysisBase.Convex.EkelandTemamBasics`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology

namespace AnalysisBase.Convex

/-! ### Private `EReal`, conjugate, and perturbation helpers -/

private theorem ereal_neg_iSup {ι : Type*} (f : ι → EReal) :
    -(⨆ i, f i) = ⨅ i, -f i := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun i => EReal.neg_le_neg_iff.mpr (le_iSup f i)
  · rw [← neg_neg (⨅ i, -f i), EReal.neg_le_neg_iff]
    refine iSup_le fun i => ?_
    simpa using EReal.neg_le_neg_iff.mpr (iInf_le (fun j => -f j) i)

private theorem ereal_neg_iInf {ι : Type*} (f : ι → EReal) :
    -(⨅ i, f i) = ⨆ i, -f i := by
  have h := ereal_neg_iSup (fun i => -f i)
  simpa [neg_neg] using (congrArg Neg.neg h).symm

private theorem top_sub_coe_ereal (r : ℝ) : (⊤ : EReal) - (r : EReal) = ⊤ := by
  change (⊤ : EReal) + -(r : EReal) = ⊤
  rw [← EReal.coe_neg]
  exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-r))

private theorem neg_coe_sub_ereal (r : ℝ) (t : EReal) :
    -((r : EReal) - t) = t - (r : EReal) := by
  induction t using EReal.rec with
  | bot =>
    change -((r : EReal) + ⊤) = ⊥ + -(r : EReal)
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r), EReal.bot_add]
    rfl
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring
  | top =>
    change -((r : EReal) + ⊥) = (⊤ : EReal) - (r : EReal)
    rw [EReal.add_bot, top_sub_coe_ereal]
    rfl

/-- Weak duality for a general perturbation function `Φ : V × Y → EReal` (Ekeland and Témam 1999,
Chapter III, Proposition 1.1, p. 48): `-Φ*(0, p*) ≤ Φ(u, 0)` for all `u` and `p*`. -/
private theorem neg_conjugate_zero_coprod_le {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (u : V) (pstar : StrongDual ℝ Y) :
    -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) ≤ Φ (u, 0) := by
  have h_le :
      (((0 : StrongDual ℝ V).coprod pstar) (u, 0) : EReal) - Φ (u, 0) ≤
        conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) :=
    le_iSup (fun z : V × Y => (((0 : StrongDual ℝ V).coprod pstar) z : EReal) - Φ z) (u, 0)
  have h_eval : ((0 : StrongDual ℝ V).coprod pstar) (u, 0) = 0 := by
    change (0 : StrongDual ℝ V) u + pstar 0 = 0
    simp
  rw [h_eval, EReal.coe_zero, zero_sub] at h_le
  simpa using EReal.neg_le_neg_iff.mpr h_le

/-- If `pstarbar ∈ ∂h(0)` for `h(p) = ⨅ u, Φ(u, p)` with `Φ` proper, then `pstarbar` solves `𝒫*`,
`inf 𝒫 = sup 𝒫*` is finite, and both `𝒫` and `𝒫*` are normal. -/
private theorem primal_subgrad_zero_imp {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    {pstarbar : StrongDual ℝ Y}
    (hp : pstarbar ∈ subdifferential (fun p : Y => ⨅ u : V, Φ (u, p)) 0) :
    let h : Y → EReal := fun p => ⨅ u : V, Φ (u, p)
    let k : StrongDual ℝ V → EReal :=
      fun ustar => ⨅ pstar : StrongDual ℝ Y, conjugate Φ (ustar.coprod pstar)
    h 0 ≠ ⊥ ∧ h 0 ≠ ⊤ ∧ LowerSemicontinuousAt h 0 ∧
      k 0 ≠ ⊥ ∧ k 0 ≠ ⊤ ∧
      LowerSemicontinuousAt (fun w : WeakDual ℝ V => k w.toStrongDual) 0 ∧
      -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) = -k 0 ∧
      h 0 = -k 0 := by
  intro h k
  obtain ⟨hh_bot, hh_top, hsub⟩ := hp
  let r : ℝ := (h 0).toReal
  have hr : (r : EReal) = h 0 := EReal.coe_toReal hh_top hh_bot
  have h_conj_le : conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) ≤ ((-r : ℝ) : EReal) := by
    rw [conjugate]
    refine iSup_le ?_
    rintro ⟨u, p⟩
    have h_min : ((r + pstarbar p : ℝ) : EReal) ≤ Φ (u, p) := by
      have hp0 : h 0 + (pstarbar (p - 0) : EReal) ≤ h p := hsub p
      rw [← hr, sub_zero, ← EReal.coe_add] at hp0
      exact hp0.trans (iInf_le (fun v : V => Φ (v, p)) u)
    have h_app : ((0 : StrongDual ℝ V).coprod pstarbar) (u, p) = pstarbar p := by
      change (0 : StrongDual ℝ V) u + pstarbar p = pstarbar p
      simp
    rw [h_app]
    rcases eq_or_ne (Φ (u, p)) ⊤ with htop | hntop
    · rw [htop, EReal.sub_top]
      exact bot_le
    · lift Φ (u, p) to ℝ using ⟨hntop, hΦ.1 (u, p)⟩ with s hs
      rw [EReal.coe_le_coe_iff] at h_min
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have h_weak_all : ∀ qstar : StrongDual ℝ Y,
      -conjugate Φ ((0 : StrongDual ℝ V).coprod qstar) ≤ (r : EReal) := by
    intro qstar
    rw [hr]
    exact le_iInf fun u => neg_conjugate_zero_coprod_le Φ u qstar
  have h_pstar_val : -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) = (r : EReal) := by
    refine le_antisymm (h_weak_all pstarbar) ?_
    simpa [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr h_conj_le
  have hk0_eq : k 0 = ((-r : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · exact (iInf_le (fun pstar : StrongDual ℝ Y =>
        conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)) pstarbar).trans h_conj_le
    · refine le_iInf fun qstar => ?_
      have hq := EReal.neg_le_neg_iff.mpr (h_weak_all qstar)
      simpa [EReal.coe_neg] using hq
  have h_lsc_h : LowerSemicontinuousAt h 0 := by
    let g : Y → EReal := fun p => ((r + pstarbar p : ℝ) : EReal)
    have hg_cont : Continuous g :=
      EReal.continuous_coe_iff.mpr (continuous_const.add pstarbar.continuous)
    have hg0 : g 0 = h 0 := by simp [g, ← hr]
    have hg_le : ∀ p : Y, g p ≤ h p := by
      intro p
      have hp0 : h 0 + (pstarbar (p - 0) : EReal) ≤ h p := hsub p
      rw [← hr, sub_zero, ← EReal.coe_add] at hp0
      exact hp0
    intro a ha
    rw [← hg0] at ha
    filter_upwards [hg_cont.continuousAt.lowerSemicontinuousAt a ha] with p hp_lt
    exact hp_lt.trans_le (hg_le p)
  have h_lsc_k : LowerSemicontinuousAt (fun w : WeakDual ℝ V => k w.toStrongDual) 0 := by
    let m : WeakDual ℝ V → EReal := fun w => ⨆ u : V, ((w u : EReal) - Φ (u, 0))
    have hm_lsc : LowerSemicontinuous m := by
      refine lowerSemicontinuous_iSup fun u => ?_
      rcases eq_or_ne (Φ (u, 0)) ⊤ with htop | hntop
      · have h_const : (fun w : WeakDual ℝ V => (w u : EReal) - Φ (u, 0)) = fun _ => ⊥ := by
          ext w
          simp [htop]
        rw [h_const]
        exact lowerSemicontinuous_const
      · lift Φ (u, 0) to ℝ using ⟨hntop, hΦ.1 (u, 0)⟩ with s hs
        have h_eq : (fun w : WeakDual ℝ V => (w u : EReal) - (s : EReal)) =
            fun w => ((w u - s : ℝ) : EReal) := by
          ext w
          exact (EReal.coe_sub (w u) s).symm
        rw [h_eq]
        exact (EReal.continuous_coe_iff.mpr
          ((WeakDual.eval_continuous u).sub continuous_const)).lowerSemicontinuous
    have hm_le : ∀ w : WeakDual ℝ V, m w ≤ k w.toStrongDual := by
      intro w
      refine le_iInf fun qstar => iSup_le fun u => ?_
      have h_app : (w.toStrongDual.coprod qstar) (u, 0) = w u := by
        change w.toStrongDual u + qstar 0 = w u
        simp
      rw [← h_app]
      exact le_iSup (fun z : V × Y => ((w.toStrongDual.coprod qstar) z : EReal) - Φ z) (u, 0)
    have hm0 : m 0 = k ((0 : WeakDual ℝ V).toStrongDual) := by
      have hm0_calc : m 0 = -h 0 := by
        have h0 : ∀ u : V, (0 : WeakDual ℝ V) u = 0 := fun _ => rfl
        simp only [m, h0, EReal.coe_zero, zero_sub]
        exact (ereal_neg_iInf (fun u : V => Φ (u, 0))).symm
      rw [hm0_calc, ← hr, map_zero, hk0_eq, EReal.coe_neg]
    intro a ha
    dsimp only at ha
    rw [← hm0] at ha
    filter_upwards [hm_lsc.lowerSemicontinuousAt 0 a ha] with w hw_lt
    exact hw_lt.trans_le (hm_le w)
  refine ⟨hh_bot, hh_top, h_lsc_h, ?_, ?_, h_lsc_k, ?_, ?_⟩
  · rw [hk0_eq]
    exact EReal.coe_ne_bot (-r)
  · rw [hk0_eq]
    exact EReal.coe_ne_top (-r)
  · rw [h_pstar_val, hk0_eq, EReal.coe_neg, neg_neg]
  · rw [← hr, hk0_eq, EReal.coe_neg, neg_neg]

/-- For `Φ ∈ Γ₀(V × Y)`, `inclusionInDoubleDual ubar ∈ ∂k(0)` holds if and only if `k 0` is finite
and `Φ(ubar, 0) = -k 0` (Ekeland and Témam 1999, Chapter III, Lemma 2.4 applied to `𝒫*`, p. 52). -/
private theorem mem_subdifferential_dual_value_iff {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ) (ubar : V) :
    let k : StrongDual ℝ V → EReal :=
      fun ustar => ⨅ pstar : StrongDual ℝ Y, conjugate Φ (ustar.coprod pstar)
    NormedSpace.inclusionInDoubleDual ℝ V ubar ∈ subdifferential k 0 ↔
      k 0 ≠ ⊥ ∧ k 0 ≠ ⊤ ∧ Φ (ubar, 0) = -k 0 := by
  intro k
  constructor
  · rintro ⟨hk_bot, hk_top, hsub⟩
    refine ⟨hk_bot, hk_top, ?_⟩
    let c : ℝ := (k 0).toReal
    have hc : (c : EReal) = k 0 := EReal.coe_toReal hk_top hk_bot
    have h_upper : Φ (ubar, 0) ≤ ((-c : ℝ) : EReal) := by
      rw [← fenchel_moreau Φ hΦ hΦc hΦl (ubar, 0), conjugate]
      refine iSup_le fun L => ?_
      let ustar : StrongDual ℝ V := L.comp (ContinuousLinearMap.inl ℝ V Y)
      let pstar : StrongDual ℝ Y := L.comp (ContinuousLinearMap.inr ℝ V Y)
      have hL_coprod : ustar.coprod pstar = L := ContinuousLinearMap.coprod_comp_inl_inr L
      have h_k_le : ((c + L (ubar, 0) : ℝ) : EReal) ≤ conjugate Φ L := by
        have h1 : k 0 + (NormedSpace.inclusionInDoubleDual ℝ V ubar (ustar - 0) : EReal) ≤
            k ustar := hsub ustar
        have h_eval : NormedSpace.inclusionInDoubleDual ℝ V ubar (ustar - 0) = L (ubar, 0) := by
          simp [ustar]
        rw [← hc, h_eval, ← EReal.coe_add] at h1
        exact h1.trans ((iInf_le (fun qstar : StrongDual ℝ Y =>
          conjugate Φ (ustar.coprod qstar)) pstar).trans (by rw [hL_coprod]))
      have h_bidual :
          NormedSpace.inclusionInDoubleDual ℝ (V × Y) (ubar, 0) L = L (ubar, 0) := rfl
      rw [h_bidual]
      rcases eq_or_ne (conjugate Φ L) ⊤ with htop | hntop
      · rw [htop, EReal.sub_top]
        exact bot_le
      · lift conjugate Φ L to ℝ using ⟨hntop, conjugate_ne_bot _ hΦ L⟩ with s hs
        rw [EReal.coe_le_coe_iff] at h_k_le
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    have h_lower : -k 0 ≤ Φ (ubar, 0) := by
      rw [show -k 0 = ⨆ pstar : StrongDual ℝ Y,
        -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) from
          ereal_neg_iInf (fun pstar => conjugate Φ ((0 : StrongDual ℝ V).coprod pstar))]
      exact iSup_le fun pstar => neg_conjugate_zero_coprod_le Φ ubar pstar
    refine le_antisymm ?_ h_lower
    simpa [← hc, EReal.coe_neg] using h_upper
  · rintro ⟨hk_bot, hk_top, hubar⟩
    refine ⟨hk_bot, hk_top, fun ustar => ?_⟩
    let c : ℝ := (k 0).toReal
    have hc : (c : EReal) = k 0 := EReal.coe_toReal hk_top hk_bot
    have hubar_coe : Φ (ubar, 0) = ((-c : ℝ) : EReal) := by
      simpa [← hc, EReal.coe_neg] using hubar
    refine le_iInf fun pstar => ?_
    have h_le :
        (((ustar.coprod pstar) (ubar, 0) : ℝ) : EReal) - Φ (ubar, 0) ≤
          conjugate Φ (ustar.coprod pstar) :=
      le_iSup (fun z : V × Y => ((ustar.coprod pstar) z : EReal) - Φ z) (ubar, 0)
    have h_eval : (ustar.coprod pstar) (ubar, 0) = ustar ubar := by
      change ustar ubar + pstar 0 = ustar ubar
      simp
    have h_bidual :
        NormedSpace.inclusionInDoubleDual ℝ V ubar (ustar - 0) = ustar ubar := by
      simp
    rw [h_eval, hubar_coe, ← EReal.coe_sub] at h_le
    change k 0 + (NormedSpace.inclusionInDoubleDual ℝ V ubar (ustar - 0) : EReal) ≤ _
    rw [← hc, h_bidual, ← EReal.coe_add]
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans h_le

/-- Convexity of the real epigraph of the marginal value function `h(p) = ⨅ u, Φ(u, p)` when `Φ`
has convex real epigraph (Ekeland and Témam 1999, Chapter III, Remark 2.1, p. 50). -/
private theorem convex_real_epigraph_inf_fst {V Y : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    {Φ : V × Y → EReal} (hconv : Convex ℝ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)}) :
    Convex ℝ {q : Y × ℝ | (⨅ u : V, Φ (u, q.1)) ≤ (q.2 : EReal)} := by
  rintro ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using h₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab
    subst hab
    simpa using h₁
  have h_eps : ∀ ε : ℝ, 0 < ε →
      (⨅ u : V, Φ (u, a • p₁ + b • p₂)) ≤ ((a * t₁ + b * t₂ + ε : ℝ) : EReal) := by
    intro ε hε
    have h₁_lt : (⨅ u : V, Φ (u, p₁)) < ((t₁ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt h₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
    have h₂_lt : (⨅ u : V, Φ (u, p₂)) < ((t₂ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt h₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨u₁, hu₁⟩ := iInf_lt_iff.mp h₁_lt
    obtain ⟨u₂, hu₂⟩ := iInf_lt_iff.mp h₂_lt
    have hm₁ : ((u₁, p₁), t₁ + ε) ∈ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)} := hu₁.le
    have hm₂ : ((u₂, p₂), t₂ + ε) ∈ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)} := hu₂.le
    have hcomb := hconv hm₁ hm₂ ha_pos.le hb_pos.le hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have h_lin : a * (t₁ + ε) + b * (t₂ + ε) = a * t₁ + b * t₂ + ε := by
      calc
        a * (t₁ + ε) + b * (t₂ + ε) = a * t₁ + b * t₂ + (a + b) * ε := by ring
        _ = a * t₁ + b * t₂ + ε := by rw [hab, one_mul]
    rw [h_lin] at hcomb
    exact (iInf_le (fun u : V => Φ (u, a • p₁ + b • p₂)) (a • u₁ + b • u₂)).trans hcomb
  by_contra! h_gt
  induction h_val : (⨅ u : V, Φ (u, a • p₁ + b • p₂)) using EReal.rec with
  | bot =>
    rw [h_val] at h_gt
    exact not_lt_bot h_gt
  | coe s =>
    rw [h_val, EReal.coe_lt_coe_iff] at h_gt
    have h_step := h_eps ((s - (a * t₁ + b * t₂)) / 2) (by linarith)
    rw [h_val, EReal.coe_le_coe_iff] at h_step
    linarith
  | top =>
    have h_step := h_eps 1 zero_lt_one
    rw [h_val] at h_step
    exact not_le_of_gt (EReal.coe_lt_top _) h_step

/-- If `Φ ∈ Γ₀(V × Y)`, `𝒫` is normal, and `𝒫*` has a solution, then `𝒫` is stable
(Ekeland and Témam 1999, Chapter III, Proposition 2.2, pp. 51–52). -/
private theorem primal_stable_of_normal_and_dual_solvable {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hh_bot : (⨅ u : V, Φ (u, 0)) ≠ ⊥)
    (hh_top : (⨅ u : V, Φ (u, 0)) ≠ ⊤)
    (hh_lsc : LowerSemicontinuousAt (fun p : Y => ⨅ u : V, Φ (u, p)) 0)
    (hdual_sol : ∃ pstarbar : StrongDual ℝ Y,
      -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) =
        -(⨅ pstar : StrongDual ℝ Y, conjugate Φ ((0 : StrongDual ℝ V).coprod pstar))) :
    (subdifferential (fun p : Y => ⨅ u : V, Φ (u, p)) 0).Nonempty := by
  let h : Y → EReal := fun p => ⨅ u : V, Φ (u, p)
  let k0 : EReal := ⨅ pstar : StrongDual ℝ Y, conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)
  let r : ℝ := (h 0).toReal
  have hr : (r : EReal) = h 0 := EReal.coe_toReal hh_top hh_bot
  let E_h : Set (Y × ℝ) := {q : Y × ℝ | h q.1 ≤ (q.2 : EReal)}
  have hE_conv : Convex ℝ E_h :=
    convex_real_epigraph_inf_fst ((convexOn_iff_convex_real_epigraph Φ hΦ).mp hΦc)
  have h0r_mem : ((0 : Y), r) ∈ closure E_h :=
    subset_closure (by simp [E_h, ← hr])
  have h_eps_duality : ∀ ε : ℝ, 0 < ε → ((r - ε : ℝ) : EReal) ≤ -k0 := by
    intro ε hε
    have h_not_cl : ((0 : Y), r - ε) ∉ closure E_h := by
      rw [mem_closure_iff_nhds]
      push Not
      have h_lt : ((r - ε / 2 : ℝ) : EReal) < h 0 := by
        rw [← hr, EReal.coe_lt_coe_iff]
        linarith
      have hU : {p : Y | ((r - ε / 2 : ℝ) : EReal) < h p} ∈ 𝓝 (0 : Y) :=
        hh_lsc ((r - ε / 2 : ℝ) : EReal) h_lt
      have hV : Set.Iio (r - ε / 2) ∈ 𝓝 (r - ε) := Iio_mem_nhds (by linarith)
      refine ⟨{p : Y | ((r - ε / 2 : ℝ) : EReal) < h p} ×ˢ Set.Iio (r - ε / 2),
        prod_mem_nhds hU hV, ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨p, t⟩ ⟨⟨hpU, htV⟩, hpE⟩
      simp only [mem_ofPred_eq, mem_Iio, E_h] at hpU htV hpE
      exact not_lt_of_ge (hpE.trans (EReal.coe_le_coe_iff.mpr htV.le)) hpU
    obtain ⟨L, u, hL_below, hL_above⟩ :=
      geometric_hahn_banach_point_closed hE_conv.closure isClosed_closure h_not_cl
    let ψ : StrongDual ℝ Y := L.comp (ContinuousLinearMap.inl ℝ Y ℝ)
    let α : ℝ := L (0, 1)
    have hL_decomp : ∀ (p : Y) (t : ℝ), L (p, t) = ψ p + α * t := by
      intro p t
      have h_eq : ((p, t) : Y × ℝ) = (p, 0) + t • (0, 1) := by ext <;> simp
      rw [h_eq, map_add, map_smul, smul_eq_mul]
      change ψ p + t * α = ψ p + α * t
      ring
    have hL_0r := hL_above (0, r) h0r_mem
    rw [hL_decomp, map_zero, zero_add] at hL_below hL_0r
    have hα_eps : 0 < α * ε := by linarith
    have hα : 0 < α := by nlinarith
    have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
    let pstar : StrongDual ℝ Y := (-α⁻¹) • ψ
    let c : ℝ := α⁻¹ * u
    have h_rc : r - ε < c := by
      have hm := mul_lt_mul_of_pos_left hL_below hα_inv
      have h_lhs : α⁻¹ * (α * (r - ε)) = r - ε := by
        rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      rw [h_lhs] at hm
      exact hm
    have h_conj_le : conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) ≤ ((-c : ℝ) : EReal) := by
      rw [conjugate]
      refine iSup_le ?_
      rintro ⟨v, p⟩
      have h_app : ((0 : StrongDual ℝ V).coprod pstar) (v, p) = pstar p := by
        change (0 : StrongDual ℝ V) v + pstar p = pstar p
        simp
      rw [h_app]
      rcases eq_or_ne (Φ (v, p)) ⊤ with htop | hntop
      · rw [htop, EReal.sub_top]
        exact bot_le
      · lift Φ (v, p) to ℝ using ⟨hntop, hΦ.1 (v, p)⟩ with s hs
        have hp_mem : (p, s) ∈ closure E_h := by
          refine subset_closure ?_
          simp only [E_h, mem_ofPred_eq]
          exact (iInf_le (fun w : V => Φ (w, p)) v).trans (by simp [hs])
        have h_ab := hL_above (p, s) hp_mem
        rw [hL_decomp] at h_ab
        have hm := mul_lt_mul_of_pos_left h_ab hα_inv
        have h_rhs : α⁻¹ * (ψ p + α * s) = α⁻¹ * ψ p + s := by
          calc
            α⁻¹ * (ψ p + α * s) = α⁻¹ * ψ p + (α⁻¹ * α) * s := by ring
            _ = α⁻¹ * ψ p + s := by rw [inv_mul_cancel₀ hα.ne', one_mul]
        rw [h_rhs] at hm
        have h_ps : pstar p - s ≤ -c := by
          simp only [pstar, c, smul_apply, smul_eq_mul]
          linarith
        exact (EReal.coe_sub (pstar p) s) ▸ EReal.coe_le_coe_iff.mpr h_ps
    have hk0_le : k0 ≤ ((-c : ℝ) : EReal) :=
      (iInf_le (fun qstar : StrongDual ℝ Y =>
        conjugate Φ ((0 : StrongDual ℝ V).coprod qstar)) pstar).trans h_conj_le
    have hc_le : (c : EReal) ≤ -k0 := by
      simpa [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr hk0_le
    exact (EReal.coe_le_coe_iff.mpr h_rc.le).trans hc_le
  have hk0_val : -k0 = (r : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [show -k0 = ⨆ pstar : StrongDual ℝ Y,
        -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) from
          ereal_neg_iInf (fun pstar => conjugate Φ ((0 : StrongDual ℝ V).coprod pstar))]
      refine iSup_le fun pstar => ?_
      rw [hr]
      exact le_iInf fun u => neg_conjugate_zero_coprod_le Φ u pstar
    · by_contra! h_lt
      induction h_nk : (-k0) using EReal.rec with
      | bot =>
        have h1 := h_eps_duality 1 zero_lt_one
        rw [h_nk] at h1
        exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
      | coe s =>
        rw [h_nk, EReal.coe_lt_coe_iff] at h_lt
        have h1 := h_eps_duality ((r - s) / 2) (by linarith)
        rw [h_nk, EReal.coe_le_coe_iff] at h1
        linarith
      | top =>
        rw [h_nk] at h_lt
        exact not_top_lt h_lt
  obtain ⟨pstarbar, hpstarbar⟩ := hdual_sol
  have h_pstar_conj :
      conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) = ((-r : ℝ) : EReal) := by
    have h1 : -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) = (r : EReal) :=
      hpstarbar.trans hk0_val
    simpa [EReal.coe_neg] using congrArg Neg.neg h1
  refine ⟨pstarbar, hh_bot, hh_top, fun p => ?_⟩
  change h 0 + (pstarbar (p - 0) : EReal) ≤ h p
  rw [← hr, sub_zero, ← EReal.coe_add]
  refine le_iInf fun v => ?_
  rcases eq_or_ne (Φ (v, p)) ⊤ with htop | hntop
  · rw [htop]
    exact le_top
  · lift Φ (v, p) to ℝ using ⟨hntop, hΦ.1 (v, p)⟩ with s hs
    have h_le :
        (((0 : StrongDual ℝ V).coprod pstarbar) (v, p) : EReal) - (s : EReal) ≤
          ((-r : ℝ) : EReal) := by
      rw [← h_pstar_conj, hs]
      exact le_iSup
        (fun z : V × Y => (((0 : StrongDual ℝ V).coprod pstarbar) z : EReal) - Φ z) (v, p)
    have h_app : ((0 : StrongDual ℝ V).coprod pstarbar) (v, p) = pstarbar p := by
      change (0 : StrongDual ℝ V) v + pstarbar p = pstarbar p
      simp
    rw [h_app, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h_le
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-! ### Corollary III.2.1: Normality with Solvability vs. Stability -/

/-- **Equivalence of Normality with Solvability and Stability**
(`Duality-Normal-Solvable-Iff-Stable`, Ekeland and Témam 1999, Chapter III, Section 2,
Corollary 2.1, p. 52): for a proper convex lower semicontinuous perturbation function
`Φ : V × Y → EReal` (`Φ ∈ Γ₀(V × Y)`), with primal value function `h(p) = ⨅ u, Φ(u, p)` and dual
perturbation value function `k(u*) = ⨅ p*, Φ*(u*, p*)` (so `sup 𝒫* = -k(0)`), the following three
conditions are equivalent:
(i) `𝒫` and `𝒫*` are normal (finite at `0` and lower semicontinuous at `0` in the `Y` and
weak-star `σ(V*, V)` topologies) and both admit solutions;
(ii) `𝒫` and `𝒫*` are stable (`∂h(0)` is nonempty in `Y*` and `∂k(0)` meets `V` via the canonical
pairing `inclusionInDoubleDual`);
(iii) `𝒫` is stable and admits a solution. -/
theorem normal_solvable_iff_stable {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ) :
    let h : Y → EReal := fun p => ⨅ u : V, Φ (u, p)
    let k : StrongDual ℝ V → EReal :=
      fun ustar => ⨅ pstar : StrongDual ℝ Y, conjugate Φ (ustar.coprod pstar)
    let P_normal : Prop := h 0 ≠ ⊥ ∧ h 0 ≠ ⊤ ∧ LowerSemicontinuousAt h 0
    let Pstar_normal : Prop :=
      k 0 ≠ ⊥ ∧ k 0 ≠ ⊤ ∧ LowerSemicontinuousAt (fun w : WeakDual ℝ V => k w.toStrongDual) 0
    let P_solvable : Prop := ∃ ubar : V, Φ (ubar, 0) = h 0
    let Pstar_solvable : Prop :=
      ∃ pstarbar : StrongDual ℝ Y,
        -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) = -k 0
    let P_stable : Prop := (subdifferential h 0).Nonempty
    let Pstar_stable : Prop :=
      ∃ u : V, NormedSpace.inclusionInDoubleDual ℝ V u ∈ subdifferential k 0
    ((P_normal ∧ Pstar_normal ∧ P_solvable ∧ Pstar_solvable) ↔ (P_stable ∧ Pstar_stable)) ∧
      ((P_stable ∧ Pstar_stable) ↔ (P_stable ∧ P_solvable)) := by
  intro h k P_normal Pstar_normal P_solvable Pstar_solvable P_stable Pstar_stable
  have h_ii_iff_iii : (P_stable ∧ Pstar_stable) ↔ (P_stable ∧ P_solvable) := by
    constructor
    · rintro ⟨⟨pstarbar, hp⟩, ⟨ubar, hubar⟩⟩
      obtain ⟨-, -, -, -, -, -, -, hh0_eq_nk0⟩ := primal_subgrad_zero_imp Φ hΦ hp
      have hubar_val :=
        ((mem_subdifferential_dual_value_iff Φ hΦ hΦc hΦl ubar).mp hubar).2.2
      exact ⟨⟨pstarbar, hp⟩, ⟨ubar, hubar_val.trans hh0_eq_nk0.symm⟩⟩
    · rintro ⟨⟨pstarbar, hp⟩, ⟨ubar, hubar⟩⟩
      obtain ⟨-, -, -, hk_bot, hk_top, -, -, hh0_eq_nk0⟩ := primal_subgrad_zero_imp Φ hΦ hp
      refine ⟨⟨pstarbar, hp⟩, ⟨ubar, ?_⟩⟩
      exact (mem_subdifferential_dual_value_iff Φ hΦ hΦc hΦl ubar).mpr
        ⟨hk_bot, hk_top, hubar.trans hh0_eq_nk0⟩
  refine ⟨?_, h_ii_iff_iii⟩
  constructor
  · rintro ⟨⟨hh_bot, hh_top, hh_lsc⟩, -, hP_sol, hPstar_sol⟩
    have hP_st : P_stable :=
      primal_stable_of_normal_and_dual_solvable Φ hΦ hΦc hh_bot hh_top hh_lsc hPstar_sol
    exact h_ii_iff_iii.mpr ⟨hP_st, hP_sol⟩
  · rintro ⟨⟨pstarbar, hp⟩, hPstar_st⟩
    obtain ⟨hh_bot, hh_top, hh_lsc, hk_bot, hk_top, hk_lsc, hpstar_sol, -⟩ :=
      primal_subgrad_zero_imp Φ hΦ hp
    have hP_sol : P_solvable := (h_ii_iff_iii.mp ⟨⟨pstarbar, hp⟩, hPstar_st⟩).2
    exact ⟨⟨hh_bot, hh_top, hh_lsc⟩, ⟨hk_bot, hk_top, hk_lsc⟩, hP_sol, ⟨pstarbar, hpstar_sol⟩⟩

/-! ### Definition III.3.1 and Lemma III.3.1: The Lagrangian and its Convexity/Concavity -/

private theorem lagrangian_eq_iInf {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (u : V) (pstar : StrongDual ℝ Y) :
    lagrangian Φ u pstar = ⨅ p : Y, (Φ (u, p) - (pstar p : EReal)) := by
  rw [lagrangian, ereal_neg_iSup]
  congr 1 with p
  exact neg_coe_sub_ereal (pstar p) (Φ (u, p))

/-- **Concavity and Upper Semicontinuity of the Lagrangian in the Dual Variable**
(`Lagrangian-Concave-And-Upper-Semicontinuous`, Ekeland and Témam 1999, Chapter III, Section 3,
Lemma 3.1, first part, p. 55): for any perturbation function `Φ : V × Y → EReal` and any `u : V`,
the map `p* ↦ L(u, p*)` is concave (meaning `-L(u, ·)` has convex real epigraph, Footnote 1, p. 55)
and upper semicontinuous in both the dual norm topology on `StrongDual ℝ Y` and the weak-star
topology on `WeakDual ℝ Y`. -/
theorem lagrangian_concave_and_upperSemicontinuous {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (u : V) :
    Convex ℝ {q : StrongDual ℝ Y × ℝ | -lagrangian Φ u q.1 ≤ (q.2 : EReal)} ∧
      UpperSemicontinuous (lagrangian Φ u) ∧
      UpperSemicontinuous (fun w : WeakDual ℝ Y => lagrangian Φ u w.toStrongDual) := by
  have h_epi_conv : Convex ℝ {q : StrongDual ℝ Y × ℝ | -lagrangian Φ u q.1 ≤ (q.2 : EReal)} := by
    have h_inter :
        {q : StrongDual ℝ Y × ℝ | -lagrangian Φ u q.1 ≤ (q.2 : EReal)} =
          ⋂ p : Y, {q : StrongDual ℝ Y × ℝ | (q.1 p : EReal) - Φ (u, p) ≤ (q.2 : EReal)} := by
      ext ⟨pstar, t⟩
      simp [lagrangian, neg_neg, iSup_le_iff]
    rw [h_inter]
    refine convex_iInter fun p => ?_
    induction hval : Φ (u, p) using EReal.rec with
    | top =>
      have h_univ :
          {q : StrongDual ℝ Y × ℝ | (q.1 p : EReal) - (⊤ : EReal) ≤ (q.2 : EReal)} = univ := by
        ext ⟨pstar, t⟩
        simp
      rw [h_univ]
      exact convex_univ
    | bot =>
      have h_empty :
          {q : StrongDual ℝ Y × ℝ | (q.1 p : EReal) - (⊥ : EReal) ≤ (q.2 : EReal)} = ∅ := by
        ext ⟨pstar, t⟩
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        change ¬ ((pstar p : EReal) + ⊤ ≤ (t : EReal))
        rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact not_le_of_gt (EReal.coe_lt_top _)
      rw [h_empty]
      exact convex_empty
    | coe s =>
      rintro ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ a b ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, add_apply, smul_apply] at h₁ h₂ ⊢
      have h_lin : a * (p₁ p - s) + b * (p₂ p - s) = a * p₁ p + b * p₂ p - (a + b) * s := by ring
      rw [hab, one_mul] at h_lin
      nlinarith
  have h_usc_weak :
      UpperSemicontinuous (fun w : WeakDual ℝ Y => lagrangian Φ u w.toStrongDual) := by
    have h_eq : (fun w : WeakDual ℝ Y => lagrangian Φ u w.toStrongDual) =
        fun w => ⨅ p : Y, (Φ (u, p) - (w p : EReal)) := by
      ext w
      exact lagrangian_eq_iInf Φ u w.toStrongDual
    rw [h_eq]
    refine upperSemicontinuous_iInf fun p => ?_
    induction hval : Φ (u, p) using EReal.rec with
    | bot =>
      have h_const : (fun w : WeakDual ℝ Y => (⊥ : EReal) - (w p : EReal)) = fun _ => ⊥ := by
        ext w
        exact EReal.bot_add (-(w p : EReal))
      rw [h_const]
      exact upperSemicontinuous_const
    | top =>
      have h_const : (fun w : WeakDual ℝ Y => (⊤ : EReal) - (w p : EReal)) = fun _ => ⊤ := by
        ext w
        exact top_sub_coe_ereal (w p)
      rw [h_const]
      exact upperSemicontinuous_const
    | coe s =>
      have h_coe : (fun w : WeakDual ℝ Y => (s : EReal) - (w p : EReal)) =
          fun w => ((s - w p : ℝ) : EReal) := by
        ext w
        exact (EReal.coe_sub s (w p)).symm
      rw [h_coe]
      exact (EReal.continuous_coe_iff.mpr
        (continuous_const.sub (WeakDual.eval_continuous p))).upperSemicontinuous
  have h_usc_norm : UpperSemicontinuous (lagrangian Φ u) :=
    h_usc_weak.comp NormedSpace.Dual.toWeakDual_continuous
  exact ⟨h_epi_conv, h_usc_norm, h_usc_weak⟩

/-- **Convexity of the Lagrangian in the Primal Variable** (`Lagrangian-Convex-First`,
Ekeland and Témam 1999, Chapter III, Section 3, Lemma 3.1, second part, p. 55): if
`Φ : V × Y → EReal` is convex (in the extended-real sense that its epigraph in `(V × Y) × ℝ` is
convex), then for every `p* : StrongDual ℝ Y`, the map `u ↦ L(u, p*)` has convex real epigraph in
`V × ℝ`. -/
theorem lagrangian_convex_fst {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal)
    (hΦc : Convex ℝ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)})
    (pstar : StrongDual ℝ Y) :
    Convex ℝ {q : V × ℝ | lagrangian Φ q.1 pstar ≤ (q.2 : EReal)} := by
  let ψ : V × Y → EReal := fun z => Φ z - (pstar z.2 : EReal)
  have hψ_conv : Convex ℝ {z : (V × Y) × ℝ | ψ z.1 ≤ (z.2 : EReal)} := by
    rintro ⟨⟨u₁, p₁⟩, t₁⟩ h₁ ⟨⟨u₂, p₂⟩, t₂⟩ h₂ a b ha hb hab
    simp only [ψ, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have h₁_epi : ((u₁, p₁), t₁ + pstar p₁) ∈ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)} := by
      simp only [mem_ofPred_eq]
      induction hval : Φ (u₁, p₁) using EReal.rec with
      | bot => exact bot_le
      | coe s =>
        rw [hval, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h₁
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      | top =>
        rw [hval, top_sub_coe_ereal] at h₁
        exact (not_le_of_gt (EReal.coe_lt_top _) h₁).elim
    have h₂_epi : ((u₂, p₂), t₂ + pstar p₂) ∈ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)} := by
      simp only [mem_ofPred_eq]
      induction hval : Φ (u₂, p₂) using EReal.rec with
      | bot => exact bot_le
      | coe s =>
        rw [hval, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h₂
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      | top =>
        rw [hval, top_sub_coe_ereal] at h₂
        exact (not_le_of_gt (EReal.coe_lt_top _) h₂).elim
    have hcomb := hΦc h₁_epi h₂_epi ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have h_pstar : pstar (a • p₁ + b • p₂) = a * pstar p₁ + b * pstar p₂ := by
      simp [map_add, map_smul, smul_eq_mul]
    induction hval : Φ (a • u₁ + b • u₂, a • p₁ + b • p₂) using EReal.rec with
    | bot => exact bot_le
    | coe s =>
      rw [hval, EReal.coe_le_coe_iff] at hcomb
      rw [h_pstar, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    | top =>
      rw [hval] at hcomb
      exact (not_le_of_gt (EReal.coe_lt_top _) hcomb).elim
  let ψ_swap : Y × V → EReal := fun z => ψ (z.2, z.1)
  have hψ_swap_conv : Convex ℝ {z : (Y × V) × ℝ | ψ_swap z.1 ≤ (z.2 : EReal)} := by
    rintro ⟨⟨p₁, u₁⟩, t₁⟩ h₁ ⟨⟨p₂, u₂⟩, t₂⟩ h₂ a b ha hb hab
    exact hψ_conv (x := ((u₁, p₁), t₁)) h₁ (y := ((u₂, p₂), t₂)) h₂ ha hb hab
  have h_inf := convex_real_epigraph_inf_fst hψ_swap_conv
  have h_eq : {q : V × ℝ | (⨅ p : Y, ψ_swap (p, q.1)) ≤ (q.2 : EReal)} =
      {q : V × ℝ | lagrangian Φ q.1 pstar ≤ (q.2 : EReal)} := by
    ext ⟨u, t⟩
    simp [ψ_swap, ψ, lagrangian_eq_iInf]
  rwa [h_eq] at h_inf

/-! ### Propositions III.3.1 and III.3.2: Saddle-Point Characterizations -/

/-- Equation (3.9) of Ekeland and Témam (p. 55): `⨅ u, L(u, p*) = -Φ*(0, p*)`. -/
private theorem iInf_lagrangian_fst {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (pstar : StrongDual ℝ Y) :
    (⨅ u : V, lagrangian Φ u pstar) =
      -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) := by
  calc
    (⨅ u : V, lagrangian Φ u pstar) =
        -(⨆ u : V, ⨆ p : Y, ((pstar p : EReal) - Φ (u, p))) := by
      rw [ereal_neg_iSup]
      rfl
    _ = -(⨆ z : V × Y, ((((0 : StrongDual ℝ V).coprod pstar) z : EReal) - Φ z)) := by
      congr 1
      rw [iSup_prod]
      congr 1 with u
      congr 1 with p
      have h_app : ((0 : StrongDual ℝ V).coprod pstar) (u, p) = pstar p := by
        change (0 : StrongDual ℝ V) u + pstar p = pstar p
        simp
      rw [h_app]
    _ = -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) := rfl

/-- Equation (3.11) of Ekeland and Témam (p. 56): for `Φ ∈ Γ₀(V × Y)`,
`⨆ p*, L(u, p*) = Φ(u, 0)`. -/
private theorem iSup_lagrangian_snd {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ) (u : V) :
    (⨆ pstar : StrongDual ℝ Y, lagrangian Φ u pstar) = Φ (u, 0) := by
  by_cases h_all_top : ∀ p : Y, Φ (u, p) = ⊤
  · rw [h_all_top 0, eq_top_iff]
    refine le_iSup_of_le (0 : StrongDual ℝ Y) ?_
    rw [lagrangian_eq_iInf]
    refine le_iInf fun p => ?_
    rw [h_all_top p]
    simp
  · push Not at h_all_top
    obtain ⟨p₀, hp₀⟩ := h_all_top
    let g : Y → EReal := fun p => Φ (u, p)
    have hg_prop : IsProper g := ⟨fun p => hΦ.1 (u, p), ⟨p₀, hp₀⟩⟩
    have hg_epi : Convex ℝ {q : Y × ℝ | g q.1 ≤ (q.2 : EReal)} := by
      have hΦ_epi := (convexOn_iff_convex_real_epigraph Φ hΦ).mp hΦc
      rintro ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ a b ha hb hab
      have hm₁ : ((u, p₁), t₁) ∈ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)} := h₁
      have hm₂ : ((u, p₂), t₂) ∈ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)} := h₂
      have hcomb := hΦ_epi hm₁ hm₂ ha hb hab
      have hu : a • u + b • u = u := by rw [← add_smul, hab, one_smul]
      simpa [g, Prod.smul_mk, Prod.mk_add_mk, hu] using hcomb
    have hg_conv : ConvexOn ℝ {p | g p < ⊤} (fun p => (g p).toReal) :=
      (convexOn_iff_convex_real_epigraph g hg_prop).mpr hg_epi
    have hg_lsc : LowerSemicontinuous g :=
      hΦl.comp (continuous_const.prodMk continuous_id)
    have h_fm := fenchel_moreau g hg_prop hg_conv hg_lsc 0
    rw [show Φ (u, 0) = g 0 from rfl, ← h_fm, conjugate]
    congr 1 with pstar
    have h_eval : NormedSpace.inclusionInDoubleDual ℝ Y 0 pstar = 0 := by
      change pstar 0 = 0
      simp
    rw [h_eval, EReal.coe_zero, zero_sub]
    rfl

/-- **Saddle-Point Characterization of Primal-Dual Optimality**
(`Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal`, Ekeland and Témam 1999, Chapter III, Section 3,
Proposition 3.1, p. 57): for `Φ ∈ Γ₀(V × Y)`, a pair `(ubar, pstarbar) ∈ V × StrongDual ℝ Y` is a
global saddle point of `lagrangian Φ` on `V × StrongDual ℝ Y` if and only if `ubar` solves the
primal problem `𝒫`, `pstarbar` solves the dual problem `𝒫*`, and `inf 𝒫 = sup 𝒫*`. -/
theorem isSaddlePointOn_lagrangian_iff {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ)
    (ubar : V) (pstarbar : StrongDual ℝ Y) :
    IsSaddlePointOn Set.univ Set.univ (lagrangian Φ) ubar pstarbar ↔
      Φ (ubar, 0) = (⨅ u : V, Φ (u, 0)) ∧
        -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) =
          (⨆ pstar : StrongDual ℝ Y, -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)) ∧
        (⨅ u : V, Φ (u, 0)) =
          (⨆ pstar : StrongDual ℝ Y, -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)) := by
  rw [isSaddlePointOn_iff_primal_dual_optimal (lagrangian Φ) (mem_univ ubar) (mem_univ pstarbar)]
  simp only [iSup_univ, iInf_univ, iSup_lagrangian_snd Φ hΦ hΦc hΦl, iInf_lagrangian_fst Φ]

/-- **Primal Optimality via Saddle Points under Stability**
(`Lagrangian-Primal-Optimal-Iff-Saddle-Point`, Ekeland and Témam 1999, Chapter III, Section 3,
Proposition 3.2, pp. 57–58): if `Φ ∈ Γ₀(V × Y)` and the primal problem `𝒫` is stable
(`∂h(0)` is nonempty for `h(p) = ⨅ u, Φ(u, p)`), then `ubar ∈ V` solves `𝒫` if and only if there
exists `pstarbar ∈ StrongDual ℝ Y` such that `(ubar, pstarbar)` is a global saddle point of
`lagrangian Φ`. -/
theorem primal_optimal_iff_exists_saddlePoint_of_stable {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ)
    (h_stable : (subdifferential (fun p : Y => ⨅ u : V, Φ (u, p)) 0).Nonempty)
    (ubar : V) :
    Φ (ubar, 0) = (⨅ u : V, Φ (u, 0)) ↔
      ∃ pstarbar : StrongDual ℝ Y,
        IsSaddlePointOn Set.univ Set.univ (lagrangian Φ) ubar pstarbar := by
  constructor
  · intro hubar
    obtain ⟨pstarbar, hp⟩ := h_stable
    obtain ⟨-, -, -, -, -, -, hpstar_sol, hh0_eq_nk0⟩ := primal_subgrad_zero_imp Φ hΦ hp
    have hnk0 :
        -(⨅ pstar : StrongDual ℝ Y, conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)) =
          ⨆ pstar : StrongDual ℝ Y, -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) :=
      ereal_neg_iInf (fun pstar => conjugate Φ ((0 : StrongDual ℝ V).coprod pstar))
    refine ⟨pstarbar, (isSaddlePointOn_lagrangian_iff Φ hΦ hΦc hΦl ubar pstarbar).mpr ?_⟩
    exact ⟨hubar, hpstar_sol.trans hnk0, hh0_eq_nk0.trans hnk0⟩
  · rintro ⟨pstarbar, hsaddle⟩
    exact ((isSaddlePointOn_lagrangian_iff Φ hΦ hΦc hΦl ubar pstarbar).mp hsaddle).1

end AnalysisBase.Convex
