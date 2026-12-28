/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Epigraph bridges and separation

This module relates finite-domain convexity and lower semicontinuity of proper extended-real
functions to their epigraphs with real heights. It also gives continuity from local domination,
quantitative separation from a disjoint ball, and the support-halfspace representation of a
closed convex set. The proofs use Mathlib's epigraph, local boundedness, and Hahn–Banach APIs.
-/

namespace AnalysisBase.Convex

/-- Finite-domain convexity of a proper extended-real function is equivalent to convexity of
its epigraph with real heights. -/
theorem convexOn_iff_convex_real_epigraph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal) ↔
      Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} := by
  rw [convexOn_iff_convex_epigraph]
  have hepi : {p : E × ℝ | p.1 ∈ {x | f x < ⊤} ∧ (f p.1).toReal ≤ p.2} =
      {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} := by
    ext z
    constructor
    · rintro ⟨hz, ht⟩
      have h := EReal.coe_le_coe_iff.mpr ht
      rwa [EReal.coe_toReal hz.ne (hf.1 z.1)] at h
    · intro hz
      have hfin : f z.1 < ⊤ := hz.trans_lt (EReal.coe_lt_top z.2)
      refine ⟨hfin, ?_⟩
      have h := EReal.toReal_le_toReal hz (hf.1 z.1) (EReal.coe_ne_top z.2)
      simpa using h
  rw [hepi]

/-- Lower semicontinuity of a proper function is equivalent to closedness of its epigraph
with real heights. -/
theorem lowerSemicontinuous_iff_closed_real_epigraph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    LowerSemicontinuous f ↔ IsClosed {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} := by
  constructor
  · intro h
    exact h.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  · intro h
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y using EReal.rec with
    | bot =>
      have hempty : f ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by
        ext x
        simp [hf.1 x]
      rw [hempty]
      exact isClosed_empty
    | coe r =>
      exact h.preimage (continuous_id.prodMk (continuous_const : Continuous fun _ : E => r))
    | top =>
      simp

/-- A linear functional dominated by a function bounded above near zero is continuous. -/
theorem continuous_of_dominated_local_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) (G : E →ₗ[ℝ] ℝ) (hG : ∀ x, G x ≤ p x)
    (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hb : ∀ x ∈ Metric.ball (0 : E) r, p x ≤ K) :
    Continuous G := by
  apply G.toAddMonoidHom.continuous_of_isBounded_nhds_zero (Metric.ball_mem_nhds _ hr)
  refine (Metric.isBounded_Icc (-K) K).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxneg : -x ∈ Metric.ball (0 : E) r := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx
  have hneg : -G x ≤ K := by simpa using (hG (-x)).trans (hb (-x) hxneg)
  exact ⟨neg_le.mp hneg, (hG x).trans (hb x hx)⟩

/-- A nonempty closed convex set disjoint from a positive-radius ball admits a nonzero
separator with gap at least the radius times its operator norm. -/
theorem quantitative_strict_separation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C)
    (x : E) (r : ℝ) (hr : 0 < r) (hdis : Disjoint (Metric.ball x r) C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧
      (⨆ y ∈ C, (p y : EReal)) + ((r * ‖p‖ : ℝ) : EReal) ≤ (p x : EReal) := by
  -- The disjoint ball supplies the gap without using closedness of the other set.
  obtain ⟨L, u, hball, hsep⟩ :=
    geometric_hahn_banach_open (convex_ball x r) Metric.isOpen_ball hcv hdis
  have hL : L ≠ 0 := by
    intro hzero
    obtain ⟨y, hy⟩ := hC
    have hx := hball x (Metric.mem_ball_self hr)
    have hy := hsep y hy
    simp only [hzero, zero_apply] at hx hy
    linarith
  have hgap : r * ‖L‖ ≤ u - L x := by
    by_contra! hgap
    have hdiv : (u - L x) / r < ‖L‖ :=
      (div_lt_iff₀ hr).mpr (by nlinarith)
    obtain ⟨v, hv, hvL⟩ := L.exists_lt_apply_of_lt_opNorm hdiv
    have hrv : ‖r • v‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    have hpos := hball (x + r • v) (by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hrv)
    have hneg := hball (x - r • v) (by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hrv)
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at hpos hneg
    have hbound : r * ‖L v‖ ≤ u - L x := by
      rw [Real.norm_eq_abs]
      rcases le_total 0 (L v) with hvpos | hvneg
      · rw [abs_of_nonneg hvpos]
        linarith
      · rw [abs_of_nonpos hvneg]
        linarith
    have hlt := (div_lt_iff₀ hr).mp hvL
    nlinarith
  refine ⟨-L, neg_ne_zero.mpr hL, ?_⟩
  have hsup : (⨆ y ∈ C, ((-L) y : EReal)) ≤ (-u : ℝ) := by
    refine iSup_le fun y => iSup_le fun hy => ?_
    exact EReal.coe_le_coe_iff.mpr (by simpa using neg_le_neg (hsep y hy))
  calc
    (⨆ y ∈ C, ((-L) y : EReal)) + ((r * ‖-L‖ : ℝ) : EReal) ≤
        ((-u : ℝ) : EReal) + ((r * ‖-L‖ : ℝ) : EReal) := add_le_add hsup le_rfl
    _ ≤ ((-L) x : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [norm_neg, neg_apply]
      linarith

/-- A nonempty closed convex set is the intersection of the halfspaces bounded by its
extended-real support suprema. -/
theorem closed_convex_eq_support_halfspaces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) :
    C = ⋂ p : StrongDual ℝ E, {x | (p x : EReal) ≤ ⨆ y ∈ C, (p y : EReal)} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hx p
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · intro hx
    by_contra hnot
    obtain ⟨p, u, hbelow, habove⟩ := geometric_hahn_banach_closed_point hcv hcl hnot
    have hsup : (⨆ y ∈ C, (p y : EReal)) ≤ (u : EReal) :=
      iSup_le fun y => iSup_le fun hy => EReal.coe_le_coe_iff.mpr (hbelow y hy).le
    exact (not_le_of_gt habove) (EReal.coe_le_coe_iff.mp ((hx p).trans hsup))

end AnalysisBase.Convex
