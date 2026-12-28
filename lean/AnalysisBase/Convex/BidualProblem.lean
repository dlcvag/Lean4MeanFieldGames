/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Convex.Subgradients

/-!
# The Bidual Problem and Weak Solutions

This module formalizes Chapter III, Section 6.1 (pp. 69–71) of I. Ekeland and R. Témam,
*Convex Analysis and Variational Problems* (Classics in Applied Mathematics 28, SIAM, 1999),
on the bidual problem `𝒫**` and weak solutions of a minimization problem `𝒫`:

* `AnalysisBase.Convex.bidual_duality_chain`: inequality chain `(6.3)` (p. 70),
  `-∞ ≤ sup 𝒫* ≤ inf 𝒫** ≤ inf 𝒫 ≤ +∞`.
* `AnalysisBase.Convex.bidual_strong_duality_of_continuous`: equalities `(6.5)` (p. 70),
  `inf 𝒫 = inf 𝒫** = sup 𝒫*` under the continuity qualification `(2.7)` (p. 52).
* `AnalysisBase.Convex.bidual_weak_solutions_of_coercive`: Proposition III.6.1 (pp. 70–71),
  existence of weak solutions (minimizers of `𝒫**`) and weak-star cluster points of minimizing
  sequences under `(2.7)` and coercivity `(6.6)`.

No new public definitions are introduced: `(u**, 0) ∈ V** × Y**` is represented inside
`StrongDual ℝ (StrongDual ℝ (V × Y))` as `u**.comp ((compL ℝ V (V × Y) ℝ).flip (inl ℝ V Y))`,
and `(0, p*) ∈ V* × Y*` is represented as `(0 : StrongDual ℝ V).coprod pstar`.
-/

open Filter Set Topology

namespace AnalysisBase.Convex

/-! ### Private helpers for the perturbation value function and weak-star l.s.c. -/

/-- The canonical embedding `V** → (V × Y)**` sending `u**` to `ψ ↦ u**(ψ ∘ inl)` maps
`inclusionInDoubleDual ℝ V u` to `inclusionInDoubleDual ℝ (V × Y) (u, 0)`. -/
private lemma embed_inclusionInDoubleDual {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : V) :
    (NormedSpace.inclusionInDoubleDual ℝ V u).comp
        ((ContinuousLinearMap.compL ℝ V (V × Y) ℝ).flip (ContinuousLinearMap.inl ℝ V Y)) =
      NormedSpace.inclusionInDoubleDual ℝ (V × Y) (u, 0) := by
  ext ψ
  rfl

/-- Evaluating `embed u**` at `(0, p*)` yields `0`. -/
private lemma embed_apply_zero_coprod {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ustarstar : StrongDual ℝ (StrongDual ℝ V)) (pstar : StrongDual ℝ Y) :
    (ustarstar.comp
        ((ContinuousLinearMap.compL ℝ V (V × Y) ℝ).flip (ContinuousLinearMap.inl ℝ V Y)))
      ((0 : StrongDual ℝ V).coprod pstar) = 0 := by
  have hcomp :
      ((0 : StrongDual ℝ V).coprod pstar).comp (ContinuousLinearMap.inl ℝ V Y) = 0 := by
    ext v
    change (0 : StrongDual ℝ V) v + pstar 0 = 0
    simp
  change ustarstar (((0 : StrongDual ℝ V).coprod pstar).comp (ContinuousLinearMap.inl ℝ V Y)) = 0
  rw [hcomp, map_zero]

/-- For any `Φ : E → EReal`, the biconjugate at `inclusionInDoubleDual x` is at most `Φ x`. -/
private lemma biconjugate_inclusion_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → EReal) (x : E) :
    conjugate (conjugate Φ) (NormedSpace.inclusionInDoubleDual ℝ E x) ≤ Φ x := by
  refine iSup_le fun ψ => ?_
  have hle : (ψ x : EReal) - Φ x ≤ conjugate Φ ψ :=
    le_iSup (fun z : E => (ψ z : EReal) - Φ z) x
  change (ψ x : EReal) - conjugate Φ ψ ≤ Φ x
  induction hΦx : Φ x using EReal.rec with
  | bot =>
    rw [hΦx] at hle
    have htop : conjugate Φ ψ = ⊤ := by
      have : (ψ x : EReal) - (⊥ : EReal) = ⊤ := EReal.add_top_of_ne_bot (EReal.coe_ne_bot (ψ x))
      rw [this] at hle
      exact top_unique hle
    rw [htop]
    change (ψ x : EReal) + ⊥ ≤ ⊥
    rw [EReal.add_bot]
  | coe r =>
    rw [hΦx] at hle
    induction hc : conjugate Φ ψ using EReal.rec with
    | bot =>
      rw [hc, ← EReal.coe_sub] at hle
      exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)
    | coe s =>
      rw [hc, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    | top =>
      change (ψ x : EReal) + ⊥ ≤ (r : EReal)
      rw [EReal.add_bot]
      exact bot_le
  | top => exact le_top

/-- **Lemma III.2.1 (p. 50):** for convex `Φ : V × Y → EReal` never taking `⊥`, the perturbation
value function `h(p) = ⨅ u, Φ (u, p)` is convex on its effective domain (assuming `h` never takes
`⊥`). -/
private lemma perturbation_convexOn {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : V × Y → EReal} (hΦbot : ∀ z, Φ z ≠ ⊥)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hhbot : ∀ p : Y, (⨅ u : V, Φ (u, p)) ≠ ⊥) :
    let h : Y → EReal := fun p => ⨅ u : V, Φ (u, p)
    ConvexOn ℝ {p | h p < ⊤} (fun p => (h p).toReal) := by
  intro h
  have hstep : ∀ {p q : Y}, h p < ⊤ → h q < ⊤ → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ ε : ℝ, 0 < ε →
        h (a • p + b • q) ≤ (((a * (h p).toReal + b * (h q).toReal) + ε : ℝ) : EReal) := by
    intro p q hp hq a b ha hb hab ε hε
    have hp_lt : h p < (((h p).toReal + ε : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hp.ne (hhbot p)]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hq_lt : h q < (((h q).toReal + ε : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hq.ne (hhbot q)]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨u, hu⟩ := iInf_lt_iff.mp hp_lt
    obtain ⟨v, hv⟩ := iInf_lt_iff.mp hq_lt
    have hu_dom : (u, p) ∈ {z | Φ z < ⊤} := lt_trans hu (EReal.coe_lt_top _)
    have hv_dom : (v, q) ∈ {z | Φ z < ⊤} := lt_trans hv (EReal.coe_lt_top _)
    have hcomb_dom : a • (u, p) + b • (v, q) ∈ {z | Φ z < ⊤} :=
      hΦc.1 hu_dom hv_dom ha hb hab
    have hcomb_le := hΦc.2 hu_dom hv_dom ha hb hab
    simp only [smul_eq_mul] at hcomb_le
    have hu_real : (Φ (u, p)).toReal < (h p).toReal + ε := by
      rw [← EReal.coe_toReal hu_dom.ne (hΦbot _), EReal.coe_lt_coe_iff] at hu
      exact hu
    have hv_real : (Φ (v, q)).toReal < (h q).toReal + ε := by
      rw [← EReal.coe_toReal hv_dom.ne (hΦbot _), EReal.coe_lt_coe_iff] at hv
      exact hv
    have hreal : (Φ (a • (u, p) + b • (v, q))).toReal ≤
        a * (h p).toReal + b * (h q).toReal + ε := by
      nlinarith
    calc h (a • p + b • q)
        ≤ Φ (a • u + b • v, a • p + b • q) := iInf_le (fun w => Φ (w, a • p + b • q)) _
      _ = Φ (a • (u, p) + b • (v, q)) := rfl
      _ = ((Φ (a • (u, p) + b • (v, q))).toReal : EReal) :=
          (EReal.coe_toReal hcomb_dom.ne (hΦbot _)).symm
      _ ≤ (((a * (h p).toReal + b * (h q).toReal) + ε : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hreal
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    exact lt_of_le_of_lt (hstep hp hq ha hb hab 1 zero_lt_one) (EReal.coe_lt_top _)
  · intro p hp q hq a b ha hb hab
    have hcomb_lt : h (a • p + b • q) < ⊤ :=
      lt_of_le_of_lt (hstep hp hq ha hb hab 1 zero_lt_one) (EReal.coe_lt_top _)
    simp only [smul_eq_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hstep hp hq ha hb hab ε hε
    rw [← EReal.coe_toReal hcomb_lt.ne (hhbot _), EReal.coe_le_coe_iff] at h1
    exact h1

/-- If `Φ` is convex, never takes `⊥`, `h(0) ≠ ⊥`, and `h(p) ≤ M` on `Metric.ball 0 δ`,
then `h(p) ≠ ⊥` everywhere. -/
private lemma perturbation_ne_bot_of_ball_upper_bound {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : V × Y → EReal} (hΦbot : ∀ z, Φ z ≠ ⊥)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    {δ M : ℝ} (hδ : 0 < δ)
    (hball : ∀ p ∈ Metric.ball (0 : Y) δ, (⨅ u : V, Φ (u, p)) ≤ (M : EReal))
    (hh0 : (⨅ u : V, Φ (u, 0)) ≠ ⊥) :
    ∀ p : Y, (⨅ u : V, Φ (u, p)) ≠ ⊥ := by
  intro p hp_bot
  by_cases hp0 : p = 0
  · exact hh0 (hp0 ▸ hp_bot)
  have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  -- Choose `t ∈ (0, 1)` small enough so `q = -(t / (1 - t)) • p ∈ Metric.ball 0 δ`.
  let t : ℝ := (δ / 2) / (‖p‖ + δ)
  have ht_pos : 0 < t := by positivity
  have ht_lt1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  let q : Y := -(t / (1 - t)) • p
  have hq_ball : q ∈ Metric.ball (0 : Y) δ := by
    rw [mem_ball_zero_iff]
    dsimp [q]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ht_pos h1mt_pos)]
    have hmul : t / (1 - t) * ‖p‖ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1mt_pos]
      dsimp [t]
      have hden : 0 < ‖p‖ + δ := by positivity
      have h1 : 1 - δ / 2 / (‖p‖ + δ) = (‖p‖ + δ / 2) / (‖p‖ + δ) := by
        field_simp [hden.ne']; ring
      rw [h1, div_mul_eq_mul_div, mul_div_assoc', div_lt_div_iff_of_pos_right hden]
      nlinarith
    exact hmul
  have hq_le : (⨅ u : V, Φ (u, q)) < (((M + 1 : ℝ)) : EReal) :=
    lt_of_le_of_lt (hball q hq_ball) (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨v, hv⟩ := iInf_lt_iff.mp hq_le
  have hv_dom : (v, q) ∈ {z | Φ z < ⊤} := lt_trans hv (EReal.coe_lt_top _)
  have hv_real : (Φ (v, q)).toReal < M + 1 := by
    rw [← EReal.coe_toReal hv_dom.ne (hΦbot _), EReal.coe_lt_coe_iff] at hv
    exact hv
  -- For every `K : ℝ`, show `h 0 ≤ (K : EReal)`, contradicting `h 0 ≠ ⊥`.
  have hle_all : ∀ K : ℝ, (⨅ u : V, Φ (u, 0)) ≤ (K : EReal) := fun K => by
    let C : ℝ := (K - (1 - t) * (M + 1)) / t
    have hp_lt : (⨅ u : V, Φ (u, p)) < (C : EReal) := by
      rw [hp_bot]; exact EReal.bot_lt_coe C
    obtain ⟨u, hu⟩ := iInf_lt_iff.mp hp_lt
    have hu_dom : (u, p) ∈ {z | Φ z < ⊤} := lt_trans hu (EReal.coe_lt_top _)
    have hu_real : (Φ (u, p)).toReal < C := by
      rw [← EReal.coe_toReal hu_dom.ne (hΦbot _), EReal.coe_lt_coe_iff] at hu
      exact hu
    have hcomb_dom : t • (u, p) + (1 - t) • (v, q) ∈ {z | Φ z < ⊤} :=
      hΦc.1 hu_dom hv_dom ht_pos.le h1mt_pos.le (by ring)
    have hcomb_le := hΦc.2 hu_dom hv_dom ht_pos.le h1mt_pos.le (by ring)
    simp only [smul_eq_mul] at hcomb_le
    have hzero_snd : t • p + (1 - t) • q = 0 := by
      dsimp [q]
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ h1mt_pos.ne', neg_smul, add_neg_cancel]
    have hreal : (Φ (t • (u, p) + (1 - t) • (v, q))).toReal ≤ K := by
      have h1 : t * (Φ (u, p)).toReal < t * C := mul_lt_mul_of_pos_left hu_real ht_pos
      have h2 : (1 - t) * (Φ (v, q)).toReal < (1 - t) * (M + 1) :=
        mul_lt_mul_of_pos_left hv_real h1mt_pos
      have h3 : t * C = K - (1 - t) * (M + 1) := by dsimp [C]; field_simp [ht_pos.ne']
      linarith
    calc (⨅ w : V, Φ (w, 0))
        ≤ Φ (t • u + (1 - t) • v, 0) := iInf_le (fun w => Φ (w, 0)) _
      _ = Φ (t • (u, p) + (1 - t) • (v, q)) := by
          change Φ (t • u + (1 - t) • v, 0) = Φ (t • u + (1 - t) • v, t • p + (1 - t) • q)
          rw [hzero_snd]
      _ = ((Φ (t • (u, p) + (1 - t) • (v, q))).toReal : EReal) :=
          (EReal.coe_toReal hcomb_dom.ne (hΦbot _)).symm
      _ ≤ (K : EReal) := EReal.coe_le_coe_iff.mpr hreal
  have htop : (⨅ u : V, Φ (u, 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top 0) (hle_all 0)
  lift (⨅ u : V, Φ (u, 0)) to ℝ using ⟨htop, hh0⟩ with r hr
  have hlt := hle_all (r - 1)
  rw [EReal.coe_le_coe_iff] at hlt
  linarith

/-- Weak-star lower semicontinuity of `u** ↦ Φ**(u**, 0)` on `WeakDual ℝ (StrongDual ℝ V)`. -/
private lemma lowerSemicontinuous_bidual_fst {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) :
    let embed : StrongDual ℝ (StrongDual ℝ V) → StrongDual ℝ (StrongDual ℝ (V × Y)) :=
      fun ustarstar => ustarstar.comp
        ((ContinuousLinearMap.compL ℝ V (V × Y) ℝ).flip (ContinuousLinearMap.inl ℝ V Y))
    LowerSemicontinuous (fun w : WeakDual ℝ (StrongDual ℝ V) =>
      conjugate (conjugate Φ) (embed (WeakDual.toStrongDual w))) := by
  intro embed
  have heq : (fun w : WeakDual ℝ (StrongDual ℝ V) =>
      conjugate (conjugate Φ) (embed (WeakDual.toStrongDual w))) =
      fun w => ⨆ ψ : StrongDual ℝ (V × Y),
        ((w (ψ.comp (ContinuousLinearMap.inl ℝ V Y)) : ℝ) : EReal) - conjugate Φ ψ := by
    ext w
    rfl
  rw [heq]
  refine lowerSemicontinuous_iSup fun ψ => ?_
  have heval : Continuous (fun w : WeakDual ℝ (StrongDual ℝ V) =>
      w (ψ.comp (ContinuousLinearMap.inl ℝ V Y))) :=
    WeakDual.eval_continuous (ψ.comp (ContinuousLinearMap.inl ℝ V Y))
  have hcoe : Continuous (fun w : WeakDual ℝ (StrongDual ℝ V) =>
      ((w (ψ.comp (ContinuousLinearMap.inl ℝ V Y)) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp heval
  induction hc : conjugate Φ ψ using EReal.rec with
  | bot =>
    have : (fun w : WeakDual ℝ (StrongDual ℝ V) =>
        ((w (ψ.comp (ContinuousLinearMap.inl ℝ V Y)) : ℝ) : EReal) - (⊥ : EReal)) =
        fun _ => (⊤ : EReal) := by
      ext w
      exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
    rw [this]
    exact lowerSemicontinuous_const
  | coe r =>
    have hcont : Continuous (fun w : WeakDual ℝ (StrongDual ℝ V) =>
        ((w (ψ.comp (ContinuousLinearMap.inl ℝ V Y)) : ℝ) : EReal) - (r : EReal)) := by
      have : (fun w : WeakDual ℝ (StrongDual ℝ V) =>
          ((w (ψ.comp (ContinuousLinearMap.inl ℝ V Y)) : ℝ) : EReal) - (r : EReal)) =
          fun w => (((w (ψ.comp (ContinuousLinearMap.inl ℝ V Y)) - r : ℝ)) : EReal) := by
        ext w; rw [EReal.coe_sub]
      rw [this]
      exact continuous_coe_real_ereal.comp (heval.sub continuous_const)
    exact hcont.lowerSemicontinuous
  | top =>
    have : (fun w : WeakDual ℝ (StrongDual ℝ V) =>
        ((w (ψ.comp (ContinuousLinearMap.inl ℝ V Y)) : ℝ) : EReal) - (⊤ : EReal)) =
        fun _ => (⊥ : EReal) := by
      ext w
      change ((w (ψ.comp (ContinuousLinearMap.inl ℝ V Y)) : ℝ) : EReal) + ⊥ = ⊥
      exact EReal.add_bot _
    rw [this]
    exact lowerSemicontinuous_const

/-! ### Main results: eq. (6.3), eq. (6.5), and Proposition III.6.1 -/

/-- **Ekeland and Témam, eq. `(6.3)`** (Chapter III, Section 6.1, p. 70):
for any real normed spaces `V`, `Y` and `Φ : V × Y → EReal`, the primal problem `𝒫`,
dual problem `𝒫*`, and bidual problem `𝒫**` satisfy
`-∞ ≤ sup 𝒫* ≤ inf 𝒫** ≤ inf 𝒫 ≤ +∞`. -/
theorem bidual_duality_chain {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) :
    let embed : StrongDual ℝ (StrongDual ℝ V) → StrongDual ℝ (StrongDual ℝ (V × Y)) :=
      fun ustarstar => ustarstar.comp
        ((ContinuousLinearMap.compL ℝ V (V × Y) ℝ).flip (ContinuousLinearMap.inl ℝ V Y))
    let supPstar : EReal :=
      ⨆ pstar : StrongDual ℝ Y, -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)
    let infPss : EReal := ⨅ ustarstar : StrongDual ℝ (StrongDual ℝ V),
      conjugate (conjugate Φ) (embed ustarstar)
    let infP : EReal := ⨅ u : V, Φ (u, 0)
    (⊥ : EReal) ≤ supPstar ∧ supPstar ≤ infPss ∧ infPss ≤ infP ∧ infP ≤ (⊤ : EReal) := by
  intro embed supPstar infPss infP
  refine ⟨bot_le, ?_, ?_, le_top⟩
  · -- `sup 𝒫* ≤ inf 𝒫**`
    refine iSup_le fun pstar => le_iInf fun ustarstar => ?_
    have hle : ((embed ustarstar ((0 : StrongDual ℝ V).coprod pstar) : ℝ) : EReal) -
        conjugate Φ ((0 : StrongDual ℝ V).coprod pstar) ≤
        conjugate (conjugate Φ) (embed ustarstar) :=
      le_iSup (fun ψ : StrongDual ℝ (V × Y) => (embed ustarstar ψ : EReal) - conjugate Φ ψ)
        ((0 : StrongDual ℝ V).coprod pstar)
    rw [embed_apply_zero_coprod, EReal.coe_zero, zero_sub] at hle
    exact hle
  · -- `inf 𝒫** ≤ inf 𝒫`
    refine le_iInf fun u => ?_
    calc infPss
        ≤ conjugate (conjugate Φ) (embed (NormedSpace.inclusionInDoubleDual ℝ V u)) :=
          iInf_le (fun w => conjugate (conjugate Φ) (embed w)) _
      _ = conjugate (conjugate Φ) (NormedSpace.inclusionInDoubleDual ℝ (V × Y) (u, 0)) := by
          dsimp only [embed]; rw [embed_inclusionInDoubleDual]
      _ ≤ Φ (u, 0) := biconjugate_inclusion_le Φ (u, 0)

/-- **Ekeland and Témam, eq. `(6.5)`** (Chapter III, Section 6.1, p. 70; using Proposition III.2.3
and qualification `(2.7)` on p. 52): for `Φ ∈ Γ₀(V × Y)` satisfying the continuity qualification
`(2.7)` at `0 ∈ Y`, we have `inf 𝒫 = inf 𝒫** = sup 𝒫*`. -/
theorem bidual_strong_duality_of_continuous {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (_hΦl : LowerSemicontinuous Φ)
    (hqual : ∃ u₀ : V, Φ (u₀, 0) ≠ ⊤ ∧ ContinuousAt (fun p : Y => Φ (u₀, p)) 0) :
    let embed : StrongDual ℝ (StrongDual ℝ V) → StrongDual ℝ (StrongDual ℝ (V × Y)) :=
      fun ustarstar => ustarstar.comp
        ((ContinuousLinearMap.compL ℝ V (V × Y) ℝ).flip (ContinuousLinearMap.inl ℝ V Y))
    let supPstar : EReal :=
      ⨆ pstar : StrongDual ℝ Y, -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)
    let infPss : EReal := ⨅ ustarstar : StrongDual ℝ (StrongDual ℝ V),
      conjugate (conjugate Φ) (embed ustarstar)
    let infP : EReal := ⨅ u : V, Φ (u, 0)
    infP = infPss ∧ infPss = supPstar := by
  intro embed supPstar infPss infP
  obtain ⟨_, h_star_le_ss, h_ss_le_p, _⟩ := bidual_duality_chain Φ
  -- It suffices to prove `infP ≤ supPstar`.
  suffices h_p_le_star : infP ≤ supPstar by
    exact ⟨le_antisymm (h_p_le_star.trans h_star_le_ss) h_ss_le_p,
      le_antisymm (h_ss_le_p.trans h_p_le_star) h_star_le_ss⟩
  let h : Y → EReal := fun p => ⨅ u : V, Φ (u, p)
  change h 0 ≤ supPstar
  rcases eq_or_ne (h 0) ⊥ with hh0_bot | hh0_ne_bot
  · rw [hh0_bot]; exact bot_le
  -- From `(2.7)`, `h` is bounded above on a ball around `0`.
  obtain ⟨u₀, hu₀_top, hu₀_cont⟩ := hqual
  lift Φ (u₀, 0) to ℝ using ⟨hu₀_top, hΦ.1 (u₀, 0)⟩ with r₀ hr₀
  have hlt : Φ (u₀, 0) < (((r₀ + 1 : ℝ)) : EReal) := by
    rw [← hr₀, EReal.coe_lt_coe_iff]; linarith
  have hnhds : {p : Y | Φ (u₀, p) < (((r₀ + 1 : ℝ)) : EReal)} ∈ 𝓝 (0 : Y) :=
    hu₀_cont.preimage_mem_nhds (Iio_mem_nhds hlt)
  obtain ⟨δ, hδ, hball_lt⟩ := Metric.mem_nhds_iff.mp hnhds
  have hball : ∀ p ∈ Metric.ball (0 : Y) δ, h p ≤ (((r₀ + 1 : ℝ)) : EReal) := fun p hp =>
    (iInf_le (fun u => Φ (u, p)) u₀).trans (hball_lt hp).le
  have hhbot : ∀ p : Y, h p ≠ ⊥ :=
    perturbation_ne_bot_of_ball_upper_bound hΦ.1 hΦc hδ hball hh0_ne_bot
  have hh_prop : IsProper h :=
    ⟨hhbot, 0, ne_top_of_le_ne_top (EReal.coe_ne_top (r₀ + 1)) (hball 0 (Metric.mem_ball_self hδ))⟩
  have hh_conv : ConvexOn ℝ {p | h p < ⊤} (fun p => (h p).toReal) :=
    perturbation_convexOn hΦ.1 hΦc hhbot
  obtain ⟨pstarbar, hpbar⟩ :=
    subdifferential_nonempty_of_upper_bound h hh_prop hh_conv 0 δ (r₀ + 1) hδ hball
  -- `pstarbar ∈ ∂h(0)` implies `h 0 ≤ -Φ*(0, pstarbar) ≤ sup 𝒫*`.
  obtain ⟨hh0_bot', hh0_top', hsub⟩ := hpbar
  lift h 0 to ℝ using ⟨hh0_top', hh0_bot'⟩ with α hα
  have hconj_le : conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) ≤ ((-α : ℝ) : EReal) := by
    refine iSup_le fun z => ?_
    have h1 := hsub z.2
    rw [sub_zero] at h1
    have h2 : (α : EReal) + (pstarbar z.2 : EReal) ≤ Φ z :=
      h1.trans (iInf_le (fun u => Φ (u, z.2)) z.1)
    have heval : ((0 : StrongDual ℝ V).coprod pstarbar) z = pstarbar z.2 := by
      change (0 : StrongDual ℝ V) z.1 + pstarbar z.2 = pstarbar z.2
      simp
    rw [heval]
    rcases eq_or_ne (Φ z) ⊤ with htop | hntop
    · rw [htop]
      change (pstarbar z.2 : EReal) + ⊥ ≤ ((-α : ℝ) : EReal)
      rw [EReal.add_bot]; exact bot_le
    · lift Φ z to ℝ using ⟨hntop, hΦ.1 z⟩ with s hs
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hle_neg : (α : EReal) ≤ -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) := by
    simpa [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr hconj_le
  exact hle_neg.trans (le_iSup (fun pstar : StrongDual ℝ Y =>
    -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)) pstarbar)

/-- **Ekeland and Témam, Proposition III.6.1** (Chapter III, Section 6.1, pp. 70–71):
let `V`, `Y` be real Banach spaces and `Φ ∈ Γ₀(V × Y)` satisfying the continuity qualification
`(2.7)` (p. 52; which also implies `dom Φ(·, 0) ≠ ∅`) and coercivity `(6.6)`. Then `𝒫` admits
weak solutions (minimizers of `𝒫**`), and every minimizing sequence of `𝒫` has at least one
`σ(V**, V*)`-cluster point in `WeakDual ℝ (StrongDual ℝ V)`, with every such cluster point being
a weak solution of `𝒫`.

*Note on wording vs. source:* p. 70 writes that a minimizing sequence "contains a subsequence which
converges" for `σ(V**, V*)`; in general non-reflexive Banach spaces (e.g., `V = ℓ¹`), closed balls
in `V**` are weak-star compact (Banach–Alaoglu) but need not be sequentially compact, so we state
the mathematically valid cluster-point form (`MapClusterPt`). -/
theorem bidual_weak_solutions_of_coercive {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ)
    (hqual : ∃ u₀ : V, Φ (u₀, 0) ≠ ⊤ ∧ ContinuousAt (fun p : Y => Φ (u₀, p)) 0)
    (hcoerc : ∀ C : ℝ, ∃ R : ℝ, ∀ u : V, R ≤ ‖u‖ → (C : EReal) ≤ Φ (u, 0)) :
    let embed : StrongDual ℝ (StrongDual ℝ V) → StrongDual ℝ (StrongDual ℝ (V × Y)) :=
      fun ustarstar => ustarstar.comp
        ((ContinuousLinearMap.compL ℝ V (V × Y) ℝ).flip (ContinuousLinearMap.inl ℝ V Y))
    let infP : EReal := ⨅ u : V, Φ (u, 0)
    let infPss : EReal := ⨅ ustarstar : StrongDual ℝ (StrongDual ℝ V),
      conjugate (conjugate Φ) (embed ustarstar)
    let J : V → WeakDual ℝ (StrongDual ℝ V) :=
      fun u => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ V u)
    (∃ ustarstar : StrongDual ℝ (StrongDual ℝ V),
      conjugate (conjugate Φ) (embed ustarstar) = infPss) ∧
    (∀ u : ℕ → V, Filter.Tendsto (fun m => Φ (u m, 0)) Filter.atTop (nhds infP) →
      (∃ ustarstar : WeakDual ℝ (StrongDual ℝ V),
        MapClusterPt ustarstar Filter.atTop (fun m => J (u m))) ∧
      (∀ ustarstar : WeakDual ℝ (StrongDual ℝ V),
        MapClusterPt ustarstar Filter.atTop (fun m => J (u m)) →
        conjugate (conjugate Φ) (embed (WeakDual.toStrongDual ustarstar)) = infPss)) := by
  intro embed infP infPss J
  have hstrong : infP = infPss :=
    (bidual_strong_duality_of_continuous Φ hΦ hΦc hΦl hqual).1
  -- Show `infP` is finite: `< ⊤` from `(2.7)` and `> ⊥` from coercivity + affine minorant.
  obtain ⟨u₀, hu₀_top, _⟩ := hqual
  have hinf_top : infP ≠ ⊤ :=
    ne_top_of_le_ne_top hu₀_top (iInf_le (fun u => Φ (u, 0)) u₀)
  have hinf_bot : infP ≠ ⊥ := by
    obtain ⟨R, hR⟩ := hcoerc 0
    obtain ⟨ψ, c, haff⟩ := exists_affine_minorant Φ hΦ hΦc hΦl
    let L : ℝ := min 0 (-‖ψ‖ * max R 0 - c)
    have hlb : ∀ u : V, (L : EReal) ≤ Φ (u, 0) := fun u => by
      by_cases hu : R ≤ ‖u‖
      · exact (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans (hR u hu)
      · have hnorm : ‖(u, (0 : Y))‖ ≤ max R 0 := by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]
          exact (le_of_not_ge hu).trans (le_max_left R 0)
        have hψ : -‖ψ‖ * max R 0 ≤ ψ (u, 0) := by
          have h1 : |ψ (u, 0)| ≤ ‖ψ‖ * ‖(u, (0 : Y))‖ := by
            simpa [Real.norm_eq_abs] using ψ.le_opNorm (u, (0 : Y))
          have h2 : ‖ψ‖ * ‖(u, (0 : Y))‖ ≤ ‖ψ‖ * max R 0 :=
            mul_le_mul_of_nonneg_left hnorm (norm_nonneg ψ)
          linarith [neg_abs_le (ψ (u, 0))]
        have h3 : (L : EReal) ≤ ((ψ (u, 0) - c : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith [min_le_right (0 : ℝ) (-‖ψ‖ * max R 0 - c)])
        exact h3.trans (by simpa [EReal.coe_sub] using haff (u, 0))
    have hle : (L : EReal) ≤ infP := le_iInf hlb
    intro hbot
    rw [hbot] at hle
    exact EReal.coe_ne_bot L (le_bot_iff.mp hle)
  lift infP to ℝ using ⟨hinf_top, hinf_bot⟩ with α hα
  -- Every minimizing sequence has a weak-star cluster point and each solves `𝒫**`.
  have hmin_seq : ∀ u : ℕ → V, Tendsto (fun m => Φ (u m, 0)) atTop (𝓝 (α : EReal)) →
      (∃ ustarstar : WeakDual ℝ (StrongDual ℝ V),
        MapClusterPt ustarstar atTop (fun m => J (u m))) ∧
      (∀ ustarstar : WeakDual ℝ (StrongDual ℝ V),
        MapClusterPt ustarstar atTop (fun m => J (u m)) →
        conjugate (conjugate Φ) (embed (WeakDual.toStrongDual ustarstar)) = infPss) := by
    intro u hu_tend
    -- Coercivity implies `(u m)` is norm-bounded.
    obtain ⟨R₀, hR₀⟩ := hcoerc (α + 2)
    have hev : ∀ᶠ m in atTop, Φ (u m, 0) < (((α + 1 : ℝ)) : EReal) :=
      hu_tend.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let R : ℝ := max (max R₀ 0) (Finset.sup' (Finset.range (N + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun m => ‖u m‖)
    have hR_bd : ∀ m : ℕ, ‖u m‖ ≤ R := fun m => by
      by_cases hm : m < N + 1
      · exact (Finset.le_sup' (fun k => ‖u k‖) (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
      · have hmN : N ≤ m := by omega
        have hlt : ‖u m‖ < R₀ := by
          by_contra hge
          push Not at hge
          have h1 := hR₀ (u m) hge
          have h2 := hN m hmN
          have h3 := lt_of_le_of_lt h1 h2
          rw [EReal.coe_lt_coe_iff] at h3
          linarith
        exact hlt.le.trans ((le_max_left R₀ 0).trans (le_max_left _ _))
    -- Image `J (u m)` lies in the weak-star compact closed ball of radius `R`.
    let K : Set (WeakDual ℝ (StrongDual ℝ V)) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ V)) R
    have hK_comp : IsCompact K := WeakDual.isCompact_closedBall 0 R
    have hJ_mem : ∀ m : ℕ, J (u m) ∈ K := fun m => by
      change WeakDual.toStrongDual (J (u m)) ∈ Metric.closedBall 0 R
      rw [mem_closedBall_zero_iff]
      have hnorm : ‖NormedSpace.inclusionInDoubleDual ℝ V (u m)‖ ≤ ‖u m‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => ?_
        simpa [Real.norm_eq_abs, mul_comm] using φ.le_opNorm (u m)
      have h1 : WeakDual.toStrongDual (J (u m)) = NormedSpace.inclusionInDoubleDual ℝ V (u m) :=
        rfl
      rw [h1]
      exact hnorm.trans (hR_bd m)
    refine ⟨?_, ?_⟩
    · obtain ⟨ustarstar, _, hcl⟩ :=
        hK_comp.exists_mapClusterPt (f := atTop) (u := fun m => J (u m))
          (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hJ_mem))
      exact ⟨ustarstar, hcl⟩
    · intro ustarstar hcl
      refine le_antisymm ?_ (iInf_le (fun w => conjugate (conjugate Φ) (embed w)) _)
      rw [← hstrong]
      -- Show `Φ**(u**, 0) ≤ α` using weak-star l.s.c. and `Φ**(J (u m), 0) = Φ (u m, 0)`.
      by_contra hgt
      push Not at hgt
      obtain ⟨c, hac, hcu⟩ : ∃ c : ℝ, (α : EReal) < (c : EReal) ∧
          (c : EReal) < conjugate (conjugate Φ) (embed (WeakDual.toStrongDual ustarstar)) := by
        rcases eq_or_ne (conjugate (conjugate Φ) (embed (WeakDual.toStrongDual ustarstar))) ⊤ with
          htop | hntop
        · exact ⟨α + 1, EReal.coe_lt_coe_iff.mpr (by linarith), htop ▸ EReal.coe_lt_top _⟩
        · have hbot : conjugate (conjugate Φ) (embed (WeakDual.toStrongDual ustarstar)) ≠ ⊥ :=
            ne_bot_of_gt hgt
          lift conjugate (conjugate Φ) (embed (WeakDual.toStrongDual ustarstar)) to ℝ using
            ⟨hntop, hbot⟩ with β hβ
          rw [EReal.coe_lt_coe_iff] at hgt
          exact ⟨(α + β) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      have hlsc := lowerSemicontinuous_bidual_fst Φ ustarstar (c : EReal) hcu
      have hfreq : ∃ᶠ m in atTop,
          (c : EReal) < conjugate (conjugate Φ) (embed (WeakDual.toStrongDual (J (u m)))) :=
        hcl.frequently hlsc
      have hev_lt : ∀ᶠ m in atTop, Φ (u m, 0) < (c : EReal) :=
        hu_tend.eventually (Iio_mem_nhds hac)
      obtain ⟨m, hm_gt, hm_lt⟩ := (hfreq.and_eventually hev_lt).exists
      have hfm : conjugate (conjugate Φ) (embed (WeakDual.toStrongDual (J (u m)))) =
          Φ (u m, 0) := by
        change conjugate (conjugate Φ) (embed (NormedSpace.inclusionInDoubleDual ℝ V (u m))) = _
        dsimp only [embed]
        rw [embed_inclusionInDoubleDual]
        exact fenchel_moreau Φ hΦ hΦc hΦl (u m, 0)
      rw [hfm] at hm_gt
      exact (lt_asymm hm_gt hm_lt).elim
  -- Construct a minimizing sequence `(u_m)` of `𝒫` to obtain existence of a weak solution.
  have hex_seq : ∃ u : ℕ → V, Tendsto (fun m => Φ (u m, 0)) atTop (𝓝 (α : EReal)) := by
    have hstep : ∀ m : ℕ, ∃ v : V, Φ (v, 0) < (((α + 1 / ((m : ℝ) + 1) : ℝ)) : EReal) := fun m => by
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hlt : (⨅ v : V, Φ (v, 0)) < (((α + 1 / ((m : ℝ) + 1) : ℝ)) : EReal) := by
        change infP < _
        rw [← hα, EReal.coe_lt_coe_iff]; linarith
      exact iInf_lt_iff.mp hlt
    choose u hu using hstep
    refine ⟨u, ?_⟩
    have hlow : ∀ m : ℕ, (α : EReal) ≤ Φ (u m, 0) := fun m => by
      rw [hα]; exact iInf_le (fun v => Φ (v, 0)) (u m)
    have hhi_tend : Tendsto (fun m : ℕ => (((α + 1 / ((m : ℝ) + 1) : ℝ)) : EReal))
        atTop (𝓝 (α : EReal)) := by
      have h1 : Tendsto (fun m : ℕ => α + 1 / ((m : ℝ) + 1)) atTop (𝓝 (α + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_tend hlow
      (fun m => (hu m).le)
  refine ⟨?_, hmin_seq⟩
  obtain ⟨u, hu_tend⟩ := hex_seq
  obtain ⟨⟨ustarstar, hcl⟩, hsol⟩ := hmin_seq u hu_tend
  exact ⟨WeakDual.toStrongDual ustarstar, hsol ustarstar hcl⟩

end AnalysisBase.Convex
