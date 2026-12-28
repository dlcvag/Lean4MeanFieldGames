/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate
import AnalysisBase.Convex.Duality
import AnalysisBase.Convex.ConjugateSumAttained

/-!
# Convex Calculus: Indicators, Norms, Distance Duality, and Infimal Convolution

This module establishes the Fenchel conjugate calculus for indicator functions, norms, translations
with linear perturbations, the dual representation of distance to a closed convex set with dual
attainment, the attained infimal convolution formula for the conjugate of a sum under the
continuity qualification condition, and the subdifferential rule for infimal convolution at an
attained decomposition.

## Main results

* `AnalysisBase.Convex.conjugate_indicator`: the conjugate of the indicator of `C` is its support
  function `⨆ x ∈ C, (p x : EReal)`.
* `AnalysisBase.Convex.conjugate_norm`: the conjugate of the norm is the indicator of the closed
  dual unit ball.
* `AnalysisBase.Convex.conjugate_translate_add_linear`: conjugate formula for
  `x ↦ f (x - a) + b x + c`.
* `AnalysisBase.Convex.distance_dual_max`: dual representation of `Metric.infDist x C` with
  attainment on the closed dual unit ball.
* `AnalysisBase.Convex.conjugate_sum_attained`: under the continuity qualification condition,
  `conjugate (f + g) p` is attained by `conjugate f (p - q) + conjugate g q` and equals
  `infConvolution (conjugate f) (conjugate g) p`.
* `AnalysisBase.Convex.infConvolution_subgradient_at_minimizer`: at an attained finite
  decomposition `infConvolution f g x = f y + g (x - y)`,
  `p ∈ subdifferential (infConvolution f g) x` holds if and only if
  `p ∈ subdifferential f y ∧ p ∈ subdifferential g (x - y)`.
-/

open Set Filter Topology
open scoped NNReal

namespace AnalysisBase.Convex

/-! ### Main results -/

/-- **The conjugate of an indicator.** For a nonempty set `C`, the conjugate of the convex
indicator of `C` is the support function `⨆ x ∈ C, (p x : EReal)`. -/
theorem conjugate_indicator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (hC : C.Nonempty)
    (p : StrongDual ℝ E) :
    conjugate ((Cᶜ).indicator (fun _ => (⊤ : EReal))) p =
      ⨆ x ∈ C, (p x : EReal) := by
  classical
  have _ := hC
  unfold conjugate
  congr 1 with x
  by_cases hx : x ∈ C
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

/-- **The conjugate of the norm.** The conjugate of `x ↦ (‖x‖ : EReal)` is `0` on the closed dual
unit ball and `⊤` outside it. -/
theorem conjugate_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StrongDual ℝ E) :
    conjugate (fun x : E => (‖x‖ : EReal)) p =
      if ‖p‖ ≤ 1 then (0 : EReal) else ⊤ := by
  unfold conjugate
  split_ifs with hp
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun x => ?_
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have h_le : p x ≤ ‖p‖ * ‖x‖ := (le_abs_self (p x)).trans (p.le_opNorm x)
      have h_mul : ‖p‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg x)
      linarith
    · have h0 := le_iSup (fun x : E => (p x : EReal) - (‖x‖ : EReal)) 0
      simpa using h0
  · have hp' : 1 < ‖p‖ := not_le.mp hp
    by_contra h_ne_top
    have h_ne_bot : (⨆ x : E, (p x : EReal) - (‖x‖ : EReal)) ≠ ⊥ := by
      have h0 := le_iSup (fun x : E => (p x : EReal) - (‖x‖ : EReal)) 0
      simp only [map_zero, norm_zero, EReal.coe_zero] at h0
      exact ne_bot_of_le_ne_bot (by simp) h0
    lift (⨆ x : E, (p x : EReal) - (‖x‖ : EReal)) to ℝ using ⟨h_ne_top, h_ne_bot⟩ with M hM
    have h_exists : ∃ x₀ : E, ((1 + ‖p‖) / 2) * ‖x₀‖ < ‖p x₀‖ := by
      by_contra! h_all
      have h_bound : ‖p‖ ≤ (1 + ‖p‖) / 2 :=
        p.opNorm_le_bound (by positivity) h_all
      linarith
    obtain ⟨x₀, hx₀⟩ := h_exists
    obtain ⟨x₁, hx₁⟩ : ∃ x₁ : E, ((1 + ‖p‖) / 2) * ‖x₁‖ < p x₁ := by
      rcases le_or_gt 0 (p x₀) with h_nonneg | h_neg
      · refine ⟨x₀, ?_⟩
        rwa [Real.norm_eq_abs, abs_of_nonneg h_nonneg] at hx₀
      · refine ⟨-x₀, ?_⟩
        rw [norm_neg, map_neg]
        rwa [Real.norm_eq_abs, abs_of_neg h_neg] at hx₀
    have h_diff_pos : 0 < p x₁ - ‖x₁‖ := by
      have : 0 ≤ ‖x₁‖ := norm_nonneg x₁
      nlinarith
    let t : ℝ := max 0 (M / (p x₁ - ‖x₁‖)) + 1
    have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have ht_gt : M / (p x₁ - ‖x₁‖) < t :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hM_lt : M < t * (p x₁ - ‖x₁‖) := (div_lt_iff₀ h_diff_pos).mp ht_gt
    have h_le : (p (t • x₁) : EReal) - (‖t • x₁‖ : EReal) ≤ (M : EReal) := by
      rw [hM]
      exact le_iSup (fun x : E => (p x : EReal) - (‖x‖ : EReal)) (t • x₁)
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at h_le
    linarith

/-- **Conjugates of translations and linear perturbations.** For proper `f`,
`conjugate (fun x => f (x - a) + b x + c) p = conjugate f (p - b) + (p - b) a - c`. -/
theorem conjugate_translate_add_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (a : E) (b p : StrongDual ℝ E) (c : ℝ) :
    conjugate (fun x => f (x - a) + (b x : EReal) + (c : EReal)) p =
      conjugate f (p - b) + ((p - b) a : EReal) - (c : EReal) := by
  unfold conjugate
  have h_reindex :
      (⨆ x : E, (p x : EReal) - (f (x - a) + (b x : EReal) + (c : EReal))) =
        ⨆ z : E, ((p (z + a) : EReal) - (f z + (b (z + a) : EReal) + (c : EReal))) := by
    refine ((Equiv.addRight a).iSup_comp (g := fun x : E =>
      (p x : EReal) - (f (x - a) + (b x : EReal) + (c : EReal)))).symm.trans ?_
    congr 1 with z
    change (p (z + a) : EReal) - (f (z + a - a) + (b (z + a) : EReal) + (c : EReal)) = _
    rw [add_sub_cancel_right]
  rw [h_reindex]
  let k : ℝ := (p - b) a - c
  have h_term : ∀ z : E,
      (p (z + a) : EReal) - (f z + (b (z + a) : EReal) + (c : EReal)) =
        (((p - b) z : EReal) - f z) + (k : EReal) := by
    intro z
    rcases eq_or_ne (f z) ⊤ with hfz_top | hfz_top
    · rw [hfz_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top, EReal.sub_top, EReal.bot_add]
    · lift f z to ℝ using ⟨hfz_top, hf.1 z⟩ with rz hrz
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_eq_coe_iff]
      simp only [k, map_add, sub_apply]
      ring
  simp_rw [h_term]
  have h_sup_add :
      (⨆ z : E, ((((p - b) z : EReal) - f z) + (k : EReal))) =
        (⨆ z : E, (((p - b) z : EReal) - f z)) + (k : EReal) := by
    have h_p : (⨆ z : E, ⨆ _ : Unit, ((((p - b) z : EReal) - f z) + (k : EReal))) =
        (⨆ z : E, (((p - b) z : EReal) - f z)) + (⨆ _ : Unit, (k : EReal)) :=
      iSup_add_iSup_of_ne_bot
        (fun z => (((p - b) z : EReal) - f z))
        (fun _ : Unit => (k : EReal))
        (conjugate_ne_bot _ hf (p - b))
        (by simp)
    simpa [ciSup_unique] using h_p
  rw [h_sup_add]
  have h_conj_bot : (⨆ z : E, (((p - b) z : EReal) - f z)) ≠ ⊥ :=
    conjugate_ne_bot _ hf (p - b)
  rcases eq_or_ne (⨆ z : E, (((p - b) z : EReal) - f z)) ⊤ with h_top | h_top
  · rw [h_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot k),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe]
  · lift (⨆ z : E, (((p - b) z : EReal) - f z)) to ℝ using ⟨h_top, h_conj_bot⟩ with rc hrc
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    dsimp [k]
    ring

/-- **The dual formula for distance.** For a nonempty closed convex set `C` in a Banach space,
`Metric.infDist x C` is the maximum over `‖p‖ ≤ 1` of `p x - ⨆ z ∈ C, p z`. -/
theorem distance_dual_max {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (x : E) :
    ∃ p : StrongDual ℝ E, ‖p‖ ≤ 1 ∧
      (Metric.infDist x C : EReal) = (p x : EReal) - (⨆ z ∈ C, (p z : EReal)) ∧
      ∀ q : StrongDual ℝ E, ‖q‖ ≤ 1 →
        (q x : EReal) - (⨆ z ∈ C, (q z : EReal)) ≤ (Metric.infDist x C : EReal) := by
  have _ := hcl
  set d : ℝ := Metric.infDist x C
  have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
  have h_upper : ∀ q : StrongDual ℝ E, ‖q‖ ≤ 1 →
      (q x : EReal) - (⨆ z ∈ C, (q z : EReal)) ≤ (d : EReal) := by
    intro q hq
    obtain ⟨z₀, hz₀⟩ := hC
    have h_sup_bot : (⨆ z ∈ C, (q z : EReal)) ≠ ⊥ := by
      have h_le : (q z₀ : EReal) ≤ ⨆ z ∈ C, (q z : EReal) :=
        le_iSup_of_le z₀ (le_iSup_of_le hz₀ le_rfl)
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h_le
    rcases eq_or_ne (⨆ z ∈ C, (q z : EReal)) ⊤ with h_sup_top | h_sup_top
    · rw [h_sup_top, EReal.sub_top]
      exact bot_le
    lift (⨆ z ∈ C, (q z : EReal)) to ℝ using ⟨h_sup_top, h_sup_bot⟩ with s hs
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h_dist_ge : ∀ z ∈ C, q x - s ≤ dist x z := by
      intro z hz
      have hqz_le : (q z : EReal) ≤ (s : EReal) := by
        rw [hs]
        exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)
      have hqz_real : q z ≤ s := EReal.coe_le_coe_iff.mp hqz_le
      have h_diff : q x - q z ≤ dist x z := by
        calc
          q x - q z = q (x - z) := by rw [map_sub]
          _ ≤ ‖q (x - z)‖ := le_abs_self _
          _ ≤ ‖q‖ * ‖x - z‖ := q.le_opNorm (x - z)
          _ ≤ 1 * ‖x - z‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
          _ = dist x z := by rw [one_mul, dist_eq_norm]
      linarith
    exact (Metric.le_infDist ⟨z₀, hz₀⟩).mpr h_dist_ge
  rcases eq_or_lt_of_le hd_nonneg with hd_zero | hd_pos
  · refine ⟨0, by simp, ?_, h_upper⟩
    obtain ⟨z₀, hz₀⟩ := hC
    have h_sup_zero : (⨆ z ∈ C, ((0 : StrongDual ℝ E) z : EReal)) = 0 := by
      refine le_antisymm (iSup_le fun z => iSup_le fun _ => by simp) ?_
      exact le_iSup_of_le z₀ (le_iSup_of_le hz₀ (by simp))
    rw [← hd_zero, h_sup_zero]
    simp
  · have h_disj : Disjoint (Metric.ball x d) C := by
      rw [Set.disjoint_left]
      intro y hy hyC
      rw [Metric.mem_ball, dist_comm] at hy
      exact not_le_of_gt hy (Metric.infDist_le_dist_of_mem hyC)
    obtain ⟨L, u, hL_ball, hL_C⟩ :=
      geometric_hahn_banach_open (convex_ball x d) Metric.isOpen_ball hcv h_disj
    let ψ : StrongDual ℝ E := -L
    have hψ : ∀ y ∈ Metric.ball x d, ∀ z ∈ C, ψ z < ψ y := by
      intro y hy z hz
      simp only [ψ, neg_apply, neg_lt_neg_iff]
      exact (hL_ball y hy).trans_le (hL_C z hz)
    obtain ⟨z₀, hz₀⟩ := hC
    have hx_ball : x ∈ Metric.ball x d := Metric.mem_ball_self hd_pos
    have hψ_ne : ψ ≠ 0 := by
      intro h_zero
      have h_lt := hψ x hx_ball z₀ hz₀
      simp [h_zero] at h_lt
    have hψ_norm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
    let p : StrongDual ℝ E := (‖ψ‖⁻¹) • ψ
    have hp_norm : ‖p‖ = 1 := by
      dsimp [p]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hψ_norm_pos),
        inv_mul_cancel₀ hψ_norm_pos.ne']
    have hp_sep : ∀ y ∈ Metric.ball x d, ∀ z ∈ C, p z < p y := by
      intro y hy z hz
      dsimp [p]
      exact mul_lt_mul_of_pos_left (hψ y hy z hz) (inv_pos.mpr hψ_norm_pos)
    have hp_gap : ∀ z ∈ C, p z ≤ p x - d := by
      intro z hz
      have h_pos_gap : 0 ≤ p x - p z := by
        have := hp_sep x hx_ball z hz
        linarith
      have h_bound : ∀ v : E, ‖p v‖ ≤ ((p x - p z) / d) * ‖v‖ := by
        intro v
        have h_eps : ∀ ε : ℝ, 0 < ε → d * ‖p v‖ ≤ (p x - p z) * (‖v‖ + ε) := by
          intro ε hε
          have h_denom : 0 < ‖v‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg v) hε
          have h_coef_pos : 0 < d / (‖v‖ + ε) := div_pos hd_pos h_denom
          have h_norm_lt : (d / (‖v‖ + ε)) * ‖v‖ < d := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ h_denom]
            exact mul_lt_mul_of_pos_left (lt_add_of_pos_right ‖v‖ hε) hd_pos
          have h_in1 : x - (d / (‖v‖ + ε)) • v ∈ Metric.ball x d := by
            rw [Metric.mem_ball, dist_sub_eq_dist_add_left, dist_self_add_right, norm_smul,
              Real.norm_eq_abs, abs_of_pos h_coef_pos]
            exact h_norm_lt
          have h_in2 : x + (d / (‖v‖ + ε)) • v ∈ Metric.ball x d := by
            rw [Metric.mem_ball, dist_self_add_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos h_coef_pos]
            exact h_norm_lt
          have h1 := hp_sep _ h_in1 z hz
          have h2 := hp_sep _ h_in2 z hz
          rw [map_sub, map_smul, smul_eq_mul] at h1
          rw [map_add, map_smul, smul_eq_mul] at h2
          have h1' : d * p v < (p x - p z) * (‖v‖ + ε) := by
            have : (d / (‖v‖ + ε)) * p v < p x - p z := by linarith
            rwa [div_mul_eq_mul_div, div_lt_iff₀ h_denom] at this
          have h2' : d * (-p v) < (p x - p z) * (‖v‖ + ε) := by
            have : (d / (‖v‖ + ε)) * (-p v) < p x - p z := by linarith
            rwa [div_mul_eq_mul_div, div_lt_iff₀ h_denom] at this
          rw [Real.norm_eq_abs]
          rcases le_or_gt 0 (p v) with hpv | hpv
          · rw [abs_of_nonneg hpv]
            exact h1'.le
          · rw [abs_of_neg hpv]
            exact h2'.le
        have h_le_mul : d * ‖p v‖ ≤ (p x - p z) * ‖v‖ := by
          by_contra! h_gt
          let ε : ℝ := (d * ‖p v‖ - (p x - p z) * ‖v‖) / (2 * (p x - p z + 1))
          have hε : 0 < ε := div_pos (by linarith) (by linarith)
          have h_step := h_eps ε hε
          have h_prod : (p x - p z + 1) * ε = (d * ‖p v‖ - (p x - p z) * ‖v‖) / 2 := by
            dsimp [ε]
            have h_ne : 2 * (p x - p z + 1) ≠ 0 := by linarith
            field_simp [h_ne]
          nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
        linarith
      have h_op := p.opNorm_le_bound (div_nonneg h_pos_gap hd_pos.le) h_bound
      rw [hp_norm, le_div_iff₀ hd_pos] at h_op
      linarith
    have h_sup_le : (⨆ z ∈ C, (p z : EReal)) ≤ ((p x - d : ℝ) : EReal) :=
      iSup_le fun z => iSup_le fun hz => EReal.coe_le_coe_iff.mpr (hp_gap z hz)
    have h_ge : (d : EReal) ≤ (p x : EReal) - (⨆ z ∈ C, (p z : EReal)) := by
      have h_sub := EReal.sub_le_sub (le_refl (p x : EReal)) h_sup_le
      have h_eq : (p x : EReal) - ((p x - d : ℝ) : EReal) = (d : EReal) := by
        rw [← EReal.coe_sub]
        congr 1
        ring
      rwa [h_eq] at h_sub
    refine ⟨p, hp_norm.le, le_antisymm h_ge (h_upper p hp_norm.le), h_upper⟩

/-- **The conjugate of a sum.** Under the continuity qualification condition, if
`conjugate (fun x => f x + g x) p < ⊤`, then there exists `q` such that
`conjugate (fun x => f x + g x) p = conjugate f (p - q) + conjugate g q` and this value equals
`infConvolution (conjugate f) (conjugate g) p`. -/
theorem conjugate_sum_attained {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : E → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {x | g x < ⊤} (fun x => (g x).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (hCQ : ∃ x, f x < ⊤ ∧ g x < ⊤ ∧ ContinuousAt g x)
    (p : StrongDual ℝ E) (hp : conjugate (fun x => f x + g x) p < ⊤) :
    ∃ q : StrongDual ℝ E,
      conjugate (fun x => f x + g x) p = conjugate f (p - q) + conjugate g q ∧
      conjugate (fun x => f x + g x) p = infConvolution (conjugate f) (conjugate g) p :=
  conjugate_sum_attained_of_continuousAt f g hf hg hfc hgc hCQ p hp

/-- **Subgradients of an infimal convolution.** For proper functions `f` and `g`, if a finite
decomposition `infConvolution f g x = f y + g (x - y)` attains the infimal convolution at `x`,
then `p ∈ subdifferential (infConvolution f g) x` if and only if
`p ∈ subdifferential f y ∧ p ∈ subdifferential g (x - y)`. -/
theorem infConvolution_subgradient_at_minimizer {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal)
    (hf : IsProper f) (hg : IsProper g) (x y : E) (p : StrongDual ℝ E)
    (hfy : f y < ⊤) (hgxy : g (x - y) < ⊤)
    (hmin : infConvolution f g x = f y + g (x - y)) :
    p ∈ subdifferential (infConvolution f g) x ↔
      p ∈ subdifferential f y ∧ p ∈ subdifferential g (x - y) := by
  have h_inf_eq : ∀ w : E, infConvolution f g w = ⨅ z : E, (f z + g (w - z)) :=
    infConvolution_eq_iInf hf.1 hg.1
  simp only [subdifferential, mem_ofPred_eq]
  lift f y to ℝ using ⟨hfy.ne, hf.1 y⟩ with rf hrf
  lift g (x - y) to ℝ using ⟨hgxy.ne, hg.1 (x - y)⟩ with rg hrg
  have hmin_coe : infConvolution f g x = ((rf + rg : ℝ) : EReal) := by
    rw [hmin, EReal.coe_add]
  constructor
  · rintro ⟨_, _, hsub⟩
    refine ⟨⟨EReal.coe_ne_bot rf, EReal.coe_ne_top rf, fun y' => ?_⟩,
      ⟨EReal.coe_ne_bot rg, EReal.coe_ne_top rg, fun z' => ?_⟩⟩
    · rcases eq_or_ne (f y') ⊤ with hy'_top | hy'_top
      · rw [hy'_top]
        exact le_top
      let w : E := y' + (x - y)
      have hw_sub_x : w - x = y' - y := by dsimp [w]; abel
      have hw_sub_y' : w - y' = x - y := by dsimp [w]; abel
      have h_ineq : infConvolution f g x + (p (w - x) : EReal) ≤ f y' + g (w - y') := by
        refine (hsub w).trans ?_
        rw [h_inf_eq w]
        exact iInf_le (fun z => f z + g (w - z)) y'
      rw [hmin_coe, hw_sub_x, hw_sub_y', ← hrg] at h_ineq
      lift f y' to ℝ using ⟨hy'_top, hf.1 y'⟩ with rf' hrf'
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_ineq
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    · rcases eq_or_ne (g z') ⊤ with hz'_top | hz'_top
      · rw [hz'_top]
        exact le_top
      let w : E := y + z'
      have hw_sub_x : w - x = z' - (x - y) := by dsimp [w]; abel
      have hw_sub_y : w - y = z' := by dsimp [w]; abel
      have h_ineq : infConvolution f g x + (p (w - x) : EReal) ≤ (rf : EReal) + g (w - y) := by
        refine (hsub w).trans ?_
        rw [h_inf_eq w]
        have h_le := iInf_le (fun z => f z + g (w - z)) y
        rwa [← hrf] at h_le
      rw [hmin_coe, hw_sub_x, hw_sub_y] at h_ineq
      lift g z' to ℝ using ⟨hz'_top, hg.1 z'⟩ with rg' hrg'
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_ineq
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · rintro ⟨⟨_, _, hsub_f⟩, ⟨_, _, hsub_g⟩⟩
    refine ⟨by rw [hmin_coe]; exact EReal.coe_ne_bot _,
      by rw [hmin_coe]; exact EReal.coe_ne_top _, fun w => ?_⟩
    rw [h_inf_eq w]
    refine le_iInf fun z => ?_
    have hf_z := hsub_f z
    have hg_wz := hsub_g (w - z)
    have h_sum := add_le_add hf_z hg_wz
    have h_lhs :
        ((rf : EReal) + (p (z - y) : EReal)) + ((rg : EReal) + (p (w - z - (x - y)) : EReal)) =
          infConvolution f g x + (p (w - x) : EReal) := by
      rw [hmin_coe, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_eq_coe_iff]
      have h_vec : (z - y) + (w - z - (x - y)) = w - x := by abel
      have h_lin : p (z - y) + p (w - z - (x - y)) = p (w - x) := by
        rw [← map_add, h_vec]
      linarith
    rwa [h_lhs] at h_sum

end AnalysisBase.Convex
