/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate
import AnalysisBase.Convex.Duality
import AnalysisBase.Convex.ConjugacyLemmas

/-!
# The Conjugate of a Sum Without Lower Semicontinuity

`AnalysisBase.Convex.conjugate_sum_attained_of_continuousAt` is the attained infimal convolution
formula for the conjugate of a sum under the continuity qualification condition. It needs no lower
semicontinuity of `f` or `g`; `AnalysisBase.Convex.conjugate_sum_attained` is its contract version
with those two unused hypotheses.
-/

open Filter Topology Set
open scoped NNReal

namespace AnalysisBase.Convex

/-- If `f` and `g` never take `⊥`, then `infConvolution f g x = ⨅ y, f y + g (x - y)`. -/
theorem infConvolution_eq_iInf {E : Type*} [AddCommGroup E]
    {f g : E → EReal} (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) (x : E) :
    infConvolution f g x = ⨅ y, (f y + g (x - y)) := by
  unfold infConvolution
  congr 1 with y
  split_ifs with h
  · rcases h with hfy | hgxy
    · rw [hfy, EReal.top_add_of_ne_bot (hg (x - y))]
    · rw [hgxy, EReal.add_top_of_ne_bot (hf y)]
  · rfl

/-- Epigraph convexity of `V(z) = ⨅ x, (f x + g (x + z))`. -/
theorem convex_epigraph_perturbation_id {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EReal} (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal)) :
    Convex ℝ {p : E × ℝ | (⨅ x : E, f x + g (x + p.1)) ≤ (p.2 : EReal)} := by
  let V : E → EReal := fun z => ⨅ x : E, f x + g (x + z)
  intro ⟨z₁, t₁⟩ hz₁ ⟨z₂, t₂⟩ hz₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hz₁ hz₂ ⊢
  change V (a • z₁ + b • z₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hz₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using hz₁
  have h_eps : ∀ ε : ℝ, 0 < ε → V (a • z₁ + b • z₂) ≤ ((a * t₁ + b * t₂ + ε : ℝ) : EReal) := by
    intro ε hε
    have ht₁_lt : V z₁ < ((t₁ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hz₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
    have ht₂_lt : V z₂ < ((t₂ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hz₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨x₁, hx₁⟩ := iInf_lt_iff.mp ht₁_lt
    obtain ⟨x₂, hx₂⟩ := iInf_lt_iff.mp ht₂_lt
    have hfx₁_top : f x₁ < ⊤ := by
      by_contra! h_top
      rw [top_le_iff.mp h_top, EReal.top_add_of_ne_bot (hg.1 _)] at hx₁
      exact not_top_lt hx₁
    have hgx₁_top : g (x₁ + z₁) < ⊤ := by
      by_contra! h_top
      rw [top_le_iff.mp h_top, EReal.add_top_of_ne_bot (hf.1 _)] at hx₁
      exact not_top_lt hx₁
    have hfx₂_top : f x₂ < ⊤ := by
      by_contra! h_top
      rw [top_le_iff.mp h_top, EReal.top_add_of_ne_bot (hg.1 _)] at hx₂
      exact not_top_lt hx₂
    have hgx₂_top : g (x₂ + z₂) < ⊤ := by
      by_contra! h_top
      rw [top_le_iff.mp h_top, EReal.add_top_of_ne_bot (hf.1 _)] at hx₂
      exact not_top_lt hx₂
    have hx₁_dom : x₁ ∈ {w | f w < ⊤} := hfx₁_top
    have hx₂_dom : x₂ ∈ {w | f w < ⊤} := hfx₂_top
    have hy₁_dom : x₁ + z₁ ∈ {y | g y < ⊤} := hgx₁_top
    have hy₂_dom : x₂ + z₂ ∈ {y | g y < ⊤} := hgx₂_top
    lift f x₁ to ℝ using ⟨hfx₁_top.ne, hf.1 x₁⟩ with rf₁ hrf₁
    lift g (x₁ + z₁) to ℝ using ⟨hgx₁_top.ne, hg.1 _⟩ with rg₁ hrg₁
    lift f x₂ to ℝ using ⟨hfx₂_top.ne, hf.1 x₂⟩ with rf₂ hrf₂
    lift g (x₂ + z₂) to ℝ using ⟨hgx₂_top.ne, hg.1 _⟩ with rg₂ hrg₂
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hx₁ hx₂
    let x := a • x₁ + b • x₂
    have hx_dom : x ∈ {w | f w < ⊤} := hfc.1 hx₁_dom hx₂_dom ha hb hab
    have hf_conv : (f x).toReal ≤ a * rf₁ + b * rf₂ := by
      have h := hfc.2 hx₁_dom hx₂_dom ha hb hab
      simpa [x, ← hrf₁, ← hrf₂, smul_eq_mul] using h
    have h_Aw : x + (a • z₁ + b • z₂) = a • (x₁ + z₁) + b • (x₂ + z₂) := by
      simp only [x]
      module
    have hAw_dom : x + (a • z₁ + b • z₂) ∈ {y | g y < ⊤} := by
      rw [h_Aw]
      exact hgc.1 hy₁_dom hy₂_dom ha hb hab
    have hg_conv : (g (x + (a • z₁ + b • z₂))).toReal ≤ a * rg₁ + b * rg₂ := by
      rw [h_Aw]
      have h := hgc.2 hy₁_dom hy₂_dom ha hb hab
      simpa [← hrg₁, ← hrg₂, smul_eq_mul] using h
    have hfx_eq : f x = ((f x).toReal : EReal) :=
      (EReal.coe_toReal hx_dom.ne (hf.1 x)).symm
    have hgx_eq : g (x + (a • z₁ + b • z₂)) = ((g (x + (a • z₁ + b • z₂))).toReal : EReal) :=
      (EReal.coe_toReal hAw_dom.ne (hg.1 _)).symm
    calc
      V (a • z₁ + b • z₂) ≤ f x + g (x + (a • z₁ + b • z₂)) :=
        iInf_le (fun w => f w + g (w + (a • z₁ + b • z₂))) x
      _ = (((f x).toReal + (g (x + (a • z₁ + b • z₂))).toReal : ℝ) : EReal) := by
        rw [EReal.coe_add, ← hfx_eq, ← hgx_eq]
      _ ≤ ((a * t₁ + b * t₂ + ε : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        have : a * (t₁ + ε) + b * (t₂ + ε) = a * t₁ + b * t₂ + (a + b) * ε := by ring
        rw [hab, one_mul] at this
        nlinarith
  by_contra! h_gt
  rcases eq_or_ne (V (a • z₁ + b • z₂)) ⊤ with hV_top | hV_top
  · have h1 := h_eps 1 zero_lt_one
    rw [hV_top] at h1
    exact not_le_of_gt (EReal.coe_lt_top _) h1
  rcases eq_or_ne (V (a • z₁ + b • z₂)) ⊥ with hV_bot | hV_bot
  · rw [hV_bot] at h_gt
    exact not_lt_bot h_gt
  lift V (a • z₁ + b • z₂) to ℝ using ⟨hV_top, hV_bot⟩ with rV hrV
  rw [EReal.coe_lt_coe_iff] at h_gt
  have h_half := h_eps ((rV - (a * t₁ + b * t₂)) / 2) (by linarith)
  rw [EReal.coe_le_coe_iff] at h_half
  linarith

/-- **The conjugate of a sum.** Under the continuity qualification condition, if
`conjugate (fun x => f x + g x) p < ⊤`, then there exists `q` such that
`conjugate (fun x => f x + g x) p = conjugate f (p - q) + conjugate g q` and this value equals
`infConvolution (conjugate f) (conjugate g) p`. -/
theorem conjugate_sum_attained_of_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {x | g x < ⊤} (fun x => (g x).toReal))
    (hCQ : ∃ x, f x < ⊤ ∧ g x < ⊤ ∧ ContinuousAt g x)
    (p : StrongDual ℝ E) (hp : conjugate (fun x => f x + g x) p < ⊤) :
    ∃ q : StrongDual ℝ E,
      conjugate (fun x => f x + g x) p = conjugate f (p - q) + conjugate g q ∧
      conjugate (fun x => f x + g x) p = infConvolution (conjugate f) (conjugate g) p := by
  let fp : E → EReal := fun x => f x - (p x : EReal)
  have hfp_bot : ∀ x, fp x ≠ ⊥ := by
    intro x
    rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
    · simp [fp, hfx_top]
    · lift f x to ℝ using ⟨hfx_top, hf.1 x⟩ with rx hrx
      dsimp [fp]
      rw [← hrx, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  obtain ⟨x₀, hfx₀, hgx₀, hcont_g⟩ := hCQ
  have hfp_x₀ : fp x₀ < ⊤ := by
    lift f x₀ to ℝ using ⟨hfx₀.ne, hf.1 x₀⟩ with rx₀ hrx₀
    dsimp [fp]
    rw [← hrx₀, ← EReal.coe_sub]
    exact EReal.coe_lt_top _
  have hfp_prop : IsProper fp := ⟨hfp_bot, ⟨x₀, hfp_x₀.ne⟩⟩
  have hfp_dom : {x | fp x < ⊤} = {x | f x < ⊤} := by
    ext x
    simp only [mem_ofPred_eq, fp]
    constructor <;> intro hx
    · by_contra! h_top
      rw [top_le_iff.mp h_top, EReal.top_sub_coe] at hx
      exact not_top_lt hx
    · lift f x to ℝ using ⟨hx.ne, hf.1 x⟩ with rx hrx
      rw [← EReal.coe_sub]
      exact EReal.coe_lt_top _
  have hfp_toReal : ∀ x ∈ {w | f w < ⊤}, (fp x).toReal = (f x).toReal - p x := by
    intro x hx
    lift f x to ℝ using ⟨hx.ne, hf.1 x⟩ with rx hrx
    dsimp [fp]
    rw [← hrx, ← EReal.coe_sub, EReal.toReal_coe]
  have hfpc : ConvexOn ℝ {x | fp x < ⊤} (fun x => (fp x).toReal) := by
    rw [hfp_dom]
    refine ⟨hfc.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy := hfc.1 hx hy ha hb hab
    dsimp only
    rw [hfp_toReal _ hxy, hfp_toReal x hx, hfp_toReal y hy]
    have h_f := hfc.2 hx hy ha hb hab
    simp only [smul_eq_mul, map_add, map_smul] at h_f ⊢
    linarith
  let V : E → EReal := fun z => ⨅ x : E, (fp x + g (x + z))
  have h_fg_prop : IsProper (fun x => f x + g x) := by
    refine ⟨fun x h_bot => (EReal.add_eq_bot_iff.mp h_bot).elim (hf.1 x) (hg.1 x), ⟨x₀, ?_⟩⟩
    lift f x₀ to ℝ using ⟨hfx₀.ne, hf.1 x₀⟩ with rf₀ hrf₀
    lift g x₀ to ℝ using ⟨hgx₀.ne, hg.1 x₀⟩ with rg₀ hrg₀
    rw [← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hp_bot : conjugate (fun x => f x + g x) p ≠ ⊥ := conjugate_ne_bot _ h_fg_prop p
  lift conjugate (fun x => f x + g x) p to ℝ using ⟨hp.ne, hp_bot⟩ with c hc
  have hV0_eq : V 0 = ((-c : ℝ) : EReal) := by
    have h_neg : (c : EReal) = -V 0 := by
      rw [hc, conjugate]
      dsimp [V, fp]
      have h_coe : (0 : EReal) - ⨅ x : E, (f x - (p x : EReal) + g (x + 0)) =
          ⨆ x : E, ((0 : EReal) - (f x - (p x : EReal) + g (x + 0))) :=
        coe_sub_iInf 0 (fun x => f x - (p x : EReal) + g (x + 0))
      rw [zero_sub] at h_coe
      rw [h_coe]
      congr 1 with x
      rw [add_zero, zero_sub]
      rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
      · rw [hfx_top, EReal.top_add_of_ne_bot (hg.1 x), EReal.sub_top, EReal.top_sub_coe,
          EReal.top_add_of_ne_bot (hg.1 x), EReal.neg_top]
      rcases eq_or_ne (g x) ⊤ with hgx_top | hgx_top
      · rw [hgx_top, EReal.add_top_of_ne_bot (hf.1 x), EReal.sub_top,
          EReal.add_top_of_ne_bot (hfp_bot x), EReal.neg_top]
      lift f x to ℝ using ⟨hfx_top, hf.1 x⟩ with rx hrx
      lift g x to ℝ using ⟨hgx_top, hg.1 x⟩ with ry hry
      rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_eq_coe_iff]
      ring
    rw [EReal.coe_neg, h_neg, neg_neg]
  have hV_conj : ∀ q : StrongDual ℝ E,
      conjugate V q = conjugate f (p - q) + conjugate g q := by
    intro q
    have h_step1 :
        conjugate V q =
          ⨆ x : E, ⨆ z : E, (((-q) x : EReal) - fp x) + ((q (x + z) : EReal) - g (x + z)) := by
      calc
        conjugate V q = ⨆ z : E, ⨆ x : E, ((q z : EReal) - (fp x + g (x + z))) := by
          unfold conjugate
          congr 1 with z
          exact coe_sub_iInf (q z) (fun x => fp x + g (x + z))
        _ = ⨆ x : E, ⨆ z : E, ((q z : EReal) - (fp x + g (x + z))) := iSup_comm
        _ = ⨆ x : E, ⨆ z : E,
              (((-q) x : EReal) - fp x) + ((q (x + z) : EReal) - g (x + z)) := by
          congr 1 with x
          congr 1 with z
          have h_lin : q z = (-q) x + q (x + z) := by
            simp only [neg_apply, map_add]
            ring
          rw [h_lin]
          exact perturbation_integrand_eq rfl rfl (hfp_bot x) (hg.1 (x + z))
    have h_fp_term : ∀ x : E, (((-q) x : EReal) - fp x) = (((p - q) x : EReal) - f x) := by
      intro x
      rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
      · simp [fp, hfx_top]
      · lift f x to ℝ using ⟨hfx_top, hf.1 x⟩ with rx hrx
        dsimp [fp]
        rw [← hrx, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
        simp only [neg_apply, sub_apply]
        ring
    simp_rw [h_fp_term] at h_step1
    have h_step2 :
        (⨆ x : E, ⨆ z : E, ((((p - q) x : EReal) - f x) + ((q (x + z) : EReal) - g (x + z)))) =
          ⨆ x : E, ⨆ y : E, ((((p - q) x : EReal) - f x) + ((q y : EReal) - g y)) := by
      congr 1 with x
      exact (Equiv.addLeft x).iSup_comp
        (g := fun y : E => ((((p - q) x : EReal) - f x) + ((q y : EReal) - g y)))
    rw [h_step1, h_step2]
    exact iSup_add_iSup_of_ne_bot
      (fun x => (((p - q) x : EReal) - f x))
      (fun y => ((q y : EReal) - g y))
      (conjugate_ne_bot _ hf (p - q))
      (conjugate_ne_bot _ hg q)
  lift fp x₀ to ℝ using ⟨hfp_x₀.ne, hfp_bot x₀⟩ with rfp₀ hrfp₀
  lift g x₀ to ℝ using ⟨hgx₀.ne, hg.1 x₀⟩ with rg₀ hrg₀
  have h_ev_lt : ∀ᶠ y in 𝓝 x₀, g y < ((rg₀ + 1 : ℝ) : EReal) :=
    hcont_g.eventually (eventually_lt_nhds (by rw [← hrg₀, EReal.coe_lt_coe_iff]; linarith))
  obtain ⟨r, hr, hball_g⟩ := Metric.mem_nhds_iff.mp h_ev_lt
  let M : ℝ := rfp₀ + (rg₀ + 1)
  have hV_bdd_ball : ∀ z ∈ Metric.ball (0 : E) r, V z ≤ (M : EReal) := by
    intro z hz
    have h_in : x₀ + z ∈ Metric.ball x₀ r := by
      simpa [Metric.mem_ball, dist_self_add_left] using hz
    have hg_le : g (x₀ + z) ≤ ((rg₀ + 1 : ℝ) : EReal) := (hball_g h_in).le
    calc
      V z ≤ fp x₀ + g (x₀ + z) := iInf_le (fun x => fp x + g (x + z)) x₀
      _ ≤ (rfp₀ : EReal) + ((rg₀ + 1 : ℝ) : EReal) := by
        rw [← hrfp₀]
        exact add_le_add le_rfl hg_le
      _ = (M : EReal) := by rw [← EReal.coe_add]
  have hEV_conv : Convex ℝ {q : E × ℝ | V q.1 ≤ (q.2 : EReal)} :=
    convex_epigraph_perturbation_id hfp_prop hg hfpc hgc
  have hV_ne_bot : ∀ z : E, V z ≠ ⊥ := by
    intro z₁ hz₁_bot
    let θ : ℝ := (r / 2) / (‖z₁‖ + r)
    have h_denom : 0 < ‖z₁‖ + r := add_pos_of_nonneg_of_pos (norm_nonneg z₁) hr
    have hθ_pos : 0 < θ := div_pos (half_pos hr) h_denom
    have hθ_le_half : θ ≤ 1 / 2 := by
      dsimp [θ]
      rw [div_le_iff₀ h_denom]
      have : 0 ≤ ‖z₁‖ := norm_nonneg z₁
      linarith
    have h1_sub_θ : 1 / 2 ≤ 1 - θ := by linarith
    have h1_sub_θ_pos : 0 < 1 - θ := by linarith
    let z₂ : E := (-(θ / (1 - θ))) • z₁
    have hz₂_ball : z₂ ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [z₂]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hθ_pos h1_sub_θ_pos)]
      have h_ratio : θ / (1 - θ) ≤ 2 * θ := by
        rw [div_le_iff₀ h1_sub_θ_pos]
        nlinarith
      calc
        (θ / (1 - θ)) * ‖z₁‖ ≤ (2 * θ) * ‖z₁‖ :=
          mul_le_mul_of_nonneg_right h_ratio (norm_nonneg z₁)
        _ = r * ‖z₁‖ / (‖z₁‖ + r) := by dsimp [θ]; ring
        _ < r := by
          rw [div_lt_iff₀ h_denom]
          exact mul_lt_mul_of_pos_left (lt_add_of_pos_right ‖z₁‖ hr) hr
    have hz₂_mem : (z₂, M) ∈ {q : E × ℝ | V q.1 ≤ (q.2 : EReal)} :=
      hV_bdd_ball z₂ hz₂_ball
    let K : ℝ := (-c - (1 - θ) * M - 1) / θ
    have hz₁_mem : (z₁, K) ∈ {q : E × ℝ | V q.1 ≤ (q.2 : EReal)} := by
      simp [hz₁_bot]
    have h_comb_z : θ • z₁ + (1 - θ) • z₂ = 0 := by
      dsimp [z₂]
      rw [← mul_smul, ← add_smul]
      have h_coeff : θ + (1 - θ) * -(θ / (1 - θ)) = 0 := by
        have : (1 - θ) * -(θ / (1 - θ)) = -((1 - θ) * (θ / (1 - θ))) := by ring
        rw [this, mul_div_cancel₀ _ h1_sub_θ_pos.ne', add_neg_cancel]
      rw [h_coeff, zero_smul]
    have h_comb := hEV_conv hz₁_mem hz₂_mem hθ_pos.le h1_sub_θ_pos.le (by ring)
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h_comb_z] at h_comb
    have h_K_calc : θ * K + (1 - θ) * M = -c - 1 := by
      dsimp [K]
      rw [mul_div_cancel₀ _ hθ_pos.ne']
      ring
    rw [h_K_calc, hV0_eq, EReal.coe_le_coe_iff] at h_comb
    linarith
  have hV0_lt_top : V 0 < ⊤ := by
    rw [hV0_eq]
    exact EReal.coe_lt_top _
  have hV_prop : IsProper V := ⟨hV_ne_bot, ⟨0, hV0_lt_top.ne⟩⟩
  obtain ⟨q, _, _, hq_sub⟩ :=
    subdifferential_zero_nonempty_of_bdd_ball hV_prop hEV_conv hV0_lt_top hr hV_bdd_ball
  have h_conj_V_q : conjugate V q = (c : EReal) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun z => ?_
      rcases eq_or_ne (V z) ⊤ with hz_top | hz_top
      · rw [hz_top]
        exact bot_le
      have h_sub := hq_sub z
      lift V z to ℝ using ⟨hz_top, hV_ne_bot z⟩ with vz hvz
      rw [hV0_eq, sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_sub
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    · have h0 : (q 0 : EReal) - V 0 ≤ conjugate V q :=
        le_iSup (fun z : E => (q z : EReal) - V z) 0
      rw [hV0_eq, map_zero, ← EReal.coe_sub, zero_sub, neg_neg] at h0
      exact h0
  have h_attained : (c : EReal) = conjugate f (p - q) + conjugate g q := by
    rw [← h_conj_V_q, hV_conj q]
  refine ⟨q, h_attained, ?_⟩
  rw [infConvolution_eq_iInf (conjugate_ne_bot _ hf) (conjugate_ne_bot _ hg) p]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun q' => ?_
    have h0 : ((p - q') 0 : EReal) - V 0 ≤ conjugate V (p - q') :=
      le_iSup (fun z : E => ((p - q') z : EReal) - V z) 0
    rw [hV0_eq, map_zero, ← EReal.coe_sub, zero_sub, neg_neg] at h0
    rw [hV_conj (p - q'), sub_sub_cancel] at h0
    exact h0
  · have h_le := iInf_le (fun q' : StrongDual ℝ E => conjugate f q' + conjugate g (p - q')) (p - q)
    simpa [sub_sub_cancel, ← h_attained] using h_le

end AnalysisBase.Convex
