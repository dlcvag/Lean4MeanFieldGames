/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate
import AnalysisBase.Convex.ConjugacyLemmas

/-!
# Fenchel–Rockafellar Duality Without Lower Semicontinuity

The proof of Fenchel–Rockafellar duality with a continuous linear operator `A : E →L[ℝ] F`, in a
module that is not a solution module of a challenge:

* `AnalysisBase.Convex.fenchel_weak_duality`: weak duality.
* `AnalysisBase.Convex.fenchel_perturbation_conjugate`: the conjugate of the perturbation value
  function `V(z) = ⨅ x, f x + g (A x + z)`.
* `AnalysisBase.Convex.fenchel_perturbation_proper_convex_supported`: under the continuity
  qualification condition, `V` is proper, convex on its effective domain and subdifferentiable
  at `0`.
* `AnalysisBase.Convex.fenchel_rockafellar_of_continuousAt`: strong duality and dual attainment,
  with no lower semicontinuity hypothesis and no completeness assumption.

`AnalysisBase.Convex.weak_duality`, `perturbation_conjugate`, `perturbation_proper_convex_supported`
and `fenchel_rockafellar` are the contract versions of these theorems.
-/

open Filter Topology Set
open scoped NNReal

namespace AnalysisBase.Convex

/-- **Weak duality.** For proper `f, g` and bounded linear `A`, every dual objective is at most
every primal objective, and the dual supremum is at most the primal infimum. -/
theorem fenchel_weak_duality {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) :
    (∀ x : E, ∀ q : StrongDual ℝ F,
      -conjugate f (-(q.comp A)) - conjugate g q ≤ f x + g (A x)) ∧
    (⨆ q : StrongDual ℝ F, -conjugate f (-(q.comp A)) - conjugate g q) ≤
      ⨅ x : E, f x + g (A x) := by
  have h_pw : ∀ x : E, ∀ q : StrongDual ℝ F,
      -conjugate f (-(q.comp A)) - conjugate g q ≤ f x + g (A x) := by
    intro x q
    have hfx_bot : f x ≠ ⊥ := hf.1 x
    have hgx_bot : g (A x) ≠ ⊥ := hg.1 (A x)
    have hcf_bot : conjugate f (-(q.comp A)) ≠ ⊥ := conjugate_ne_bot _ hf (-(q.comp A))
    have hcg_bot : conjugate g q ≠ ⊥ := conjugate_ne_bot _ hg q
    rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
    · rw [hfx_top, EReal.top_add_of_ne_bot hgx_bot]
      exact le_top
    rcases eq_or_ne (g (A x)) ⊤ with hgx_top | hgx_top
    · rw [hgx_top, EReal.add_top_of_ne_bot hfx_bot]
      exact le_top
    rw [← EReal.neg_add (.inl hcf_bot) (.inr hcg_bot)]
    rcases eq_or_ne (conjugate f (-(q.comp A))) ⊤ with hcf_top | hcf_top
    · rw [hcf_top, EReal.top_add_of_ne_bot hcg_bot]
      exact bot_le
    rcases eq_or_ne (conjugate g q) ⊤ with hcg_top | hcg_top
    · rw [hcg_top, EReal.add_top_of_ne_bot hcf_bot]
      exact bot_le
    lift f x to ℝ using ⟨hfx_top, hfx_bot⟩ with rf hrf
    lift g (A x) to ℝ using ⟨hgx_top, hgx_bot⟩ with rg hrg
    lift conjugate f (-(q.comp A)) to ℝ using ⟨hcf_top, hcf_bot⟩ with cf hcf
    lift conjugate g q to ℝ using ⟨hcg_top, hcg_bot⟩ with cg hcg
    have h_le_cf : ((-(q.comp A)) x : EReal) - (rf : EReal) ≤ (cf : EReal) := by
      rw [hrf, hcf]
      exact le_iSup (fun z => ((-(q.comp A)) z : EReal) - f z) x
    have h_le_cg : (q (A x) : EReal) - (rg : EReal) ≤ (cg : EReal) := by
      rw [hrg, hcg]
      exact le_iSup (fun y => (q y : EReal) - g y) (A x)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h_le_cf h_le_cg
    simp only [neg_apply, ContinuousLinearMap.comp_apply] at h_le_cf
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  exact ⟨h_pw, iSup_le fun q => le_iInf fun x => h_pw x q⟩

/-- **Conjugate of the perturbation function.** For proper `f, g` and bounded linear `A`, the
conjugate of `V(z) = ⨅ x, f x + g (A x + z)` is `conjugate f (-(q.comp A)) + conjugate g q`. -/
theorem fenchel_perturbation_conjugate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (q : StrongDual ℝ F) :
    conjugate (fun z : F => ⨅ x : E, f x + g (A x + z)) q =
      conjugate f (-(q.comp A)) + conjugate g q := by
  unfold conjugate
  have h_step1 :
      (⨆ z : F, (q z : EReal) - (⨅ x : E, f x + g (A x + z))) =
        ⨆ x : E, ⨆ z : F,
          (((-(q.comp A)) x : EReal) - f x) + ((q (A x + z) : EReal) - g (A x + z)) := by
    calc
      (⨆ z : F, (q z : EReal) - (⨅ x : E, f x + g (A x + z))) =
          ⨆ z : F, ⨆ x : E, ((q z : EReal) - (f x + g (A x + z))) := by
        congr 1 with z
        exact coe_sub_iInf (q z) (fun x => f x + g (A x + z))
      _ = ⨆ x : E, ⨆ z : F, ((q z : EReal) - (f x + g (A x + z))) := iSup_comm
      _ = ⨆ x : E, ⨆ z : F,
            (((-(q.comp A)) x : EReal) - f x) + ((q (A x + z) : EReal) - g (A x + z)) := by
        congr 1 with x
        congr 1 with z
        have h_lin : q z = (-(q.comp A)) x + q (A x + z) := by
          simp only [neg_apply, ContinuousLinearMap.comp_apply, map_add]
          ring
        rw [h_lin]
        exact perturbation_integrand_eq rfl rfl (hf.1 x) (hg.1 (A x + z))
  have h_step2 :
      (⨆ x : E, ⨆ z : F,
        (((-(q.comp A)) x : EReal) - f x) + ((q (A x + z) : EReal) - g (A x + z))) =
      (⨆ x : E, ⨆ y : F,
        (((-(q.comp A)) x : EReal) - f x) + ((q y : EReal) - g y)) := by
    congr 1 with x
    exact (Equiv.addLeft (A x)).iSup_comp
      (g := fun y : F => (((-(q.comp A)) x : EReal) - f x) + ((q y : EReal) - g y))
  rw [h_step1, h_step2]
  exact iSup_add_iSup_of_ne_bot
    (fun x => ((-(q.comp A)) x : EReal) - f x)
    (fun y => (q y : EReal) - g y)
    (conjugate_ne_bot _ hf (-(q.comp A)))
    (conjugate_ne_bot _ hg q)

/-- Epigraph convexity of the perturbation value function `V(z) = ⨅ x, f x + g (A x + z)`. -/
private theorem convex_epigraph_perturbation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → EReal} {g : F → EReal} (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (A : E →L[ℝ] F) :
    Convex ℝ {p : F × ℝ | (⨅ x : E, f x + g (A x + p.1)) ≤ (p.2 : EReal)} := by
  let V : F → EReal := fun z => ⨅ x : E, f x + g (A x + z)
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
    have hgx₁_top : g (A x₁ + z₁) < ⊤ := by
      by_contra! h_top
      rw [top_le_iff.mp h_top, EReal.add_top_of_ne_bot (hf.1 _)] at hx₁
      exact not_top_lt hx₁
    have hfx₂_top : f x₂ < ⊤ := by
      by_contra! h_top
      rw [top_le_iff.mp h_top, EReal.top_add_of_ne_bot (hg.1 _)] at hx₂
      exact not_top_lt hx₂
    have hgx₂_top : g (A x₂ + z₂) < ⊤ := by
      by_contra! h_top
      rw [top_le_iff.mp h_top, EReal.add_top_of_ne_bot (hf.1 _)] at hx₂
      exact not_top_lt hx₂
    have hx₁_dom : x₁ ∈ {w | f w < ⊤} := hfx₁_top
    have hx₂_dom : x₂ ∈ {w | f w < ⊤} := hfx₂_top
    have hy₁_dom : A x₁ + z₁ ∈ {y | g y < ⊤} := hgx₁_top
    have hy₂_dom : A x₂ + z₂ ∈ {y | g y < ⊤} := hgx₂_top
    lift f x₁ to ℝ using ⟨hfx₁_top.ne, hf.1 x₁⟩ with rf₁ hrf₁
    lift g (A x₁ + z₁) to ℝ using ⟨hgx₁_top.ne, hg.1 _⟩ with rg₁ hrg₁
    lift f x₂ to ℝ using ⟨hfx₂_top.ne, hf.1 x₂⟩ with rf₂ hrf₂
    lift g (A x₂ + z₂) to ℝ using ⟨hgx₂_top.ne, hg.1 _⟩ with rg₂ hrg₂
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hx₁ hx₂
    let x := a • x₁ + b • x₂
    have hx_dom : x ∈ {w | f w < ⊤} := hfc.1 hx₁_dom hx₂_dom ha hb hab
    have hf_conv : (f x).toReal ≤ a * rf₁ + b * rf₂ := by
      have h := hfc.2 hx₁_dom hx₂_dom ha hb hab
      simpa [x, ← hrf₁, ← hrf₂, smul_eq_mul] using h
    have h_Aw : A x + (a • z₁ + b • z₂) = a • (A x₁ + z₁) + b • (A x₂ + z₂) := by
      simp only [x, map_add, map_smul]
      module
    have hAw_dom : A x + (a • z₁ + b • z₂) ∈ {y | g y < ⊤} := by
      rw [h_Aw]
      exact hgc.1 hy₁_dom hy₂_dom ha hb hab
    have hg_conv : (g (A x + (a • z₁ + b • z₂))).toReal ≤ a * rg₁ + b * rg₂ := by
      rw [h_Aw]
      have h := hgc.2 hy₁_dom hy₂_dom ha hb hab
      simpa [← hrg₁, ← hrg₂, smul_eq_mul] using h
    have hfx_eq : f x = ((f x).toReal : EReal) :=
      (EReal.coe_toReal hx_dom.ne (hf.1 x)).symm
    have hgx_eq : g (A x + (a • z₁ + b • z₂)) = ((g (A x + (a • z₁ + b • z₂))).toReal : EReal) :=
      (EReal.coe_toReal hAw_dom.ne (hg.1 _)).symm
    calc
      V (a • z₁ + b • z₂) ≤ f x + g (A x + (a • z₁ + b • z₂)) :=
        iInf_le (fun w => f w + g (A w + (a • z₁ + b • z₂))) x
      _ = (((f x).toReal + (g (A x + (a • z₁ + b • z₂))).toReal : ℝ) : EReal) := by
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

/-- **Perturbation properness, convexity, and subgradient at zero.** Under the continuity
qualification condition and `⊥ < ⨅ x, f x + g (A x)`, the perturbation function
`V(z) = ⨅ x, f x + g (A x + z)` is proper, convex on `{z | V z < ⊤}`, and has a continuous
linear subgradient at `0`. -/
theorem fenchel_perturbation_proper_convex_supported {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
    let V := fun z : F => ⨅ x : E, f x + g (A x + z)
    IsProper V ∧ ConvexOn ℝ {z | V z < ⊤} (fun z => (V z).toReal) ∧
      (subdifferential V 0).Nonempty := by
  intro V
  obtain ⟨x₀, hfx₀, hgx₀, hcont_g⟩ := hCQ
  lift f x₀ to ℝ using ⟨hfx₀.ne, hf.1 x₀⟩ with rf₀ hrf₀
  lift g (A x₀) to ℝ using ⟨hgx₀.ne, hg.1 (A x₀)⟩ with rg₀ hrg₀
  have h_ev_lt : ∀ᶠ y in 𝓝 (A x₀), g y < ((rg₀ + 1 : ℝ) : EReal) :=
    hcont_g.eventually (eventually_lt_nhds (by rw [← hrg₀, EReal.coe_lt_coe_iff]; linarith))
  obtain ⟨r, hr, hball_g⟩ := Metric.mem_nhds_iff.mp h_ev_lt
  let M : ℝ := rf₀ + (rg₀ + 1)
  have hV_bdd_ball : ∀ z ∈ Metric.ball (0 : F) r, V z ≤ (M : EReal) := by
    intro z hz
    have h_in : A x₀ + z ∈ Metric.ball (A x₀) r := by
      simpa [Metric.mem_ball, dist_self_add_left] using hz
    have hg_le : g (A x₀ + z) ≤ ((rg₀ + 1 : ℝ) : EReal) := (hball_g h_in).le
    calc
      V z ≤ f x₀ + g (A x₀ + z) := iInf_le (fun x => f x + g (A x + z)) x₀
      _ ≤ (rf₀ : EReal) + ((rg₀ + 1 : ℝ) : EReal) := by
        rw [← hrf₀]
        exact add_le_add le_rfl hg_le
      _ = (M : EReal) := by rw [← EReal.coe_add]
  have hV0_eq : V 0 = ⨅ x : E, f x + g (A x) := by
    dsimp [V]
    congr 1 with x
    rw [add_zero]
  have hV0_lt_top : V 0 < ⊤ :=
    lt_of_le_of_lt (hV_bdd_ball 0 (Metric.mem_ball_self hr)) (EReal.coe_lt_top M)
  have hV0_gt_bot : ⊥ < V 0 := hV0_eq.symm ▸ hP
  have hEV_conv : Convex ℝ {p : F × ℝ | V p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_perturbation hf hg hfc hgc A
  have hV_ne_bot : ∀ z : F, V z ≠ ⊥ := by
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
    let z₂ : F := (-(θ / (1 - θ))) • z₁
    have hz₂_ball : z₂ ∈ Metric.ball (0 : F) r := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [z₂]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hθ_pos h1_sub_θ_pos)]
      have h_ratio : θ / (1 - θ) ≤ 2 * θ := by
        rw [div_le_iff₀ h1_sub_θ_pos]
        nlinarith
      calc
        (θ / (1 - θ)) * ‖z₁‖ ≤ (2 * θ) * ‖z₁‖ :=
          mul_le_mul_of_nonneg_right h_ratio (norm_nonneg z₁)
        _ = r * ‖z₁‖ / (‖z₁‖ + r) := by
          dsimp [θ]
          ring
        _ < r := by
          rw [div_lt_iff₀ h_denom]
          exact mul_lt_mul_of_pos_left (lt_add_of_pos_right ‖z₁‖ hr) hr
    lift V 0 to ℝ using ⟨hV0_lt_top.ne, hV0_gt_bot.ne'⟩ with v₀ hv₀
    have hz₂_mem : (z₂, M) ∈ {p : F × ℝ | V p.1 ≤ (p.2 : EReal)} :=
      hV_bdd_ball z₂ hz₂_ball
    let K : ℝ := (v₀ - (1 - θ) * M - 1) / θ
    have hz₁_mem : (z₁, K) ∈ {p : F × ℝ | V p.1 ≤ (p.2 : EReal)} := by
      simp [hz₁_bot]
    have h_comb_z : θ • z₁ + (1 - θ) • z₂ = 0 := by
      dsimp [z₂]
      rw [← mul_smul, ← add_smul]
      have h_coeff : θ + (1 - θ) * -(θ / (1 - θ)) = 0 := by
        have : (1 - θ) * -(θ / (1 - θ)) = -((1 - θ) * (θ / (1 - θ))) := by ring
        rw [this, mul_div_cancel₀ _ h1_sub_θ_pos.ne', add_neg_cancel]
      rw [h_coeff, zero_smul]
    have h_comb :=
      hEV_conv hz₁_mem hz₂_mem hθ_pos.le h1_sub_θ_pos.le (by ring)
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h_comb_z] at h_comb
    have h_K_calc : θ * K + (1 - θ) * M = v₀ - 1 := by
      dsimp [K]
      rw [mul_div_cancel₀ _ hθ_pos.ne']
      ring
    rw [h_K_calc, ← hv₀, EReal.coe_le_coe_iff] at h_comb
    linarith
  have hV_prop : IsProper V := ⟨hV_ne_bot, ⟨0, hV0_lt_top.ne⟩⟩
  have hV_conv : ConvexOn ℝ {z | V z < ⊤} (fun z => (V z).toReal) := by
    refine ⟨?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have h1 : (z₁, (V z₁).toReal) ∈ {p : F × ℝ | V p.1 ≤ (p.2 : EReal)} := by
        simp [EReal.coe_toReal hz₁.ne (hV_ne_bot z₁)]
      have h2 : (z₂, (V z₂).toReal) ∈ {p : F × ℝ | V p.1 ≤ (p.2 : EReal)} := by
        simp [EReal.coe_toReal hz₂.ne (hV_ne_bot z₂)]
      have h_comb := hEV_conv h1 h2 ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h_comb
      exact lt_of_le_of_lt h_comb (EReal.coe_lt_top _)
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have h1 : (z₁, (V z₁).toReal) ∈ {p : F × ℝ | V p.1 ≤ (p.2 : EReal)} := by
        simp [EReal.coe_toReal hz₁.ne (hV_ne_bot z₁)]
      have h2 : (z₂, (V z₂).toReal) ∈ {p : F × ℝ | V p.1 ≤ (p.2 : EReal)} := by
        simp [EReal.coe_toReal hz₂.ne (hV_ne_bot z₂)]
      have h_comb := hEV_conv h1 h2 ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h_comb
      have h_comb_top : V (a • z₁ + b • z₂) < ⊤ :=
        lt_of_le_of_lt h_comb (EReal.coe_lt_top _)
      rw [← EReal.coe_toReal h_comb_top.ne (hV_ne_bot _), EReal.coe_le_coe_iff] at h_comb
      simpa [smul_eq_mul] using h_comb
  exact ⟨hV_prop, hV_conv,
    subdifferential_zero_nonempty_of_bdd_ball hV_prop hEV_conv hV0_lt_top hr hV_bdd_ball⟩

/-- **Fenchel–Rockafellar duality.** Under the continuity qualification condition and
`⊥ < ⨅ x, f x + g (A x)`, the primal infimum is finite, equals the dual supremum, and the dual
problem admits a maximizer `q` with both conjugates finite. -/
theorem fenchel_rockafellar_of_continuousAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
    ∃ (r : ℝ) (q : StrongDual ℝ F),
      (⨅ x, f x + g (A x)) = (r : EReal) ∧
      conjugate f (-(q.comp A)) < ⊤ ∧ conjugate g q < ⊤ ∧
      -conjugate f (-(q.comp A)) - conjugate g q = (r : EReal) ∧
      (∀ q' : StrongDual ℝ F,
        -conjugate f (-(q'.comp A)) - conjugate g q' ≤ (r : EReal)) ∧
      (⨆ q' : StrongDual ℝ F,
        -conjugate f (-(q'.comp A)) - conjugate g q') = (r : EReal) := by
  let V : F → EReal := fun z => ⨅ x : E, f x + g (A x + z)
  obtain ⟨hV_prop, _, ⟨q, hV0_bot, hV0_top, hq_sub⟩⟩ :=
    fenchel_perturbation_proper_convex_supported f g hf hg hfc hgc A hCQ hP
  change V 0 ≠ ⊥ at hV0_bot
  change V 0 ≠ ⊤ at hV0_top
  change ∀ y : F, V 0 + (q (y - 0) : EReal) ≤ V y at hq_sub
  have hV0_eq : V 0 = ⨅ x : E, f x + g (A x) := by
    dsimp [V]
    congr 1 with x
    rw [add_zero]
  lift V 0 to ℝ using ⟨hV0_top, hV0_bot⟩ with r hr
  have h_conj_V : conjugate V q = ((-r : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun z => ?_
      rcases eq_or_ne (V z) ⊤ with hz_top | hz_top
      · rw [hz_top]
        exact bot_le
      have h_sub := hq_sub z
      lift V z to ℝ using ⟨hz_top, hV_prop.1 z⟩ with vz hvz
      rw [sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_sub
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    · have h0 : (q 0 : EReal) - (r : EReal) ≤ conjugate V q := by
        rw [hr]
        exact le_iSup (fun z => (q z : EReal) - V z) 0
      simpa [← EReal.coe_sub] using h0
  have h_sum_eq :
      conjugate f (-(q.comp A)) + conjugate g q = ((-r : ℝ) : EReal) := by
    rw [← fenchel_perturbation_conjugate f g hf hg A q, h_conj_V]
  have hcf_bot : conjugate f (-(q.comp A)) ≠ ⊥ := conjugate_ne_bot _ hf (-(q.comp A))
  have hcg_bot : conjugate g q ≠ ⊥ := conjugate_ne_bot _ hg q
  have hcf_top : conjugate f (-(q.comp A)) < ⊤ := by
    by_contra! h_top
    rw [top_le_iff.mp h_top, EReal.top_add_of_ne_bot hcg_bot] at h_sum_eq
    exact EReal.coe_ne_top _ h_sum_eq.symm
  have hcg_top : conjugate g q < ⊤ := by
    by_contra! h_top
    rw [top_le_iff.mp h_top, EReal.add_top_of_ne_bot hcf_bot] at h_sum_eq
    exact EReal.coe_ne_top _ h_sum_eq.symm
  have h_wd := (fenchel_weak_duality f g hf hg A).2
  rw [← hV0_eq] at h_wd
  have h_le_r : ∀ q' : StrongDual ℝ F,
      -conjugate f (-(q'.comp A)) - conjugate g q' ≤ (r : EReal) := fun q' =>
    (le_iSup (fun q'' : StrongDual ℝ F => -conjugate f (-(q''.comp A)) - conjugate g q'') q').trans
      h_wd
  refine ⟨r, q, hV0_eq.symm, hcf_top, hcg_top, ?_, h_le_r, ?_⟩
  · lift conjugate f (-(q.comp A)) to ℝ using ⟨hcf_top.ne, hcf_bot⟩ with cf hcf
    lift conjugate g q to ℝ using ⟨hcg_top.ne, hcg_bot⟩ with cg hcg
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h_sum_eq
    rw [← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    linarith
  · refine le_antisymm h_wd ?_
    have h_dual_eq_r : -conjugate f (-(q.comp A)) - conjugate g q = (r : EReal) := by
      lift conjugate f (-(q.comp A)) to ℝ using ⟨hcf_top.ne, hcf_bot⟩ with cf hcf
      lift conjugate g q to ℝ using ⟨hcg_top.ne, hcg_bot⟩ with cg hcg
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h_sum_eq
      rw [← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      linarith
    rw [← h_dual_eq_r]
    exact le_iSup (fun q' : StrongDual ℝ F => -conjugate f (-(q'.comp A)) - conjugate g q') q

end AnalysisBase.Convex
