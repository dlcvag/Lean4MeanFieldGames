/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.MaximalMonotoneLinear
import AnalysisBase.Monotone.HilleYosidaUniqueness

/-!
# The Hille–Yosida theorem for maximal monotone linear operators

This module formalizes Theorem 7.4 (Hille–Yosida) of H. Brezis, *Functional Analysis, Sobolev
Spaces and Partial Differential Equations* (Universitext, Springer, 2011), Chapter 7, Section 7.2,
printed pp. 185–189:

* `AnalysisBase.Monotone.hilleYosida`: for a maximal monotone linear operator `A : H →ₗ.[ℝ] H`
  on a real Hilbert space `H` and any `u₀ ∈ D(A)`, there exists a unique solution
  `u ∈ C¹([0, ∞); H) ∩ C([0, ∞); D(A))` of `du/dt + A u = 0` on `[0, ∞)` with `u(0) = u₀`,
  satisfying `‖u(t)‖ ≤ ‖u₀‖` and `‖du/dt(t)‖ = ‖A u(t)‖ ≤ ‖A u₀‖` for all `t ≥ 0`.
-/

open Filter Set Topology
open scoped RealInnerProductSpace

namespace AnalysisBase.Monotone

/-! ### Private helpers: Yosida exponential flow, Lemma 7.1, Cauchy bound, and FTC limit -/

/-- Approximate flow `u_λ(t) = exp(-t A_λ) u₀` solving `du_λ/dt + A_λ u_λ = 0`, `u_λ(0) = u₀`. -/
private noncomputable def yosidaFlow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) (lam : ℝ) (u₀ : H) (t : ℝ) : H :=
  (NormedSpace.exp (t • (-yosidaApprox A lam))) u₀

private lemma yosidaFlow_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) (lam : ℝ) (u₀ : H) :
    yosidaFlow A lam u₀ 0 = u₀ := by
  simp [yosidaFlow]

private lemma yosidaFlow_hasDerivAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →ₗ.[ℝ] H) (lam : ℝ) (u₀ : H) (t : ℝ) :
    HasDerivAt (yosidaFlow A lam u₀) (-(yosidaApprox A lam) (yosidaFlow A lam u₀ t)) t := by
  let B : H →L[ℝ] H := -yosidaApprox A lam
  have hexp : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B))
      (B * NormedSpace.exp (t • B)) t := hasDerivAt_exp_smul_const' B t
  have happ : HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • B)) u₀)
      ((B * NormedSpace.exp (t • B)) u₀) t :=
    (ContinuousLinearMap.apply ℝ H u₀).hasFDerivAt.comp_hasDerivAt t hexp
  exact happ

/-- **Brezis, Lemma 7.1 (p. 186):** if `B : H →L[ℝ] H` is monotone (`0 ≤ ⟪B x, x⟫`) and
`dw/dt + B w = 0` on `[0, ∞)`, then `‖w t‖ ≤ ‖w 0‖` for all `t ≥ 0`. -/
private lemma monotone_clm_flow_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H →L[ℝ] H} (hB : ∀ x : H, 0 ≤ ⟪B x, x⟫)
    {w : ℝ → H} (hw : ∀ t : ℝ, HasDerivAt w (-B (w t)) t) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ‖w t‖ ≤ ‖w 0‖ := by
  let φ : ℝ → ℝ := fun t => ‖w t‖ ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (2 * ⟪-B (w t), w t⟫) t := fun t => by
    have h1 := (hw t).inner ℝ (hw t)
    have hfun : φ = fun s => ⟪w s, w s⟫ := funext fun s => (real_inner_self_eq_norm_sq _).symm
    rw [hfun]
    convert h1 using 1
    rw [real_inner_comm (w t)]
    ring
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hφ_deriv t).deriv, inner_neg_left]
    linarith [hB (w t)]
  intro t ht
  have hsq : ‖w t‖ ^ 2 ≤ ‖w 0‖ ^ 2 := hφ_anti Set.self_mem_Ici ht ht
  nlinarith [norm_nonneg (w t), norm_nonneg (w 0)]

/-- **Brezis, Theorem 7.4, Steps 3–4 (eq. (13)–(14), pp. 187–188):**
Cauchy estimate between solutions `w₁` (for `A_λ`) and `w₂` (for `A_μ`) with the same initial
value `w₁ 0 = w₂ 0` and uniform bound `‖A_λ w₁‖, ‖A_μ w₂‖ ≤ M`. -/
private lemma yosida_cauchy_diff_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A)
    {lam mu M : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hM : 0 ≤ M)
    {w₁ w₂ : ℝ → H}
    (hw₁ : ∀ t : ℝ, HasDerivAt w₁ (-(yosidaApprox A lam) (w₁ t)) t)
    (hw₂ : ∀ t : ℝ, HasDerivAt w₂ (-(yosidaApprox A mu) (w₂ t)) t)
    (h0 : w₁ 0 = w₂ 0)
    (hM₁ : ∀ ⦃t : ℝ⦄, 0 ≤ t → ‖yosidaApprox A lam (w₁ t)‖ ≤ M)
    (hM₂ : ∀ ⦃t : ℝ⦄, 0 ≤ t → ‖yosidaApprox A mu (w₂ t)‖ ≤ M) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ‖w₁ t - w₂ t‖ ^ 2 ≤ 4 * (lam + mu) * t * M ^ 2 := by
  have hprop := hA.yosidaApprox_properties
  have ha1 := hprop.1
  let C : ℝ := 4 * (lam + mu) * M ^ 2
  let ψ : ℝ → ℝ := fun t => ‖w₁ t - w₂ t‖ ^ 2 - C * t
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ (2 * ⟪-(yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t)),
        w₁ t - w₂ t⟫ - C) t := fun t => by
    have hdiff : HasDerivAt (fun s => w₁ s - w₂ s)
        (-(yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t))) t := by
      have := (hw₁ t).sub (hw₂ t)
      convert this using 1; abel
    have hsq : HasDerivAt (fun s => ‖w₁ s - w₂ s‖ ^ 2)
        (2 * ⟪-(yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t)), w₁ t - w₂ t⟫) t := by
      have h1 := hdiff.inner ℝ hdiff
      have hfun : (fun s => ‖w₁ s - w₂ s‖ ^ 2) = fun s => ⟪w₁ s - w₂ s, w₁ s - w₂ s⟫ :=
        funext fun s => (real_inner_self_eq_norm_sq _).symm
      rw [hfun]
      convert h1 using 1
      rw [real_inner_comm (w₁ t - w₂ t)]
      ring
    have hlin : HasDerivAt (fun s : ℝ => C * s) C t := by
      simpa using (hasDerivAt_id t).const_mul C
    exact hsq.sub hlin
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hψ_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hψ_deriv t).deriv, inner_neg_left]
    -- Decompose `w₁ - w₂ = (lam • A_lam w₁ - mu • A_mu w₂) + (J_lam w₁ - J_mu w₂)`.
    obtain ⟨hJ1_dom, hJ1_eq⟩ := ha1 (w₁ t) hlam
    obtain ⟨hJ2_dom, hJ2_eq⟩ := ha1 (w₂ t) hmu
    have hdec1 : w₁ t = lam • yosidaApprox A lam (w₁ t) + monotoneResolvent A lam (w₁ t) := by
      have hsub : w₁ t - monotoneResolvent A lam (w₁ t) = lam • yosidaApprox A lam (w₁ t) :=
        (smul_inv_smul₀ hlam.ne' _).symm
      calc w₁ t = (w₁ t - monotoneResolvent A lam (w₁ t)) + monotoneResolvent A lam (w₁ t) :=
            (sub_add_cancel _ _).symm
        _ = lam • yosidaApprox A lam (w₁ t) + monotoneResolvent A lam (w₁ t) := by rw [hsub]
    have hdec2 : w₂ t = mu • yosidaApprox A mu (w₂ t) + monotoneResolvent A mu (w₂ t) := by
      have hsub : w₂ t - monotoneResolvent A mu (w₂ t) = mu • yosidaApprox A mu (w₂ t) :=
        (smul_inv_smul₀ hmu.ne' _).symm
      calc w₂ t = (w₂ t - monotoneResolvent A mu (w₂ t)) + monotoneResolvent A mu (w₂ t) :=
            (sub_add_cancel _ _).symm
        _ = mu • yosidaApprox A mu (w₂ t) + monotoneResolvent A mu (w₂ t) := by rw [hsub]
    have hmono_term : 0 ≤ ⟪yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t),
        monotoneResolvent A lam (w₁ t) - monotoneResolvent A mu (w₂ t)⟫ := by
      have hdom : monotoneResolvent A lam (w₁ t) - monotoneResolvent A mu (w₂ t) ∈ A.domain :=
        A.domain.sub_mem hJ1_dom hJ2_dom
      have hA_eq : A ⟨monotoneResolvent A lam (w₁ t) - monotoneResolvent A mu (w₂ t), hdom⟩ =
          yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t) := by
        have hsub : (⟨monotoneResolvent A lam (w₁ t) - monotoneResolvent A mu (w₂ t), hdom⟩ :
            A.domain) = ⟨monotoneResolvent A lam (w₁ t), hJ1_dom⟩ -
              ⟨monotoneResolvent A mu (w₂ t), hJ2_dom⟩ := rfl
        rw [hsub]
        have hm : A (⟨monotoneResolvent A lam (w₁ t), hJ1_dom⟩ -
            ⟨monotoneResolvent A mu (w₂ t), hJ2_dom⟩) =
            A ⟨monotoneResolvent A lam (w₁ t), hJ1_dom⟩ -
            A ⟨monotoneResolvent A mu (w₂ t), hJ2_dom⟩ := A.toFun.map_sub _ _
        rw [hm, ← hJ1_eq, ← hJ2_eq]
      rw [← hA_eq]
      exact hA.1 ⟨_, hdom⟩
    have hinner_ge : ⟪yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t),
        lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)⟫ ≤
        ⟪yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t), w₁ t - w₂ t⟫ := by
      have hrew : w₁ t - w₂ t = (lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)) +
          (monotoneResolvent A lam (w₁ t) - monotoneResolvent A mu (w₂ t)) := by
        conv_lhs => rw [hdec1, hdec2]
        abel
      rw [hrew, inner_add_right]
      linarith
    have hcs : |⟪yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t),
        lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)⟫| ≤
        (2 * M) * ((lam + mu) * M) := by
      have h1 : ‖yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t)‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM₁ ht0, hM₂ ht0])
      have h2 : ‖lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)‖ ≤
          (lam + mu) * M := by
        calc ‖lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)‖
            ≤ ‖lam • yosidaApprox A lam (w₁ t)‖ + ‖mu • yosidaApprox A mu (w₂ t)‖ :=
              norm_sub_le _ _
          _ = lam * ‖yosidaApprox A lam (w₁ t)‖ + mu * ‖yosidaApprox A mu (w₂ t)‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hlam, abs_of_pos hmu]
          _ ≤ lam * M + mu * M := by
              linarith [mul_le_mul_of_nonneg_left (hM₁ ht0) hlam.le,
                mul_le_mul_of_nonneg_left (hM₂ ht0) hmu.le]
          _ = (lam + mu) * M := by ring
      calc |⟪yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t),
              lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)⟫|
          ≤ ‖yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t)‖ *
              ‖lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (2 * M) * ((lam + mu) * M) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hlow : -((2 * M) * ((lam + mu) * M)) ≤
        ⟪yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t),
          lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)⟫ := by
      linarith [neg_abs_le ⟪yosidaApprox A lam (w₁ t) - yosidaApprox A mu (w₂ t),
        lam • yosidaApprox A lam (w₁ t) - mu • yosidaApprox A mu (w₂ t)⟫]
    dsimp [C]
    linarith
  intro t ht
  have hle : ψ t ≤ ψ 0 := hψ_anti Set.self_mem_Ici ht ht
  have hψ0 : ψ 0 = 0 := by simp [ψ, h0]
  rw [hψ0] at hle
  dsimp [ψ, C] at hle
  linarith

/-- Uniform limit of derivatives on `[0, ∞)` via the Fundamental Theorem of Calculus:
if `u_k' = w_k` on `[0, ∞)`, `u_k → u` pointwise on `[0, ∞)`, and `w_k → w` uniformly on every
`[0, T]` with `w` continuous on `[0, ∞)`, then `HasDerivWithinAt u (w t) (Ici 0) t` for `t ≥ 0`. -/
private lemma hasDerivWithinAt_of_uniform_limit {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    {uk wk : ℕ → ℝ → H} {u w : ℝ → H}
    (huk_deriv : ∀ k ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt (uk k) (wk k t) (Set.Ici 0) t)
    (hwk_cont : ∀ k, ContinuousOn (wk k) (Set.Ici 0))
    (hu_lim : ∀ ⦃t : ℝ⦄, 0 ≤ t → Tendsto (fun k => uk k t) atTop (𝓝 (u t)))
    (hw_unif : ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖wk k t - w t‖ ≤ ε)
    (hw_cont : ContinuousOn w (Set.Ici 0)) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt u (w t) (Set.Ici 0) t := by
  -- First establish the integral identity `u t - u 0 = ∫ s in 0..t, w s` for all `t ≥ 0`.
  have hint_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t = u 0 + ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    have hk_int : ∀ k : ℕ, uk k t - uk k 0 = ∫ s in (0 : ℝ)..t, wk k s := fun k => by
      have hcont_uk : ContinuousOn (uk k) (Set.Icc 0 t) :=
        fun s hs => (huk_deriv k hs.1).continuousWithinAt.mono (fun _ hx => hx.1)
      have hderiv_uk : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (uk k) (wk k s) s := fun s hs =>
        (huk_deriv k hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      have hint_wk : IntervalIntegrable (wk k) MeasureTheory.volume 0 t :=
        ((hwk_cont k).mono (fun _ (hx : _ ∈ Set.Icc 0 t) => hx.1)).intervalIntegrable_of_Icc ht
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_uk hderiv_uk
        hint_wk).symm
    have hlim_lhs : Tendsto (fun k => uk k t - uk k 0) atTop (𝓝 (u t - u 0)) :=
      (hu_lim ht).sub (hu_lim le_rfl)
    have hlim_rhs : Tendsto (fun k => ∫ s in (0 : ℝ)..t, wk k s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, w s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := ε / (t + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨N, hN⟩ := hw_unif ht δ hδ
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hsub : (∫ s in (0 : ℝ)..t, wk k s) - (∫ s in (0 : ℝ)..t, w s) =
          ∫ s in (0 : ℝ)..t, (wk k s - w s) :=
        (intervalIntegral.integral_sub
          (((hwk_cont k).mono (fun _ (hx : _ ∈ Set.Icc 0 t) => hx.1)).intervalIntegrable_of_Icc ht)
          ((hw_cont.mono (fun _ (hx : _ ∈ Set.Icc 0 t) => hx.1)).intervalIntegrable_of_Icc ht)).symm
      rw [hsub]
      have hbd : ‖∫ s in (0 : ℝ)..t, (wk k s - w s)‖ ≤ δ * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
          rw [Set.uIoc_of_le ht] at hs
          exact hN k hk s ⟨hs.1.le, hs.2⟩
      rw [sub_zero, abs_of_nonneg ht] at hbd
      have hlt : δ * t < ε := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < t + 1)]
        nlinarith
      exact hbd.trans_lt hlt
    have hlim_lhs' : Tendsto (fun k => ∫ s in (0 : ℝ)..t, wk k s) atTop (𝓝 (u t - u 0)) := by
      simpa only [← hk_int] using hlim_lhs
    have heq := tendsto_nhds_unique hlim_lhs' hlim_rhs
    exact eq_add_of_sub_eq' heq
  -- Extend `w` continuously to `ℝ` by `w_ext s = w (max s 0)` and apply FTC.
  let w_ext : ℝ → H := fun s => w (max s 0)
  have hw_ext_cont : Continuous w_ext :=
    hw_cont.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  have hint_ext : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t = u 0 + ∫ s in (0 : ℝ)..t, w_ext s := fun t ht => by
    rw [hint_eq ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    simp [w_ext, max_eq_left hs.1]
  intro t ht
  have hftc : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, w_ext τ) (w_ext t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hw_ext_cont.intervalIntegrable 0 t)
      hw_ext_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hw_ext_cont.continuousAt
  have hadd : HasDerivWithinAt (fun s => u 0 + ∫ τ in (0 : ℝ)..s, w_ext τ) (w t) (Set.Ici 0) t := by
    have h1 := (hftc.const_add (u 0)).hasDerivWithinAt (s := Set.Ici 0)
    simpa [w_ext, max_eq_left ht] using h1
  exact hadd.congr (fun s hs => hint_ext hs) (hint_ext ht)

/-- **Brezis, Theorem 7.4, Steps 2–5 (pp. 186–189):**
existence and bounds for initial data `u₀ ∈ D(A²)` (`u₀ : A.domain` with `A u₀ ∈ A.domain`). -/
private lemma hilleYosida_domain_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A)
    (u₀ : A.domain) (hA2 : A u₀ ∈ A.domain) :
    ∃ (u w : ℝ → H) (hu_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t ∈ A.domain),
      u 0 = (u₀ : H) ∧
      (∀ ⦃t : ℝ⦄ (ht : 0 ≤ t), A ⟨u t, hu_dom ht⟩ = w t) ∧
      ContinuousOn u (Set.Ici 0) ∧
      ContinuousOn w (Set.Ici 0) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt u (-w t) (Set.Ici 0) t) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ‖u t‖ ≤ ‖(u₀ : H)‖) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ‖w t‖ ≤ ‖A u₀‖) := by
  have hres := hA.dense_isClosed_and_resolvent
  have hclosed : IsClosed (A.graph : Set (H × H)) := hres.2.1
  have hprop := hA.yosidaApprox_properties
  have ha1 := hprop.1
  have ha2 := hprop.2.1
  have hb := hprop.2.2.1
  have he := hprop.2.2.2.2.2.1
  -- Sequence `lam k = 1 / (k + 1)` and approximate flows `uk k`, `vk k = -A_{lam k} (uk k)`.
  let lam : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k => by positivity
  let uk : ℕ → ℝ → H := fun k => yosidaFlow A (lam k) (u₀ : H)
  let vk : ℕ → ℝ → H := fun k t => -(yosidaApprox A (lam k)) (uk k t)
  have huk_deriv : ∀ k t, HasDerivAt (uk k) (vk k t) t := fun k t =>
    yosidaFlow_hasDerivAt A (lam k) (u₀ : H) t
  have hvk_deriv : ∀ k t, HasDerivAt (vk k) (-(yosidaApprox A (lam k)) (vk k t)) t := fun k t =>
    (-yosidaApprox A (lam k)).hasFDerivAt.comp_hasDerivAt t (huk_deriv k t)
  -- Step 2: uniform bounds `‖uk k t‖ ≤ ‖u₀‖`, `‖vk k t‖ ≤ ‖A u₀‖`, `‖A_λ (vk k t)‖ ≤ ‖A² u₀‖`.
  have huk_bd : ∀ k ⦃t : ℝ⦄, 0 ≤ t → ‖uk k t‖ ≤ ‖(u₀ : H)‖ := fun k t ht => by
    have h1 := monotone_clm_flow_norm_le (fun x => he x (hlam_pos k)) (huk_deriv k) ht
    simpa [uk, yosidaFlow_zero] using h1
  have hvk_bd : ∀ k ⦃t : ℝ⦄, 0 ≤ t → ‖yosidaApprox A (lam k) (uk k t)‖ ≤ ‖A u₀‖ := fun k t ht => by
    have h1 := monotone_clm_flow_norm_le (fun x => he x (hlam_pos k)) (hvk_deriv k) ht
    have h0 : ‖vk k 0‖ = ‖yosidaApprox A (lam k) (u₀ : H)‖ := by
      simp [vk, uk, yosidaFlow_zero]
    have ht' : ‖vk k t‖ = ‖yosidaApprox A (lam k) (uk k t)‖ := by simp [vk]
    rw [ht', h0] at h1
    exact h1.trans (hb u₀ (hlam_pos k))
  let A2u0 : H := A ⟨A u₀, hA2⟩
  have hAvk_bd : ∀ k ⦃t : ℝ⦄, 0 ≤ t → ‖yosidaApprox A (lam k) (vk k t)‖ ≤ ‖A2u0‖ := fun k t ht => by
    let wk : ℝ → H := fun s => -(yosidaApprox A (lam k)) (vk k s)
    have hwk_deriv : ∀ s, HasDerivAt wk (-(yosidaApprox A (lam k)) (wk s)) s := fun s =>
      (-yosidaApprox A (lam k)).hasFDerivAt.comp_hasDerivAt s (hvk_deriv k s)
    have h1 := monotone_clm_flow_norm_le (fun x => he x (hlam_pos k)) hwk_deriv ht
    have ht' : ‖wk t‖ = ‖yosidaApprox A (lam k) (vk k t)‖ := by simp [wk]
    have h0 : ‖wk 0‖ = ‖yosidaApprox A (lam k) (yosidaApprox A (lam k) (u₀ : H))‖ := by
      simp [wk, vk, uk, yosidaFlow_zero]
    rw [ht', h0] at h1
    -- `A_λ (A_λ u₀) = J_λ (J_λ (A² u₀))` has norm `≤ ‖A² u₀‖`.
    have hnormJ : ‖monotoneResolvent A (lam k)‖ ≤ 1 := (hres.2.2 (hlam_pos k)).2.2.2
    have hAA : yosidaApprox A (lam k) (yosidaApprox A (lam k) (u₀ : H)) =
        monotoneResolvent A (lam k) (monotoneResolvent A (lam k) A2u0) := by
      rw [ha2 u₀ (hlam_pos k)]
      -- `A_λ (J_λ (A u₀)) = J_λ (A (J_λ (A u₀))) = J_λ (A_λ (A u₀)) = J_λ (J_λ (A² u₀))`.
      have hJ_in : monotoneResolvent A (lam k) (A u₀) ∈ A.domain := (ha1 (A u₀) (hlam_pos k)).1
      have hcomm : yosidaApprox A (lam k) (monotoneResolvent A (lam k) (A u₀)) =
          monotoneResolvent A (lam k) (yosidaApprox A (lam k) (A u₀)) := by
        rw [ha2 ⟨monotoneResolvent A (lam k) (A u₀), hJ_in⟩ (hlam_pos k),
          (ha1 (A u₀) (hlam_pos k)).2]
      rw [hcomm, ha2 ⟨A u₀, hA2⟩ (hlam_pos k)]
    rw [hAA] at h1
    calc ‖yosidaApprox A (lam k) (vk k t)‖
        ≤ ‖monotoneResolvent A (lam k) (monotoneResolvent A (lam k) A2u0)‖ := h1
      _ ≤ ‖monotoneResolvent A (lam k)‖ * ‖monotoneResolvent A (lam k) A2u0‖ :=
          (monotoneResolvent A (lam k)).le_opNorm _
      _ ≤ 1 * (‖monotoneResolvent A (lam k)‖ * ‖A2u0‖) :=
          mul_le_mul hnormJ ((monotoneResolvent A (lam k)).le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖A2u0‖) := by
          gcongr
      _ = ‖A2u0‖ := by ring
  -- Step 3: `uk k t` is Cauchy uniformly on `[0, T]`, converging to `u t`.
  have huk_cauchy_sq : ∀ k m ⦃t : ℝ⦄, 0 ≤ t →
      ‖uk k t - uk m t‖ ^ 2 ≤ 4 * (lam k + lam m) * t * ‖A u₀‖ ^ 2 := fun k m t ht =>
    yosida_cauchy_diff_sq hA (hlam_pos k) (hlam_pos m) (norm_nonneg _)
      (huk_deriv k) (huk_deriv m) (by simp [uk, yosidaFlow_zero]) (hvk_bd k) (hvk_bd m) ht
  have huk_conv : ∀ t : ℝ, 0 ≤ t → ∃ x : H, Tendsto (fun k => uk k t) atTop (𝓝 x) := by
    intro t ht
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    let C : ℝ := 4 * t * ‖A u₀‖ ^ 2 + 1
    have hC : 0 < C := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε ^ 2)
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq_norm]
    have hsq := huk_cauchy_sq k m ht
    have hlam_k : lam k < ε ^ 2 / (2 * C) := by
      dsimp [lam]
      rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (ε ^ 2 / (2 * C))⁻¹ = 2 * C / ε ^ 2 := by field_simp [hε.ne', hC.ne']
        _ < (N : ℝ) := hN
        _ < (k : ℝ) + 1 := by linarith
    have hlam_m : lam m < ε ^ 2 / (2 * C) := by
      dsimp [lam]
      rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      calc (ε ^ 2 / (2 * C))⁻¹ = 2 * C / ε ^ 2 := by field_simp [hε.ne', hC.ne']
        _ < (N : ℝ) := hN
        _ < (m : ℝ) + 1 := by linarith
    have hlt_sq : ‖uk k t - uk m t‖ ^ 2 < ε ^ 2 := by
      have h1 : 4 * (lam k + lam m) * t * ‖A u₀‖ ^ 2 ≤ (lam k + lam m) * C := by
        dsimp [C]; nlinarith [hlam_pos k, hlam_pos m]
      have h2 : (lam k + lam m) * C < (ε ^ 2 / C) * C := by
        refine mul_lt_mul_of_pos_right ?_ hC
        have hsum : ε ^ 2 / (2 * C) + ε ^ 2 / (2 * C) = ε ^ 2 / C := by field_simp [hC.ne']; ring
        linarith
      rw [div_mul_cancel₀ _ hC.ne'] at h2
      linarith
    nlinarith [norm_nonneg (uk k t - uk m t)]
  let u : ℝ → H := fun t => if ht : 0 ≤ t then (huk_conv t ht).choose else (u₀ : H)
  have hu_lim : ∀ ⦃t : ℝ⦄, 0 ≤ t → Tendsto (fun k => uk k t) atTop (𝓝 (u t)) := fun t ht => by
    simp only [u, ht, ↓reduceDIte]
    exact (huk_conv t ht).choose_spec
  have hu_unif : ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖uk k t - u t‖ ≤ ε := by
    intro T hT ε hε
    let C : ℝ := 4 * T * ‖A u₀‖ ^ 2 + 1
    have hC : 0 < C := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε ^ 2)
    refine ⟨N, fun k hk t ht => ?_⟩
    have hsq_u : ‖uk k t - u t‖ ^ 2 ≤ 4 * lam k * t * ‖A u₀‖ ^ 2 := by
      have htend_lhs : Tendsto (fun m => ‖uk k t - uk m t‖ ^ 2) atTop (𝓝 (‖uk k t - u t‖ ^ 2)) :=
        (((tendsto_const_nhds.sub (hu_lim ht.1)).norm).pow 2)
      have htend_rhs : Tendsto (fun m => 4 * (lam k + lam m) * t * ‖A u₀‖ ^ 2) atTop
          (𝓝 (4 * (lam k + 0) * t * ‖A u₀‖ ^ 2)) := by
        have hlam0 : Tendsto lam atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        exact (((tendsto_const_nhds.add hlam0).const_mul 4).mul_const t).mul_const (‖A u₀‖ ^ 2)
      rw [add_zero] at htend_rhs
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
        (Filter.Eventually.of_forall fun m => huk_cauchy_sq k m ht.1)
    have hlam_k : lam k < ε ^ 2 / C := by
      dsimp [lam]
      rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (ε ^ 2 / C)⁻¹ = C / ε ^ 2 := by field_simp [hε.ne', hC.ne']
        _ < (N : ℝ) := hN
        _ < (k : ℝ) + 1 := by linarith
    have hle_sq : ‖uk k t - u t‖ ^ 2 ≤ ε ^ 2 := by
      have h4 : 4 * t * ‖A u₀‖ ^ 2 ≤ C := by dsimp [C]; nlinarith [ht.2, sq_nonneg ‖A u₀‖]
      have h1 : 4 * lam k * t * ‖A u₀‖ ^ 2 ≤ lam k * C := by
        have := mul_le_mul_of_nonneg_left h4 (hlam_pos k).le; linarith
      have h2 : lam k * C ≤ (ε ^ 2 / C) * C := mul_le_mul_of_nonneg_right hlam_k.le hC.le
      rw [div_mul_cancel₀ _ hC.ne'] at h2
      linarith
    nlinarith [norm_nonneg (uk k t - u t)]
  -- Step 4: `vk k t` is Cauchy uniformly on `[0, T]`, converging to `-w t`.
  have hvk_cauchy_sq : ∀ k m ⦃t : ℝ⦄, 0 ≤ t →
      ‖vk k t - vk m t‖ ^ 2 ≤ 4 * (lam k + lam m) * t * ‖A2u0‖ ^ 2 +
        2 * ‖yosidaApprox A (lam k) (u₀ : H) - yosidaApprox A (lam m) (u₀ : H)‖ ^ 2 := by
    -- Compare `vk k` and `vk m` directly without requiring `vk k 0 = vk m 0`.
    intro k m t ht
    -- Let `ψ(t) = ‖vk k t - vk m t‖ ^ 2 - 4 * (lam k + lam m) * ‖A2u0‖ ^ 2 * t`,
    -- same derivative estimate as `yosida_cauchy_diff_sq` without requiring `vk k 0 = vk m 0`!
    let C : ℝ := 4 * (lam k + lam m) * ‖A2u0‖ ^ 2
    let ψ : ℝ → ℝ := fun s => ‖vk k s - vk m s‖ ^ 2 - C * s
    have hψ_deriv : ∀ s : ℝ,
        HasDerivAt ψ (2 * ⟪-(yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s)),
          vk k s - vk m s⟫ - C) s := fun s => by
      have hdiff : HasDerivAt (fun τ => vk k τ - vk m τ)
          (-(yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s))) s := by
        have := (hvk_deriv k s).sub (hvk_deriv m s)
        convert this using 1; abel
      have hsq : HasDerivAt (fun τ => ‖vk k τ - vk m τ‖ ^ 2)
          (2 * ⟪-(yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s)),
            vk k s - vk m s⟫) s := by
        have h1 := hdiff.inner ℝ hdiff
        have hfun : (fun τ => ‖vk k τ - vk m τ‖ ^ 2) =
            fun τ => ⟪vk k τ - vk m τ, vk k τ - vk m τ⟫ :=
          funext fun τ => (real_inner_self_eq_norm_sq _).symm
        rw [hfun]; convert h1 using 1; rw [real_inner_comm (vk k s - vk m s)]; ring
      exact hsq.sub (by simpa using (hasDerivAt_id s).const_mul C)
    have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      rw [(hψ_deriv s).deriv, inner_neg_left]
      obtain ⟨hJ1_dom, hJ1_eq⟩ := ha1 (vk k s) (hlam_pos k)
      obtain ⟨hJ2_dom, hJ2_eq⟩ := ha1 (vk m s) (hlam_pos m)
      have hdec1 : vk k s = lam k • yosidaApprox A (lam k) (vk k s) +
          monotoneResolvent A (lam k) (vk k s) := by
        have hsub : vk k s - monotoneResolvent A (lam k) (vk k s) =
            lam k • yosidaApprox A (lam k) (vk k s) :=
          (smul_inv_smul₀ (hlam_pos k).ne' _).symm
        calc vk k s = (vk k s - monotoneResolvent A (lam k) (vk k s)) +
              monotoneResolvent A (lam k) (vk k s) := (sub_add_cancel _ _).symm
          _ = lam k • yosidaApprox A (lam k) (vk k s) +
              monotoneResolvent A (lam k) (vk k s) := by rw [hsub]
      have hdec2 : vk m s = lam m • yosidaApprox A (lam m) (vk m s) +
          monotoneResolvent A (lam m) (vk m s) := by
        have hsub : vk m s - monotoneResolvent A (lam m) (vk m s) =
            lam m • yosidaApprox A (lam m) (vk m s) :=
          (smul_inv_smul₀ (hlam_pos m).ne' _).symm
        calc vk m s = (vk m s - monotoneResolvent A (lam m) (vk m s)) +
              monotoneResolvent A (lam m) (vk m s) := (sub_add_cancel _ _).symm
          _ = lam m • yosidaApprox A (lam m) (vk m s) +
              monotoneResolvent A (lam m) (vk m s) := by rw [hsub]
      have hmono_term : 0 ≤ ⟪yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s),
          monotoneResolvent A (lam k) (vk k s) - monotoneResolvent A (lam m) (vk m s)⟫ := by
        have hdom : monotoneResolvent A (lam k) (vk k s) -
            monotoneResolvent A (lam m) (vk m s) ∈ A.domain := A.domain.sub_mem hJ1_dom hJ2_dom
        have hA_eq : A ⟨monotoneResolvent A (lam k) (vk k s) -
            monotoneResolvent A (lam m) (vk m s), hdom⟩ =
            yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s) := by
          have hsub : (⟨monotoneResolvent A (lam k) (vk k s) -
              monotoneResolvent A (lam m) (vk m s), hdom⟩ : A.domain) =
              ⟨monotoneResolvent A (lam k) (vk k s), hJ1_dom⟩ -
                ⟨monotoneResolvent A (lam m) (vk m s), hJ2_dom⟩ := rfl
          rw [hsub]
          have hm : A (⟨monotoneResolvent A (lam k) (vk k s), hJ1_dom⟩ -
              ⟨monotoneResolvent A (lam m) (vk m s), hJ2_dom⟩) =
              A ⟨monotoneResolvent A (lam k) (vk k s), hJ1_dom⟩ -
              A ⟨monotoneResolvent A (lam m) (vk m s), hJ2_dom⟩ := A.toFun.map_sub _ _
          rw [hm, ← hJ1_eq, ← hJ2_eq]
        rw [← hA_eq]; exact hA.1 ⟨_, hdom⟩
      have hinner_ge : ⟪yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s),
          lam k • yosidaApprox A (lam k) (vk k s) - lam m • yosidaApprox A (lam m) (vk m s)⟫ ≤
          ⟪yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s),
            vk k s - vk m s⟫ := by
        have hrew : vk k s - vk m s =
            (lam k • yosidaApprox A (lam k) (vk k s) - lam m • yosidaApprox A (lam m) (vk m s)) +
            (monotoneResolvent A (lam k) (vk k s) - monotoneResolvent A (lam m) (vk m s)) := by
          conv_lhs => rw [hdec1, hdec2]
          abel
        rw [hrew, inner_add_right]; linarith
      have hcs : |⟪yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s),
          lam k • yosidaApprox A (lam k) (vk k s) - lam m • yosidaApprox A (lam m) (vk m s)⟫| ≤
          (2 * ‖A2u0‖) * ((lam k + lam m) * ‖A2u0‖) := by
        have h1 : ‖yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s)‖ ≤
            2 * ‖A2u0‖ := (norm_sub_le _ _).trans (by linarith [hAvk_bd k hs0, hAvk_bd m hs0])
        have h2 : ‖lam k • yosidaApprox A (lam k) (vk k s) -
            lam m • yosidaApprox A (lam m) (vk m s)‖ ≤ (lam k + lam m) * ‖A2u0‖ := by
          calc ‖lam k • yosidaApprox A (lam k) (vk k s) -
                  lam m • yosidaApprox A (lam m) (vk m s)‖
              ≤ ‖lam k • yosidaApprox A (lam k) (vk k s)‖ +
                  ‖lam m • yosidaApprox A (lam m) (vk m s)‖ := norm_sub_le _ _
            _ = lam k * ‖yosidaApprox A (lam k) (vk k s)‖ +
                  lam m * ‖yosidaApprox A (lam m) (vk m s)‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_pos (hlam_pos k), abs_of_pos (hlam_pos m)]
            _ ≤ lam k * ‖A2u0‖ + lam m * ‖A2u0‖ := by
                linarith [mul_le_mul_of_nonneg_left (hAvk_bd k hs0) (hlam_pos k).le,
                  mul_le_mul_of_nonneg_left (hAvk_bd m hs0) (hlam_pos m).le]
            _ = (lam k + lam m) * ‖A2u0‖ := by ring
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      have hlow : -((2 * ‖A2u0‖) * ((lam k + lam m) * ‖A2u0‖)) ≤
          ⟪yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s),
            lam k • yosidaApprox A (lam k) (vk k s) - lam m • yosidaApprox A (lam m) (vk m s)⟫ := by
        linarith [neg_abs_le ⟪yosidaApprox A (lam k) (vk k s) - yosidaApprox A (lam m) (vk m s),
          lam k • yosidaApprox A (lam k) (vk k s) - lam m • yosidaApprox A (lam m) (vk m s)⟫]
      dsimp [C]; linarith
    have hle : ψ t ≤ ψ 0 := hψ_anti Set.self_mem_Ici ht ht
    have hψ0 : ψ 0 = ‖yosidaApprox A (lam k) (u₀ : H) - yosidaApprox A (lam m) (u₀ : H)‖ ^ 2 := by
      have : vk k 0 - vk m 0 = -(yosidaApprox A (lam k) (u₀ : H) -
          yosidaApprox A (lam m) (u₀ : H)) := by simp [vk, uk, yosidaFlow_zero]; abel
      simp only [ψ, mul_zero, sub_zero, this, norm_neg]
    rw [hψ0] at hle
    dsimp [ψ, C] at hle
    nlinarith [sq_nonneg ‖yosidaApprox A (lam k) (u₀ : H) - yosidaApprox A (lam m) (u₀ : H)‖]
  -- Since `A_{lam k} u₀ → A u₀` by Prop 7.2(d), `vk k t` is Cauchy uniformly on `[0, T]`.
  have hAu0_tend : Tendsto (fun k => yosidaApprox A (lam k) (u₀ : H)) atTop (𝓝 (A u₀)) := by
    have hlam_gt : Tendsto lam atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall hlam_pos)
    exact (hprop.2.2.2.2.1 u₀).comp hlam_gt
  have hvk_conv : ∀ t : ℝ, 0 ≤ t → ∃ x : H, Tendsto (fun k => vk k t) atTop (𝓝 x) := by
    intro t ht
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    let C : ℝ := 4 * t * ‖A2u0‖ ^ 2 + 1
    have hC : 0 < C := by positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * C / ε ^ 2)
    have hcauchy0 := hAu0_tend.cauchySeq
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hcauchy0 (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun k hk m hm => ?_⟩
    rw [dist_eq_norm]
    have hsq := hvk_cauchy_sq k m ht
    have hlam_k : lam k < ε ^ 2 / (4 * C) := by
      dsimp [lam]
      rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : (N₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hk
      calc (ε ^ 2 / (4 * C))⁻¹ = 4 * C / ε ^ 2 := by field_simp [hε.ne', hC.ne']
        _ < (N₁ : ℝ) := hN₁
        _ < (k : ℝ) + 1 := by linarith
    have hlam_m : lam m < ε ^ 2 / (4 * C) := by
      dsimp [lam]
      rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : (N₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hm
      calc (ε ^ 2 / (4 * C))⁻¹ = 4 * C / ε ^ 2 := by field_simp [hε.ne', hC.ne']
        _ < (N₁ : ℝ) := hN₁
        _ < (m : ℝ) + 1 := by linarith
    have h0_lt : ‖yosidaApprox A (lam k) (u₀ : H) - yosidaApprox A (lam m) (u₀ : H)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₂ k ((le_max_right N₁ N₂).trans hk) m
        ((le_max_right N₁ N₂).trans hm)
    have h0_sq : ‖yosidaApprox A (lam k) (u₀ : H) - yosidaApprox A (lam m) (u₀ : H)‖ ^ 2 <
        ε ^ 2 / 4 := by
      have : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
      rw [← this]
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact h0_lt)
    have h1 : 4 * (lam k + lam m) * t * ‖A2u0‖ ^ 2 ≤ (lam k + lam m) * C := by
      dsimp [C]; nlinarith [hlam_pos k, hlam_pos m]
    have h2 : (lam k + lam m) * C < (ε ^ 2 / (2 * C)) * C := by
      refine mul_lt_mul_of_pos_right ?_ hC
      have hsum : ε ^ 2 / (4 * C) + ε ^ 2 / (4 * C) = ε ^ 2 / (2 * C) := by
        field_simp [hC.ne']; ring
      linarith
    have h3 : (ε ^ 2 / (2 * C)) * C = ε ^ 2 / 2 := by field_simp [hC.ne']
    rw [h3] at h2
    have hlt_sq : ‖vk k t - vk m t‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg (vk k t - vk m t)]
  let v : ℝ → H := fun t => if ht : 0 ≤ t then (hvk_conv t ht).choose else -A u₀
  let w : ℝ → H := fun t => -v t
  have hv_lim : ∀ ⦃t : ℝ⦄, 0 ≤ t → Tendsto (fun k => vk k t) atTop (𝓝 (v t)) := fun t ht => by
    simp only [v, ht, ↓reduceDIte]
    exact (hvk_conv t ht).choose_spec
  have hv_unif : ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖vk k t - v t‖ ≤ ε := by
    intro T hT ε hε
    let C : ℝ := 4 * T * ‖A2u0‖ ^ 2 + 1
    have hC : 0 < C := by positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε ^ 2)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hAu0_tend (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun k hk t ht => ?_⟩
    have hsq_v : ‖vk k t - v t‖ ^ 2 ≤
        4 * lam k * t * ‖A2u0‖ ^ 2 + 2 * ‖yosidaApprox A (lam k) (u₀ : H) - A u₀‖ ^ 2 := by
      have htend_lhs : Tendsto (fun m => ‖vk k t - vk m t‖ ^ 2) atTop (𝓝 (‖vk k t - v t‖ ^ 2)) :=
        ((tendsto_const_nhds.sub (hv_lim ht.1)).norm).pow 2
      have htend_rhs : Tendsto (fun m => 4 * (lam k + lam m) * t * ‖A2u0‖ ^ 2 +
          2 * ‖yosidaApprox A (lam k) (u₀ : H) - yosidaApprox A (lam m) (u₀ : H)‖ ^ 2) atTop
          (𝓝 (4 * (lam k + 0) * t * ‖A2u0‖ ^ 2 +
            2 * ‖yosidaApprox A (lam k) (u₀ : H) - A u₀‖ ^ 2)) := by
        have hlam0 : Tendsto lam atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hpart1 : Tendsto (fun m => 4 * (lam k + lam m) * t * ‖A2u0‖ ^ 2) atTop
            (𝓝 (4 * (lam k + 0) * t * ‖A2u0‖ ^ 2)) :=
          (((tendsto_const_nhds.add hlam0).const_mul 4).mul_const t).mul_const (‖A2u0‖ ^ 2)
        have hpart2 : Tendsto (fun m =>
            2 * ‖yosidaApprox A (lam k) (u₀ : H) - yosidaApprox A (lam m) (u₀ : H)‖ ^ 2) atTop
            (𝓝 (2 * ‖yosidaApprox A (lam k) (u₀ : H) - A u₀‖ ^ 2)) :=
          (((tendsto_const_nhds.sub hAu0_tend).norm).pow 2).const_mul 2
        exact hpart1.add hpart2
      rw [add_zero] at htend_rhs
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
        (Filter.Eventually.of_forall fun m => hvk_cauchy_sq k m ht.1)
    have hlam_k : lam k < ε ^ 2 / (2 * C) := by
      dsimp [lam]
      rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : (N₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hk
      calc (ε ^ 2 / (2 * C))⁻¹ = 2 * C / ε ^ 2 := by field_simp [hε.ne', hC.ne']
        _ < (N₁ : ℝ) := hN₁
        _ < (k : ℝ) + 1 := by linarith
    have h0_lt : ‖yosidaApprox A (lam k) (u₀ : H) - A u₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₂ k ((le_max_right N₁ N₂).trans hk)
    have h0_sq : ‖yosidaApprox A (lam k) (u₀ : H) - A u₀‖ ^ 2 ≤ ε ^ 2 / 4 := by
      have : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
      rw [← this]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact h0_lt.le)
    have h4 : 4 * t * ‖A2u0‖ ^ 2 ≤ C := by dsimp [C]; nlinarith [ht.2, sq_nonneg ‖A2u0‖]
    have h1 : 4 * lam k * t * ‖A2u0‖ ^ 2 ≤ lam k * C := by
      have := mul_le_mul_of_nonneg_left h4 (hlam_pos k).le; linarith
    have h2 : lam k * C ≤ (ε ^ 2 / (2 * C)) * C := mul_le_mul_of_nonneg_right hlam_k.le hC.le
    have h3 : (ε ^ 2 / (2 * C)) * C = ε ^ 2 / 2 := by field_simp [hC.ne']
    rw [h3] at h2
    have hle_sq : ‖vk k t - v t‖ ^ 2 ≤ ε ^ 2 := by linarith
    nlinarith [norm_nonneg (vk k t - v t)]
  -- Step 5: continuity of `u` and `w`, `u' = -w`, closedness of `A`, and bounds.
  have hv_cont : ContinuousOn v (Set.Ici 0) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ht0 : 0 ≤ t := ht
    obtain ⟨N, hN⟩ := hv_unif (show (0 : ℝ) ≤ t + 1 by linarith) (ε / 3) (by positivity)
    have hcontN : ContinuousAt (vk N) t := (hvk_deriv N t).continuousAt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcontN (ε / 3) (by positivity)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs hst => ?_⟩
    have hs_le : s ≤ t + 1 := by
      have : |s - t| < 1 := by simpa [Real.dist_eq] using hst.trans_le (min_le_right δ 1)
      linarith [(abs_lt.mp this).2]
    have h1 := hN N le_rfl s ⟨hs, hs_le⟩
    have h2 : ‖vk N s - vk N t‖ < ε / 3 := by
      simpa [dist_eq_norm] using hδ_lt (hst.trans_le (min_le_left δ 1))
    have h3 := hN N le_rfl t ⟨ht, by linarith⟩
    rw [dist_eq_norm]
    calc ‖v s - v t‖ = ‖(v s - vk N s) + (vk N s - vk N t) + (vk N t - v t)‖ := by abel_nf
      _ ≤ ‖v s - vk N s‖ + ‖vk N s - vk N t‖ + ‖vk N t - v t‖ := norm_add₃_le
      _ = ‖vk N s - v s‖ + ‖vk N s - vk N t‖ + ‖vk N t - v t‖ := by rw [norm_sub_rev]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hw_cont : ContinuousOn w (Set.Ici 0) := hv_cont.neg
  have hu_deriv : ∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt u (v t) (Set.Ici 0) t :=
    hasDerivWithinAt_of_uniform_limit (fun k t _ => (huk_deriv k t).hasDerivWithinAt)
      (fun k t _ => (hvk_deriv k t).continuousAt.continuousWithinAt) hu_lim hv_unif hv_cont
  have hu_cont : ContinuousOn u (Set.Ici 0) := fun t ht => (hu_deriv ht).continuousWithinAt
  have hu_graph : ∀ ⦃t : ℝ⦄, 0 ≤ t → (u t, w t) ∈ A.graph := by
    intro t ht
    have hmem : ∀ k : ℕ, (monotoneResolvent A (lam k) (uk k t),
        yosidaApprox A (lam k) (uk k t)) ∈ (A.graph : Set (H × H)) := fun k => by
      obtain ⟨hdom, heq⟩ := ha1 (uk k t) (hlam_pos k)
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      exact ⟨⟨_, hdom⟩, rfl, heq.symm⟩
    have htend1 : Tendsto (fun k => monotoneResolvent A (lam k) (uk k t)) atTop (𝓝 (u t)) := by
      have hdiff0 : Tendsto (fun k => monotoneResolvent A (lam k) (uk k t) - uk k t)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd : ∀ k : ℕ, ‖monotoneResolvent A (lam k) (uk k t) - uk k t‖ ≤ lam k * ‖A u₀‖ :=
          fun k => by
            have hsub : uk k t - monotoneResolvent A (lam k) (uk k t) =
                lam k • yosidaApprox A (lam k) (uk k t) :=
              (smul_inv_smul₀ (hlam_pos k).ne' _).symm
            rw [norm_sub_rev, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (hlam_pos k)]
            exact mul_le_mul_of_nonneg_left (hvk_bd k ht) (hlam_pos k).le
        have hhi : Tendsto (fun k => lam k * ‖A u₀‖) atTop (𝓝 (0 * ‖A u₀‖)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖A u₀‖
        rw [zero_mul] at hhi
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
          (fun _ => norm_nonneg _) hbd
      have hsum := hdiff0.add (hu_lim ht)
      simpa only [sub_add_cancel, zero_add] using hsum
    have htend2 : Tendsto (fun k => yosidaApprox A (lam k) (uk k t)) atTop (𝓝 (w t)) := by
      have h1 := (hv_lim ht).neg
      simpa [vk, w] using h1
    exact hclosed.mem_of_tendsto (htend1.prodMk_nhds htend2) (Filter.Eventually.of_forall hmem)
  have hu_dom_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t := fun t ht => by
    have hmem := hu_graph ht
    rw [LinearPMap.mem_graph_iff] at hmem
    obtain ⟨x, hx1, hx2⟩ := hmem
    dsimp only at hx1 hx2
    refine ⟨hx1 ▸ x.2, ?_⟩
    have : (⟨u t, hx1 ▸ x.2⟩ : A.domain) = x := Subtype.ext hx1.symm
    rw [this, hx2]
  have hu_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t ∈ A.domain := fun t ht => (hu_dom_eq ht).1
  refine ⟨u, w, hu_dom, ?_, ?_, hu_cont, hw_cont, ?_, ?_, ?_⟩
  · have h0 := hu_lim le_rfl
    have hconst : (fun k => uk k 0) = fun _ => (u₀ : H) := funext fun k => yosidaFlow_zero _ _ _
    rw [hconst] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  · intro t ht
    exact (hu_dom_eq ht).2
  · intro t ht
    simpa [w] using hu_deriv ht
  · intro t ht
    exact le_of_tendsto (hu_lim ht).norm (Filter.Eventually.of_forall fun k => huk_bd k ht)
  · intro t ht
    have htend : Tendsto (fun k => ‖yosidaApprox A (lam k) (uk k t)‖) atTop (𝓝 ‖w t‖) := by
      have h1 := (hv_lim ht).neg.norm
      simpa [vk, w] using h1
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun k => hvk_bd k ht)

/-! ### Main result: Brezis Theorem 7.4 (Hille–Yosida) -/

/-- **Brezis, Theorem 7.4 (Hille–Yosida, pp. 185–189):**
let `H` be a real Hilbert space, `A : H →ₗ.[ℝ] H` a maximal monotone linear operator, and
`u₀ ∈ D(A)`. Then there exists a unique solution `u ∈ C¹([0, ∞); H) ∩ C([0, ∞); D(A))` of
`du/dt + A u = 0` on `[0, ∞)` with `u 0 = u₀`, represented as a pair `(u, w)` with `w t = A (u t)`,
both `u` and `w` continuous on `[0, ∞)`, `HasDerivWithinAt u (-w t) (Ici 0) t` for all `t ≥ 0`,
and satisfying `‖u t‖ ≤ ‖u₀‖` and `‖A (u t)‖ ≤ ‖A u₀‖` for all `t ≥ 0`. -/
theorem hilleYosida {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) (u₀ : A.domain) :
    ∃ (u w : ℝ → H) (hu_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t ∈ A.domain),
      u 0 = (u₀ : H) ∧
      (∀ ⦃t : ℝ⦄ (ht : 0 ≤ t), A ⟨u t, hu_dom ht⟩ = w t) ∧
      ContinuousOn u (Set.Ici 0) ∧
      ContinuousOn w (Set.Ici 0) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt u (-w t) (Set.Ici 0) t) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ‖u t‖ ≤ ‖(u₀ : H)‖) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ‖w t‖ ≤ ‖A u₀‖) ∧
      (∀ (v : ℝ → H) (hv_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → v t ∈ A.domain),
        v 0 = (u₀ : H) →
        (∀ ⦃t : ℝ⦄ (ht : 0 ≤ t), HasDerivWithinAt v (-(A ⟨v t, hv_dom ht⟩)) (Set.Ici 0) t) →
        ∀ ⦃t : ℝ⦄, 0 ≤ t → v t = u t) := by
  -- Step 6 (Lemma 7.2, p. 189): approximate `u₀ ∈ D(A)` by `u_{0,k} = J_{1/(k+1)} u₀ ∈ D(A²)`.
  have hres := hA.dense_isClosed_and_resolvent
  have hclosed : IsClosed (A.graph : Set (H × H)) := hres.2.1
  have hprop := hA.yosidaApprox_properties
  let lam : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k => by positivity
  have hlam_gt : Tendsto lam atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall hlam_pos)
  let u0k : ℕ → A.domain := fun k =>
    ⟨monotoneResolvent A (lam k) (u₀ : H), (hprop.1 (u₀ : H) (hlam_pos k)).1⟩
  have hA2k : ∀ k : ℕ, A (u0k k) ∈ A.domain := fun k => by
    have h1 : A (u0k k) = yosidaApprox A (lam k) (u₀ : H) :=
      (hprop.1 (u₀ : H) (hlam_pos k)).2.symm
    have h2 : yosidaApprox A (lam k) (u₀ : H) =
        (lam k)⁻¹ • ((u₀ : H) - (u0k k : H)) := rfl
    rw [h1, h2]
    exact A.domain.smul_mem _ (A.domain.sub_mem u₀.2 (u0k k).2)
  have hu0k_tend : Tendsto (fun k => (u0k k : H)) atTop (𝓝 (u₀ : H)) :=
    (hprop.2.2.2.1 (u₀ : H)).comp hlam_gt
  have hAu0k_tend : Tendsto (fun k => A (u0k k)) atTop (𝓝 (A u₀)) := by
    have heq : (fun k => A (u0k k)) = fun k => yosidaApprox A (lam k) (u₀ : H) :=
      funext fun k => (hprop.1 (u₀ : H) (hlam_pos k)).2.symm
    rw [heq]
    exact (hprop.2.2.2.2.1 u₀).comp hlam_gt
  -- Apply Steps 2–5 to each `u0k k ∈ D(A²)`.
  have hstep5 := fun k => hilleYosida_domain_sq hA (u0k k) (hA2k k)
  choose uk wk huk_dom huk0 hwk_eq huk_cont hwk_cont huk_deriv huk_bd hwk_bd using hstep5
  -- Uniform Cauchy bounds on `[0, ∞)` using uniqueness for the difference `uk k - uk m`.
  have hdiff_bd : ∀ k m ⦃t : ℝ⦄, 0 ≤ t →
      ‖uk k t - uk m t‖ ≤ ‖(u0k k : H) - (u0k m : H)‖ ∧
      ‖wk k t - wk m t‖ ≤ ‖A (u0k k) - A (u0k m)‖ := by
    intro k m t ht
    have hAsub : ∀ x y : A.domain, A (x - y) = A x - A y := fun x y => A.toFun.map_sub x y
    have hA2_diff : A (u0k k - u0k m) ∈ A.domain := by
      rw [hAsub]; exact A.domain.sub_mem (hA2k k) (hA2k m)
    obtain ⟨d, wd, hd_dom, hd0, hwd_eq, _, _, hd_deriv, hd_bd, hwd_bd⟩ :=
      hilleYosida_domain_sq hA (u0k k - u0k m) hA2_diff
    have hdiff_dom : ∀ ⦃s : ℝ⦄, 0 ≤ s → uk k s - uk m s ∈ A.domain := fun s hs =>
      A.domain.sub_mem (huk_dom k hs) (huk_dom m hs)
    have hdiff_deriv : ∀ ⦃s : ℝ⦄ (hs : 0 ≤ s),
        HasDerivWithinAt (fun τ => uk k τ - uk m τ)
          (-(A ⟨uk k s - uk m s, hdiff_dom hs⟩)) (Set.Ici 0) s := fun s hs => by
      have h1 := (huk_deriv k hs).sub (huk_deriv m hs)
      have hlin : A ⟨uk k s - uk m s, hdiff_dom hs⟩ = wk k s - wk m s := by
        have : (⟨uk k s - uk m s, hdiff_dom hs⟩ : A.domain) =
            ⟨uk k s, huk_dom k hs⟩ - ⟨uk m s, huk_dom m hs⟩ := rfl
        rw [this, hAsub, hwk_eq k hs, hwk_eq m hs]
      rw [hlin]
      convert h1 using 1; abel
    have hd_deriv' : ∀ ⦃s : ℝ⦄ (hs : 0 ≤ s),
        HasDerivWithinAt d (-(A ⟨d s, hd_dom hs⟩)) (Set.Ici 0) s := fun s hs => by
      rw [hwd_eq hs]; exact hd_deriv hs
    have heq_t : uk k t - uk m t = d t :=
      hilleYosida_unique hA.1 hdiff_dom hdiff_deriv hd_dom hd_deriv'
        (by rw [huk0 k, huk0 m, hd0]; rfl) ht
    have hweq_t : wk k t - wk m t = wd t := by
      rw [← hwk_eq k ht, ← hwk_eq m ht, ← hwd_eq ht]
      have hsub : (⟨d t, hd_dom ht⟩ : A.domain) =
          ⟨uk k t, huk_dom k ht⟩ - ⟨uk m t, huk_dom m ht⟩ := Subtype.ext heq_t.symm
      rw [hsub, hAsub]
    rw [heq_t, hweq_t]
    exact ⟨hd_bd ht, by rw [← hAsub]; exact hwd_bd ht⟩
  -- `uk k` and `wk k` converge uniformly on `[0, ∞)`.
  have hu_conv : ∀ t : ℝ, 0 ≤ t → ∃ x : H, Tendsto (fun k => uk k t) atTop (𝓝 x) := fun t ht => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu0k_tend.cauchySeq ε hε
    exact ⟨N, fun k hk m hm => by
      rw [dist_eq_norm]
      exact (hdiff_bd k m ht).1.trans_lt (by simpa [dist_eq_norm] using hN k hk m hm)⟩
  have hw_conv : ∀ t : ℝ, 0 ≤ t → ∃ x : H, Tendsto (fun k => wk k t) atTop (𝓝 x) := fun t ht => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hAu0k_tend.cauchySeq ε hε
    exact ⟨N, fun k hk m hm => by
      rw [dist_eq_norm]
      exact (hdiff_bd k m ht).2.trans_lt (by simpa [dist_eq_norm] using hN k hk m hm)⟩
  let u : ℝ → H := fun t => if ht : 0 ≤ t then (hu_conv t ht).choose else (u₀ : H)
  let w : ℝ → H := fun t => if ht : 0 ≤ t then (hw_conv t ht).choose else A u₀
  have hu_lim : ∀ ⦃t : ℝ⦄, 0 ≤ t → Tendsto (fun k => uk k t) atTop (𝓝 (u t)) := fun t ht => by
    simp only [u, ht, ↓reduceDIte]; exact (hu_conv t ht).choose_spec
  have hw_lim : ∀ ⦃t : ℝ⦄, 0 ≤ t → Tendsto (fun k => wk k t) atTop (𝓝 (w t)) := fun t ht => by
    simp only [w, ht, ↓reduceDIte]; exact (hw_conv t ht).choose_spec
  have hw_unif : ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖(-wk k t) - (-w t)‖ ≤ ε := by
    intro T _ ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hAu0k_tend (ε / 2) (by positivity)
    refine ⟨N, fun k hk t ht => ?_⟩
    have hle : ‖wk k t - w t‖ ≤ ‖A (u0k k) - A u₀‖ := by
      have htend_l : Tendsto (fun m => ‖wk k t - wk m t‖) atTop (𝓝 ‖wk k t - w t‖) :=
        (tendsto_const_nhds.sub (hw_lim ht.1)).norm
      have htend_r : Tendsto (fun m => ‖A (u0k k) - A (u0k m)‖) atTop (𝓝 ‖A (u0k k) - A u₀‖) :=
        (tendsto_const_nhds.sub hAu0k_tend).norm
      exact le_of_tendsto_of_tendsto htend_l htend_r
        (Filter.Eventually.of_forall fun m => (hdiff_bd k m ht.1).2)
    have h1 : ‖A (u0k k) - A u₀‖ < ε / 2 := by simpa [dist_eq_norm] using hN k hk
    have hneg : ‖(-wk k t) - (-w t)‖ = ‖wk k t - w t‖ := by
      rw [show (-wk k t) - (-w t) = -(wk k t - w t) by abel, norm_neg]
    rw [hneg]
    linarith
  have hw_cont : ContinuousOn w (Set.Ici 0) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ht0 : 0 ≤ t := ht
    obtain ⟨N, hN⟩ := hw_unif (show (0 : ℝ) ≤ t + 1 by linarith) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp (hwk_cont N t ht) (ε / 3)
      (by positivity)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs hst => ?_⟩
    have hs_le : s ≤ t + 1 := by
      have : |s - t| < 1 := by simpa [Real.dist_eq] using hst.trans_le (min_le_right δ 1)
      linarith [(abs_lt.mp this).2]
    have h1 : ‖wk N s - w s‖ ≤ ε / 3 := by
      have := hN N le_rfl s ⟨hs, hs_le⟩
      rwa [show (-wk N s) - (-w s) = -(wk N s - w s) by abel, norm_neg] at this
    have h2 : ‖wk N s - wk N t‖ < ε / 3 := by
      simpa [dist_eq_norm] using hδ_lt hs (hst.trans_le (min_le_left δ 1))
    have h3 : ‖wk N t - w t‖ ≤ ε / 3 := by
      have := hN N le_rfl t ⟨ht, by linarith⟩
      rwa [show (-wk N t) - (-w t) = -(wk N t - w t) by abel, norm_neg] at this
    rw [dist_eq_norm]
    calc ‖w s - w t‖ = ‖(w s - wk N s) + (wk N s - wk N t) + (wk N t - w t)‖ := by abel_nf
      _ ≤ ‖w s - wk N s‖ + ‖wk N s - wk N t‖ + ‖wk N t - w t‖ := norm_add₃_le
      _ = ‖wk N s - w s‖ + ‖wk N s - wk N t‖ + ‖wk N t - w t‖ := by rw [norm_sub_rev]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hu_deriv : ∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt u (-w t) (Set.Ici 0) t :=
    hasDerivWithinAt_of_uniform_limit (uk := uk) (wk := fun k t => -wk k t) (u := u)
      (w := fun t => -w t) (fun k t ht => huk_deriv k ht) (fun k => (hwk_cont k).neg)
      hu_lim hw_unif hw_cont.neg
  have hu_cont : ContinuousOn u (Set.Ici 0) := fun t ht => (hu_deriv ht).continuousWithinAt
  have hu_graph : ∀ ⦃t : ℝ⦄, 0 ≤ t → (u t, w t) ∈ A.graph := fun t ht =>
    hclosed.mem_of_tendsto ((hu_lim ht).prodMk_nhds (hw_lim ht))
      (Filter.Eventually.of_forall fun k => by
        rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
        exact ⟨⟨uk k t, huk_dom k ht⟩, rfl, hwk_eq k ht⟩)
  have hu_dom_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t := fun t ht => by
    have hmem := hu_graph ht
    rw [LinearPMap.mem_graph_iff] at hmem
    obtain ⟨x, hx1, hx2⟩ := hmem
    dsimp only at hx1 hx2
    refine ⟨hx1 ▸ x.2, ?_⟩
    have : (⟨u t, hx1 ▸ x.2⟩ : A.domain) = x := Subtype.ext hx1.symm
    rw [this, hx2]
  have hu_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t ∈ A.domain := fun t ht => (hu_dom_eq ht).1
  have hu0 : u 0 = (u₀ : H) := by
    have h1 := hu_lim le_rfl
    have h2 : (fun k => uk k 0) = fun k => (u0k k : H) := funext huk0
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hu0k_tend
  refine ⟨u, w, hu_dom, hu0, fun t ht => (hu_dom_eq ht).2, hu_cont, hw_cont, hu_deriv,
    ?_, ?_, ?_⟩
  · intro t ht
    exact le_of_tendsto_of_tendsto (hu_lim ht).norm hu0k_tend.norm
      (Filter.Eventually.of_forall fun k => huk_bd k ht)
  · intro t ht
    exact le_of_tendsto_of_tendsto (hw_lim ht).norm hAu0k_tend.norm
      (Filter.Eventually.of_forall fun k => hwk_bd k ht)
  · intro v hv_dom hv0 hv_deriv t ht
    have hu_deriv' : ∀ ⦃s : ℝ⦄ (hs : 0 ≤ s),
        HasDerivWithinAt u (-(A ⟨u s, hu_dom hs⟩)) (Set.Ici 0) s := fun s hs => by
      rw [(hu_dom_eq hs).2]; exact hu_deriv hs
    exact hilleYosida_unique hA.1 hv_dom hv_deriv hu_dom hu_deriv' (hv0.trans hu0.symm) ht

end AnalysisBase.Monotone
