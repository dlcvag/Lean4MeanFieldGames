/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.PerronCauchyExistenceFamily

/-!
# Existence for the Cauchy problem by Perron's method: the supersolution property

Second file of the existence proof of Theorem 1.36 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter1-HJ.tex`, lines 1814–1869); see the module docstring of
`PDEBase.HamiltonJacobi.PerronCauchyExistenceFamily` for the plan and the departures from the book.

This file proves that the supremum `perronLipSupremum H u₀ C₀ L` of the Lipschitz Perron family is a
viscosity supersolution on `(0, ∞) × ℝ^d`, by Perron's bump argument of Theorem 1.34
(`chapter1-HJ.tex`, lines 1733–1771), with two additions that keep the bump in the family:

* `ψ_t(z₀) ≥ -C₀` at the touching point, because the supremum is `C₀`-Lipschitz in time
  (`perronLipSupremum_time_lipschitz`); with the violated supersolution inequality and coercivity
  this gives `‖D_xψ(z₀)‖ < L`, hence `‖D_xψ‖ < L` on a small ball;
* the bumped function is `L`-Lipschitz in `x` (`lipschitz_glue`).

## Main declarations

* `PDEBase.HamiltonJacobi.perronLipSupremum_isViscositySupersolution`.
* `PDEBase.HamiltonJacobi.lipschitz_glue`: gluing a `max` of two `L`-Lipschitz functions inside a
  ball to the first one outside keeps the Lipschitz constant.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- One-sided derivative bound: if `f(s) - f(0) ≤ -C s` for `s < 0` near `0`, then `-C ≤ f'(0)`. -/
lemma deriv_ge_of_le_left {f : ℝ → ℝ} {f' C : ℝ} (hf : HasDerivAt f f' 0)
    (h : ∀ᶠ s in 𝓝[<] (0 : ℝ), f s - f 0 ≤ -C * s) : -C ≤ f' := by
  have hslope := hf.tendsto_slope_zero_left
  refine ge_of_tendsto hslope ?_
  filter_upwards [h, self_mem_nhdsWithin] with s hs hsneg
  have hsneg' : s < 0 := hsneg
  have hs0 : s ≠ 0 := hsneg'.ne
  have hinv : s⁻¹ < 0 := inv_lt_zero.mpr hsneg'
  have e : s⁻¹ * (-C * s) = -C := by
    rw [mul_comm (-C) s, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have := mul_le_mul_of_nonpos_left hs hinv.le
  simp only [zero_add, smul_eq_mul]
  linarith

private lemma lipschitz_glue_one_side {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → ℝ} {c : E} {r L : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    (hh : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, |h x - h y| ≤ L * ‖x - y‖)
    (hbd : ∀ x, ‖x - c‖ = r → h x ≤ g x)
    {x y : E} (hx : x ∈ closedBall c r) (hy : y ∉ closedBall c r) :
    |max (g x) (h x) - g y| ≤ L * ‖x - y‖ := by
  have hxr : ‖x - c‖ ≤ r := by simpa [dist_eq_norm] using hx
  have hyr : r < ‖y - c‖ := by
    have : ¬ ‖y - c‖ ≤ r := by simpa [dist_eq_norm] using hy
    exact not_le.mp this
  let f : ℝ → ℝ := fun s => ‖x + s • (y - x) - c‖
  have hfc : Continuous f :=
    ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) hfc.continuousOn
  have hr_mem : r ∈ Icc (f 0) (f 1) := by
    constructor
    · simpa [f] using hxr
    · have : f 1 = ‖y - c‖ := by simp [f]
      rw [this]
      exact hyr.le
  obtain ⟨s, hs, hfs⟩ := hivt hr_mem
  have hb_sph : ‖x + s • (y - x) - c‖ = r := hfs
  have hb_mem : x + s • (y - x) ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, hb_sph]
  have hxb : ‖x - (x + s • (y - x))‖ = s * ‖x - y‖ := by
    have : x - (x + s • (y - x)) = -(s • (y - x)) := by abel
    rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_sub_rev]
  have hby : ‖(x + s • (y - x)) - y‖ = (1 - s) * ‖x - y‖ := by
    have : (x + s • (y - x)) - y = (1 - s) • (x - y) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have h1 : |max (g x) (h x) - max (g (x + s • (y - x))) (h (x + s • (y - x)))| ≤
      L * ‖x - (x + s • (y - x))‖ :=
    (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (hg _ _) (hh x hx _ hb_mem))
  have hbmax : max (g (x + s • (y - x))) (h (x + s • (y - x))) = g (x + s • (y - x)) :=
    max_eq_left (hbd _ hb_sph)
  rw [hbmax] at h1
  have h2 := hg (x + s • (y - x)) y
  calc |max (g x) (h x) - g y|
      ≤ |max (g x) (h x) - g (x + s • (y - x))| + |g (x + s • (y - x)) - g y| :=
        abs_sub_le _ _ _
    _ ≤ L * ‖x - (x + s • (y - x))‖ + L * ‖(x + s • (y - x)) - y‖ := add_le_add h1 h2
    _ = L * ‖x - y‖ := by rw [hxb, hby]; ring

/-- **Lipschitz gluing.** Let `g` be `L`-Lipschitz, let `h` be `L`-Lipschitz on the closed ball
`closedBall c r` with `h ≤ g` on its boundary sphere, and let `f = max g h` on the ball and `f = g`
outside. Then `f` is `L`-Lipschitz. -/
lemma lipschitz_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} {c : E} {r L : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    (hh : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, |h x - h y| ≤ L * ‖x - y‖)
    (hbd : ∀ x, ‖x - c‖ = r → h x ≤ g x)
    (hin : ∀ x ∈ closedBall c r, f x = max (g x) (h x))
    (hout : ∀ x ∉ closedBall c r, f x = g x) (x y : E) :
    |f x - f y| ≤ L * ‖x - y‖ := by
  by_cases hx : x ∈ closedBall c r <;> by_cases hy : y ∈ closedBall c r
  · rw [hin x hx, hin y hy]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hg x y) (hh x hx y hy))
  · rw [hin x hx, hout y hy]
    exact lipschitz_glue_one_side hg hh hbd hx hy
  · rw [hout x hx, hin y hy, abs_sub_comm, norm_sub_rev x y]
    exact lipschitz_glue_one_side hg hh hbd hy hx
  · rw [hout x hx, hout y hy]
    exact hg x y

/-- **Subsolution property of the Lipschitz Perron supremum**, by `isViscositySubsolution_sSup`
(Tran Lemma 1.29, `chapter1-HJ.tex`, lines 1458–1467), whose continuity hypothesis holds here by
`perronLipSupremum_continuousOn`. -/
theorem perronLipSupremum_isViscositySubsolution {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀)
    (hL : 0 ≤ L)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖) :
    IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p)
      (perronLipSupremum H u₀ C₀ L) := by
  have hφ₁_mem := perronLower_mem_perronLipFamily hu₀ hC₀ hH_u₀ hLip
  have hH_on : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.2.1 q.2.2) (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) :=
    (hH_cont.comp continuous_snd).continuousOn
  exact isViscositySubsolution_sSup isOpen_Ioi hH_on ⟨_, hφ₁_mem⟩
    (fun v hv => hv.1.1) (fun v hv => hv.1.2.2) (fun z hz => bddAbove_perronLipFamily hz)
    (perronLipSupremum_continuousOn hu₀ hC₀ hH_u₀ hLip hL)

/-- **Supersolution property of the Lipschitz Perron supremum** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, proof of Theorem 1.34, `chapter1-HJ.tex`, lines 1733–1771,
adapted as described in the module docstring).

Assume `H` continuous, `u₀ ∈ C¹` with `|H(x, Du₀(x))| ≤ C₀` and `u₀` `L`-Lipschitz, and that
`L` is at least the coercivity radius at level `C₀`: `‖p‖ ≥ L → C₀ ≤ H(x, p)`. Then
`perronLipSupremum H u₀ C₀ L` is a viscosity supersolution of `∂_t u + H(x, D_x u) = 0` on
`(0, ∞) × ℝ^d`. -/
theorem perronLipSupremum_isViscositySupersolution {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀)
    (hL : 0 ≤ L)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    (hLcoer : ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      L ≤ ‖p‖ → C₀ ≤ H x p) :
    IsViscositySupersolution (Set.Ioi 0) (fun _ x p => H x p)
      (perronLipSupremum H u₀ C₀ L) := by
  let Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi 0 ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := isOpen_Ioi.prod isOpen_univ
  let φ₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => u₀ z.2 + C₀ * z.1
  let F := perronLipFamily H u₀ C₀ L
  let u := perronLipSupremum H u₀ C₀ L
  have hφ₂_cd : ContDiff ℝ 1 φ₂ :=
    (hu₀.comp contDiff_snd).add (contDiff_const.mul contDiff_fst)
  have hφ₂_sup : IsViscositySupersolution (Set.Ioi 0) (fun _ x p => H x p) φ₂ :=
    perronUpper_isViscositySupersolution hu₀ hH_u₀
  have hφ₁_mem : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 - C₀ * z.1) ∈ F :=
    perronLower_mem_perronLipFamily hu₀ hC₀ hH_u₀ hLip
  have hbdd : ∀ z ∈ Ω, BddAbove {r : ℝ | ∃ v ∈ F, v z = r} := fun z hz =>
    bddAbove_perronLipFamily hz
  have hbounds : ∀ z ∈ Ω, u₀ z.2 - C₀ * z.1 ≤ u z ∧ u z ≤ u₀ z.2 + C₀ * z.1 := fun z hz =>
    perronLipSupremum_bounds hu₀ hC₀ hH_u₀ hLip hz
  have hu_cont : ContinuousOn u Ω := perronLipSupremum_continuousOn hu₀ hC₀ hH_u₀ hLip hL
  have hu_sub : IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) u :=
    perronLipSupremum_isViscositySubsolution hH_cont hu₀ hC₀ hL hH_u₀ hLip
  intro φ hφ t₀ ht₀ x₀ hmin
  replace hmin := (isLocalMinOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmin
  let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (t₀, x₀)
  have hz₀_Ω : z₀ ∈ Ω := ⟨ht₀, trivial⟩
  -- Perturb and shift φ to ψ so u - ψ has a strict local min at z₀ and ψ z₀ = u z₀
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => φ z + (u z₀ - φ z₀) - (z.1 - t₀) ^ 2 - ‖z.2 - x₀‖ ^ 2
  have hψ_cd : ContDiff ℝ 1 ψ :=
    ((hφ.add contDiff_const).sub ((contDiff_fst.sub contDiff_const).pow 2)).sub
      (((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_snd.sub contDiff_const))
  have hfd_ψ : fderiv ℝ ψ z₀ = fderiv ℝ φ z₀ := by
    have hfd_φ : HasFDerivAt (fun z => φ z + (u z₀ - φ z₀)) (fderiv ℝ φ z₀) z₀ :=
      (hφ.differentiable one_ne_zero z₀).hasFDerivAt.add_const _
    have hd1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 - t₀) ^ 2)
        (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ := by
      have hsub1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.1 - t₀)
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) z₀ :=
        hasFDerivAt_fst.sub_const t₀
      simpa [z₀, sub_self] using hsub1.pow 2
    have hd2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2 - x₀‖ ^ 2)
        (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ := by
      have hsub2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 - x₀)
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) z₀ :=
        hasFDerivAt_snd.sub_const x₀
      simpa [z₀, sub_self] using hsub2.norm_sq
    simpa using ((hfd_φ.fun_sub hd1).fun_sub hd2).fderiv
  have hψ_z₀ : ψ z₀ = u z₀ := by simp [ψ, z₀]
  let inrCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  -- Case 1: u z₀ = φ₂ z₀ (ψ touches φ₂ from below at z₀)
  rcases eq_or_lt_of_le (hbounds z₀ hz₀_Ω).2 with htouch | hlt_φ₂
  · have hφ₂_min : IsLocalMin (fun z => φ₂ z - ψ z) z₀ := by
      filter_upwards [hmin, hΩ_open.mem_nhds hz₀_Ω] with z hz hz_Ω
      have hle : u z ≤ φ₂ z := (hbounds z hz_Ω).2
      have hquad_nn : 0 ≤ (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2 := by positivity
      dsimp only [ψ] at *
      linarith
    have hineq := hφ₂_sup ψ hψ_cd t₀ ht₀ x₀ (hφ₂_min.isLocalMinOn _)
    simpa only [hfd_ψ, z₀, inrCLM] using hineq
  -- Case 2: u z₀ < φ₂ z₀ (bump construction contradicts maximality of u)
  · by_contra hneg
    push Not at hneg
    rw [← hfd_ψ] at hneg
    -- Continuity of (z ↦ fderiv ℝ ψ z (1, 0) + H z.2 ((fderiv ℝ ψ z).comp inrCLM)) at z₀
    have hfd_c : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv one_ne_zero
    have hx_c : Continuous (fun z => (fderiv ℝ ψ z).comp inrCLM) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrCLM).continuous.comp hfd_c
    have hpde_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        fderiv ℝ ψ z (1, 0) + H z.2 ((fderiv ℝ ψ z).comp inrCLM)) := by
      have ht_c : Continuous (fun z => fderiv ℝ ψ z (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.comp
          hfd_c
      exact ht_c.add (hH_cont.comp (continuous_snd.prodMk hx_c))
    -- Lower bound on the time derivative of the touching function: `ψ_t(z₀) ≥ -C₀`
    have hloc : ∀ᶠ z in 𝓝 z₀, ψ z ≤ u z ∧ z ∈ Ω := by
      filter_upwards [hmin, hΩ_open.mem_nhds hz₀_Ω] with z hz hzΩ
      refine ⟨?_, hzΩ⟩
      have h1 := sq_nonneg (z.1 - t₀)
      have h2 := sq_nonneg ‖z.2 - x₀‖
      dsimp only [ψ]
      linarith
    have hψt : -C₀ ≤ fderiv ℝ ψ z₀ (1, 0) := by
      have hline : HasDerivAt (fun s : ℝ => ψ (t₀ + s, x₀)) (fderiv ℝ ψ z₀ (1, 0)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => ((t₀ + s, x₀) : ℝ × EuclideanSpace ℝ (Fin d)))
            ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add t₀).prodMk (hasDerivAt_const (0 : ℝ) x₀)
        have h2 : HasFDerivAt ψ (fderiv ℝ ψ z₀)
            ((t₀ + 0, x₀) : ℝ × EuclideanSpace ℝ (Fin d)) := by
          simpa [z₀] using (hψ_cd.differentiable one_ne_zero z₀).hasFDerivAt
        exact h2.comp_hasDerivAt (0 : ℝ) h1
      have hcont : Continuous (fun s : ℝ => ((t₀ + s, x₀) : ℝ × EuclideanSpace ℝ (Fin d))) :=
        (continuous_const.add continuous_id).prodMk continuous_const
      have h0 : Tendsto (fun s : ℝ => ((t₀ + s, x₀) : ℝ × EuclideanSpace ℝ (Fin d))) (𝓝 0)
          (𝓝 z₀) := by
        have := hcont.tendsto 0
        simpa [z₀] using this
      have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), ψ (t₀ + s, x₀) - ψ (t₀ + 0, x₀) ≤ -C₀ * s := by
        have hneg_s : ∀ᶠ s in 𝓝[<] (0 : ℝ), s < 0 := self_mem_nhdsWithin
        filter_upwards [(h0.eventually hloc).filter_mono nhdsWithin_le_nhds, hneg_s]
          with s hs hsneg
        obtain ⟨hψu, hΩs⟩ := hs
        have hpos : 0 < t₀ + s := hΩs.1
        have htl := perronLipSupremum_time_lipschitz hu₀ hC₀ hH_u₀ hLip hpos
          (h := -s) (by linarith) x₀
        rw [show t₀ + s + -s = t₀ by ring] at htl
        have h3 := (abs_le.mp htl).1
        have h4 : ψ z₀ = u z₀ := hψ_z₀
        rw [add_zero]
        change ψ (t₀ + s, x₀) ≤ u (t₀ + s, x₀) at hψu
        change -(C₀ * -s) ≤ u (t₀, x₀) - u (t₀ + s, x₀) at h3
        have h5 : u z₀ = u (t₀, x₀) := rfl
        have h6 : ψ z₀ = ψ (t₀, x₀) := rfl
        linarith
      exact deriv_ge_of_le_left hline hev
    have hp₀_lt : ‖(fderiv ℝ ψ z₀).comp inrCLM‖ < L := by
      by_contra hge
      push Not at hge
      have h1 := hLcoer x₀ ((fderiv ℝ ψ z₀).comp inrCLM) hge
      have h2 : fderiv ℝ ψ z₀ (1, 0) + H x₀ ((fderiv ℝ ψ z₀).comp inrCLM) < 0 := hneg
      linarith
    have hev_grad : ∀ᶠ z in 𝓝 z₀, ‖(fderiv ℝ ψ z).comp inrCLM‖ < L :=
      hx_c.norm.continuousAt.eventually (Iio_mem_nhds hp₀_lt)
    -- Find r > 0 so closedBall z₀ r ⊆ Ω, ψ < φ₂ - ε₁, PDE ≤ 0, and ψ < u on sphere
    let ε₁ : ℝ := (φ₂ z₀ - ψ z₀) / 2
    have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; linarith
    have hev_Ω : ∀ᶠ z in 𝓝 z₀, z ∈ Ω := hΩ_open.mem_nhds hz₀_Ω
    have hev_φ₂ : ∀ᶠ z in 𝓝 z₀, ψ z + ε₁ < φ₂ z := by
      have hcont : Continuous (fun z => φ₂ z - (ψ z + ε₁)) :=
        hφ₂_cd.continuous.sub (hψ_cd.continuous.add continuous_const)
      have hpos : 0 < φ₂ z₀ - (ψ z₀ + ε₁) := by dsimp only [ε₁]; linarith
      filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hpos)] with z hz
      linarith
    have hev_pde : ∀ᶠ z in 𝓝 z₀,
        fderiv ℝ ψ z (1, 0) + H z.2 ((fderiv ℝ ψ z).comp inrCLM) < 0 :=
      hpde_cont.continuousAt.eventually (Iio_mem_nhds hneg)
    have hall : ∀ᶠ z in 𝓝 z₀,
        z ∈ Ω ∧ ψ z + ε₁ < φ₂ z ∧
          fderiv ℝ ψ z (1, 0) + H z.2 ((fderiv ℝ ψ z).comp inrCLM) < 0 ∧
          (u z₀ - φ z₀ ≤ u z - φ z ∧ ‖(fderiv ℝ ψ z).comp inrCLM‖ < L) :=
      hev_Ω.and (hev_φ₂.and (hev_pde.and (hmin.and hev_grad)))
    rw [Metric.eventually_nhds_iff] at hall
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hall
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    let B : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Metric.closedBall z₀ r
    have hB_lt : ∀ z ∈ B, dist z z₀ < r₀ := fun z hz =>
      lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr₀_pos)
    have hB_sub_Ω : B ⊆ Ω := fun z hz => (hr₀ (hB_lt z hz)).1
    -- Positive minimum ε₂ of u - ψ on the compact nonempty sphere S_r
    have hsph_ne : (Metric.sphere z₀ r).Nonempty := by
      refine ⟨(t₀ + r, x₀), ?_⟩
      rw [Metric.mem_sphere, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos hr_pos, max_eq_left hr_pos.le]
    have hsph_sub_Ω : Metric.sphere z₀ r ⊆ Ω :=
      Subset.trans Metric.sphere_subset_closedBall hB_sub_Ω
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_sphere z₀ r).exists_isMinOn hsph_ne
        ((hu_cont.mono hsph_sub_Ω).sub hψ_cd.continuous.continuousOn)
    have hy₀_ne : y₀ ≠ z₀ := by
      intro heq
      rw [heq, Metric.mem_sphere, dist_self] at hy₀_mem
      linarith
    have hε₂_pos : 0 < u y₀ - ψ y₀ := by
      have hmin_y₀ := (hr₀ (hB_lt y₀ (Metric.sphere_subset_closedBall hy₀_mem))).2.2.2.1
      have hquad_pos : 0 < (y₀.1 - t₀) ^ 2 + ‖y₀.2 - x₀‖ ^ 2 := by
        by_cases h1 : y₀.1 = t₀
        · have h2 : y₀.2 ≠ x₀ := fun h2 => hy₀_ne (Prod.ext h1 h2)
          have hpos : 0 < ‖y₀.2 - x₀‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h2))
          linarith [sq_nonneg (y₀.1 - t₀)]
        · have hpos : 0 < (y₀.1 - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
          linarith [sq_nonneg ‖y₀.2 - x₀‖]
      dsimp only [ψ]
      linarith
    let ε : ℝ := min ε₁ ((u y₀ - ψ y₀) / 2)
    have hε_pos : 0 < ε := lt_min hε₁_pos (half_pos hε₂_pos)
    have hε_le1 : ε ≤ ε₁ := min_le_left _ _
    have hε_lt2 : ε < u y₀ - ψ y₀ :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂_pos)
    -- Define the bumped function ũ
    classical
    let u_tilde : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => if z ∈ B then max (u z) (ψ z + ε) else u z
    -- Show ũ =ᶠ[𝓝 z] u for every z ∈ Ω \ ball z₀ r
    have hu_tilde_eq_u : ∀ z ∈ Ω, z ∉ Metric.ball z₀ r → u_tilde =ᶠ[𝓝 z] u := by
      intro z hz_Ω hz_not_ball
      by_cases hz_B : z ∈ B
      · -- z ∈ sphere z₀ r: ψ z + ε < u z, so by continuity ψ + ε < u near z
        have hz_sph : z ∈ Metric.sphere z₀ r := by
          rw [Metric.mem_sphere]
          exact le_antisymm (Metric.mem_closedBall.mp hz_B)
            (not_lt.mp (by simpa [Metric.mem_ball] using hz_not_ball))
        have hlt : ψ z + ε < u z := by
          have hmin_z : u y₀ - ψ y₀ ≤ u z - ψ z := hy₀_min hz_sph
          linarith
        have hdiff_cont : ContinuousAt (fun y => u y - (ψ y + ε)) z :=
          (hu_cont.continuousAt (hΩ_open.mem_nhds hz_Ω)).sub
            (hψ_cd.continuous.add continuous_const).continuousAt
        filter_upwards [hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with y hy
        dsimp only [u_tilde]
        split_ifs
        · exact max_eq_left (by linarith)
        · rfl
      · -- z ∉ closedBall z₀ r: open complement of closedBall
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_B] with y hy
        have hy_notB : y ∉ B := hy
        simp only [u_tilde, hy_notB, ↓reduceIte]
    -- Verify ũ ∈ F
    have hu_tilde_cont : ContinuousOn u_tilde Ω := by
      intro z hz_Ω
      have hcat : ContinuousAt u_tilde z := by
        by_cases hz_ball : z ∈ Metric.ball z₀ r
        · have hev : u_tilde =ᶠ[𝓝 z] fun y => max (u y) (ψ y + ε) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with y hy
            have hyB : y ∈ B := Metric.ball_subset_closedBall hy
            simp only [u_tilde, hyB, ↓reduceIte]
          rw [continuousAt_congr hev]
          exact (hu_cont.continuousAt (hΩ_open.mem_nhds hz_Ω)).max
            (hψ_cd.continuous.add continuous_const).continuousAt
        · rw [continuousAt_congr (hu_tilde_eq_u z hz_Ω hz_ball)]
          exact hu_cont.continuousAt (hΩ_open.mem_nhds hz_Ω)
      exact hcat.continuousWithinAt
    have hu_tilde_bounds : ∀ z ∈ Ω, u₀ z.2 - C₀ * z.1 ≤ u_tilde z ∧
        u_tilde z ≤ u₀ z.2 + C₀ * z.1 := fun z hz_Ω => by
      have hb := hbounds z hz_Ω
      dsimp only [u_tilde]
      split_ifs with hz_B
      · refine ⟨le_trans hb.1 (le_max_left _ _), max_le hb.2 ?_⟩
        have hlt_φ := (hr₀ (hB_lt z hz_B)).2.1
        dsimp only [φ₂] at hlt_φ
        linarith
      · exact hb
    have hu_tilde_sub : IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) u_tilde := by
      intro η hη t₁ ht₁ x₁ hmax₁
      replace hmax₁ := (isLocalMaxOn_prod_univ_iff isOpen_Ioi ht₁ x₁).mp hmax₁
      let z₁ : ℝ × EuclideanSpace ℝ (Fin d) := (t₁, x₁)
      have hz₁_Ω : z₁ ∈ Ω := ⟨ht₁, trivial⟩
      by_cases hz₁_ball : z₁ ∈ Metric.ball z₀ r
      · have hz₁_B : z₁ ∈ B := Metric.ball_subset_closedBall hz₁_ball
        have hev_B : u_tilde =ᶠ[𝓝 z₁] fun y => max (u y) (ψ y + ε) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz₁_ball] with y hy
          have hyB : y ∈ B := Metric.ball_subset_closedBall hy
          simp only [u_tilde, hyB, ↓reduceIte]
        by_cases hcase : ψ z₁ + ε ≤ u z₁
        · -- ũ z₁ = u z₁ and u ≤ ũ near z₁, so u - η has a local max at z₁
          have hu_max : IsLocalMax (fun y => u y - η y) z₁ := by
            filter_upwards [hmax₁, hev_B] with y hy hy_eq
            have hu_le : u y ≤ u_tilde y := by rw [hy_eq]; exact le_max_left _ _
            have hu_eq : u_tilde z₁ = u z₁ := by
              simp [u_tilde, hz₁_B, max_eq_left hcase]
            linarith
          exact hu_sub η hη t₁ ht₁ x₁ (hu_max.isLocalMaxOn _)
        · -- ũ z₁ = ψ z₁ + ε and ψ + ε ≤ ũ near z₁, so (ψ + ε) - η has a local max at z₁
          push Not at hcase
          have hψ_max : IsLocalMax (fun y => (ψ y + ε) - η y) z₁ := by
            filter_upwards [hmax₁, hev_B] with y hy hy_eq
            have hψ_le : ψ y + ε ≤ u_tilde y := by rw [hy_eq]; exact le_max_right _ _
            have hψ_eq : u_tilde z₁ = ψ z₁ + ε := by
              simp [u_tilde, hz₁_B, max_eq_right hcase.le]
            linarith
          have hzero : fderiv ℝ (fun y => (ψ y + ε) - η y) z₁ = 0 := hψ_max.fderiv_eq_zero
          have hsub_fd : fderiv ℝ (fun y => (ψ y + ε) - η y) z₁ =
              fderiv ℝ ψ z₁ - fderiv ℝ η z₁ :=
            (((hψ_cd.differentiable one_ne_zero z₁).hasFDerivAt.add_const ε).fun_sub
              (hη.differentiable one_ne_zero z₁).hasFDerivAt).fderiv
          have heq_fd : fderiv ℝ η z₁ = fderiv ℝ ψ z₁ :=
            (sub_eq_zero.mp (hsub_fd.symm.trans hzero)).symm
          have hpde_z₁ := (hr₀ (hB_lt z₁ hz₁_B)).2.2.1
          rw [heq_fd]
          exact le_of_lt hpde_z₁
      · -- Outside ball z₀ r, ũ =ᶠ[𝓝 z₁] u
        have hu_max : IsLocalMax (fun y => u y - η y) z₁ := by
          have hev := hu_tilde_eq_u z₁ hz₁_Ω hz₁_ball
          have heq_z₁ : u_tilde z₁ = u z₁ := hev.self_of_nhds
          filter_upwards [hmax₁, hev] with y hy hy_eq
          linarith
        exact hu_sub η hη t₁ ht₁ x₁ (hu_max.isLocalMaxOn _)
    have hsph_lt : ∀ z ∈ Metric.sphere z₀ r, ψ z + ε < u z := by
      intro z hz
      have hmin_z : u y₀ - ψ y₀ ≤ u z - ψ z := hy₀_min hz
      linarith
    have hu_tilde_lip : ∀ t : ℝ, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
        |u_tilde (t, x) - u_tilde (t, y)| ≤ L * ‖x - y‖ := by
      intro t ht x y
      have hgl : ∀ a b : EuclideanSpace ℝ (Fin d), |u (t, a) - u (t, b)| ≤ L * ‖a - b‖ :=
        fun a b => perronLipSupremum_lipschitz_space hu₀ hC₀ hH_u₀ hLip ht a b
      by_cases htr : |t - t₀| ≤ r
      · have hBmem : ∀ a : EuclideanSpace ℝ (Fin d),
            (t, a) ∈ B ↔ a ∈ Metric.closedBall x₀ r := by
          intro a
          simp only [B, z₀, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff]
          exact ⟨fun h => h.2, fun h => ⟨htr, h⟩⟩
        have hin : ∀ a ∈ Metric.closedBall x₀ r,
            u_tilde (t, a) = max (u (t, a)) (ψ (t, a) + ε) := by
          intro a ha
          show (if (t, a) ∈ B then max (u (t, a)) (ψ (t, a) + ε) else u (t, a)) = _
          rw [if_pos ((hBmem a).mpr ha)]
        have hout : ∀ a ∉ Metric.closedBall x₀ r, u_tilde (t, a) = u (t, a) := by
          intro a ha
          show (if (t, a) ∈ B then max (u (t, a)) (ψ (t, a) + ε) else u (t, a)) = _
          rw [if_neg (fun hm => ha ((hBmem a).mp hm))]
        have hdiff : ∀ a : EuclideanSpace ℝ (Fin d),
            HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin d) => ψ (t, a') + ε)
              ((fderiv ℝ ψ (t, a)).comp inrCLM) a := fun a =>
          (((hψ_cd.differentiable one_ne_zero (t, a)).hasFDerivAt.comp a
            (hasFDerivAt_prodMk_right t a))).add_const ε
        have hh : ∀ a ∈ Metric.closedBall x₀ r, ∀ b ∈ Metric.closedBall x₀ r,
            |(ψ (t, a) + ε) - (ψ (t, b) + ε)| ≤ L * ‖a - b‖ := by
          intro a ha b hb
          have hbound : ∀ a' ∈ Metric.closedBall x₀ r,
              ‖fderiv ℝ (fun a'' : EuclideanSpace ℝ (Fin d) => ψ (t, a'') + ε) a'‖ ≤ L := by
            intro a' ha'
            rw [(hdiff a').fderiv]
            exact (hr₀ (hB_lt (t, a') ((hBmem a').mpr ha'))).2.2.2.2.le
          have hmv := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
            (f := fun a'' : EuclideanSpace ℝ (Fin d) => ψ (t, a'') + ε)
            (fun a' _ => (hdiff a').differentiableAt) hbound hb ha
          simpa only [Real.norm_eq_abs] using hmv
        have hbd : ∀ a : EuclideanSpace ℝ (Fin d), ‖a - x₀‖ = r →
            ψ (t, a) + ε ≤ u (t, a) := by
          intro a ha
          have hs : (t, a) ∈ Metric.sphere z₀ r := by
            rw [Metric.mem_sphere, Prod.dist_eq]
            show max (dist t t₀) (dist a x₀) = r
            rw [Real.dist_eq, dist_eq_norm, ha]
            exact max_eq_right htr
          exact (hsph_lt _ hs).le
        exact lipschitz_glue (g := fun a => u (t, a)) (h := fun a => ψ (t, a) + ε) (c := x₀)
          (r := r) (L := L) (f := fun a => u_tilde (t, a)) hgl hh hbd hin hout x y
      · have hform : ∀ a : EuclideanSpace ℝ (Fin d), u_tilde (t, a) = u (t, a) := by
          intro a
          have hnot : (t, a) ∉ B := by
            intro hm
            have hm' := Metric.mem_closedBall.mp hm
            rw [Prod.dist_eq] at hm'
            have h1 := (max_le_iff.mp hm').1
            rw [Real.dist_eq] at h1
            exact htr h1
          show (if (t, a) ∈ B then max (u (t, a)) (ψ (t, a) + ε) else u (t, a)) = _
          rw [if_neg hnot]
        rw [hform x, hform y]
        exact hgl x y
    have hu_tilde_mem : u_tilde ∈ F :=
      ⟨⟨hu_tilde_cont, hu_tilde_bounds, hu_tilde_sub⟩, hu_tilde_lip⟩
    -- Contradiction: ũ z₀ = u z₀ + ε > u z₀ ≥ ũ z₀
    have hle_u : u_tilde z₀ ≤ u z₀ := le_csSup (hbdd z₀ hz₀_Ω) ⟨u_tilde, hu_tilde_mem, rfl⟩
    have hu_tilde_z₀ : u_tilde z₀ = u z₀ + ε := by
      have hz₀_B : z₀ ∈ B := Metric.mem_closedBall_self hr_pos.le
      simp only [u_tilde, hz₀_B, ↓reduceIte, hψ_z₀]
      exact max_eq_right (by linarith)
    linarith

end PDEBase.HamiltonJacobi

end
