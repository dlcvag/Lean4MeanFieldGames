/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Perron
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.ViscositySupremum

/-!
# Perron's Method for the Hamilton–Jacobi Cauchy Problem

This file formalizes Theorem 1.34 (`Perron method for Cauchy problem`, `chapter1-HJ.tex`,
lines 1701–1714; assumptions lines 1678–1699; proof lines 1727–1772) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

Given a continuous Hamiltonian `H(x, p)`, a `C¹` initial datum `u₀`, and `C₀ ≥ 0` with
`|H(x, Du₀(x))| ≤ C₀` for all `x ∈ ℝ^d`, the barriers `φ₁(t, x) = u₀(x) - C₀ t` and
`φ₂(t, x) = u₀(x) + C₀ t` are respectively a classical subsolution and a classical supersolution
of `∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝ^d`. The Perron supremum `perronSupremum H u₀ C₀` is
the pointwise supremum of all continuous viscosity subsolutions lying between `φ₁` and `φ₂`.

As noted in the project inventory and `docs/proposals/TRAN-PERRON-CAUCHY.md`, the printed
statement of Theorem 1.34 omits continuity of the supremum `u`, while its proof (line 1728)
assumes `u` is continuous. We include
`ContinuousOn (perronSupremum H u₀ C₀) (Set.Ioi 0 ×ˢ Set.univ)` as an explicit hypothesis.

## Main declarations

* `PDEBase.HamiltonJacobi.perronSubsolutions`: the Perron family of continuous viscosity
  subsolutions between `u₀(x) - C₀ t` and `u₀(x) + C₀ t`.
* `PDEBase.HamiltonJacobi.perronSupremum`: the pointwise supremum of `perronSubsolutions`.
* `PDEBase.HamiltonJacobi.perronSupremum_isViscositySolution`: Tran Theorem 1.34.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Perron's method for the Cauchy problem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.34, label `Perron method for Cauchy problem`, `chapter1-HJ.tex`,
lines 1701–1714; proof lines 1727–1772):

Let `H : ℝ^d → (ℝ^d →L[ℝ] ℝ) → ℝ` be continuous, `u₀ ∈ C¹(ℝ^d)`, and `C₀ ≥ 0` with
`|H(x, Du₀(x))| ≤ C₀` for all `x ∈ ℝ^d`. Assuming the Perron supremum `u = perronSupremum H u₀ C₀`
is continuous on `(0, ∞) × ℝ^d` (an explicit hypothesis reflecting line 1728 of Tran's proof,
omitted in the printed theorem statement), `u` is a viscosity solution of
`∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝ^d` and satisfies
`u₀(x) - C₀ t ≤ u(t, x) ≤ u₀(x) + C₀ t` on `(0, ∞) × ℝ^d`. -/
theorem perronSupremum_isViscositySolution {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hu_cont : ContinuousOn (perronSupremum H u₀ C₀) (Set.Ioi 0 ×ˢ Set.univ)) :
    IsViscositySolution (Set.Ioi 0) (fun _ x p => H x p) (perronSupremum H u₀ C₀) ∧
      (∀ z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        u₀ z.2 - C₀ * z.1 ≤ perronSupremum H u₀ C₀ z ∧
          perronSupremum H u₀ C₀ z ≤ u₀ z.2 + C₀ * z.1) := by
  let Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi 0 ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := isOpen_Ioi.prod isOpen_univ
  let φ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => u₀ z.2 - C₀ * z.1
  let φ₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => u₀ z.2 + C₀ * z.1
  let F := perronSubsolutions H u₀ C₀
  let u := perronSupremum H u₀ C₀
  -- Step 1: φ₁ is a classical (hence viscosity) subsolution and belongs to F
  have hφ₁_cd : ContDiff ℝ 1 φ₁ :=
    (hu₀.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  have hφ₁_sub : IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) φ₁ := by
    refine isViscositySubsolution_of_classical isOpen_Ioi
      (fun t _ x => hφ₁_cd.differentiable one_ne_zero (t, x)) fun t _ x => ?_
    have hdt : deriv (fun s => φ₁ (s, x)) t = -C₀ := by
      have hd : HasDerivAt (fun s : ℝ => u₀ x - C₀ * s) (-C₀) t := by
        simpa using (hasDerivAt_const t (u₀ x)).fun_sub ((hasDerivAt_id t).const_mul C₀)
      exact hd.deriv
    have hdx : fderiv ℝ (fun y => φ₁ (t, y)) x = fderiv ℝ u₀ x := by
      have hd : HasFDerivAt (fun y => u₀ y - C₀ * t) (fderiv ℝ u₀ x) x := by
        simpa using (hu₀.differentiable one_ne_zero x).hasFDerivAt.sub_const (C₀ * t)
      exact hd.fderiv
    rw [hdt, hdx]
    have hbd := (abs_le.mp (hH_u₀ x)).2
    linarith
  have hφ₁_mem : φ₁ ∈ F := by
    refine ⟨hφ₁_cd.continuous.continuousOn, fun z hz => ?_, hφ₁_sub⟩
    have hpos : 0 ≤ C₀ * z.1 := mul_nonneg hC₀ (le_of_lt hz.1)
    exact ⟨le_rfl, by dsimp only [φ₁]; linarith⟩
  -- Step 2: φ₂ is a classical (hence viscosity) supersolution
  have hφ₂_cd : ContDiff ℝ 1 φ₂ :=
    (hu₀.comp contDiff_snd).add (contDiff_const.mul contDiff_fst)
  have hφ₂_sup : IsViscositySupersolution (Set.Ioi 0) (fun _ x p => H x p) φ₂ := by
    refine isViscositySupersolution_of_classical isOpen_Ioi
      (fun t _ x => hφ₂_cd.differentiable one_ne_zero (t, x)) fun t _ x => ?_
    have hdt : deriv (fun s => φ₂ (s, x)) t = C₀ := by
      have hd : HasDerivAt (fun s : ℝ => u₀ x + C₀ * s) C₀ t := by
        simpa using (hasDerivAt_const t (u₀ x)).fun_add ((hasDerivAt_id t).const_mul C₀)
      exact hd.deriv
    have hdx : fderiv ℝ (fun y => φ₂ (t, y)) x = fderiv ℝ u₀ x := by
      have hd : HasFDerivAt (fun y => u₀ y + C₀ * t) (fderiv ℝ u₀ x) x := by
        simpa using (hu₀.differentiable one_ne_zero x).hasFDerivAt.add_const (C₀ * t)
      exact hd.fderiv
    rw [hdt, hdx]
    have hbd := (abs_le.mp (hH_u₀ x)).1
    linarith
  -- Step 3: Pointwise boundedness and barrier bounds φ₁ ≤ u ≤ φ₂ on Ω
  have hbdd : ∀ z ∈ Ω, BddAbove {r : ℝ | ∃ v ∈ F, v z = r} := fun z hz =>
    ⟨φ₂ z, fun _ ⟨v, hv, hveq⟩ => hveq ▸ (hv.2.1 z hz).2⟩
  have hne_val : ∀ z, {r : ℝ | ∃ v ∈ F, v z = r}.Nonempty := fun z =>
    ⟨φ₁ z, φ₁, hφ₁_mem, rfl⟩
  have hbounds : ∀ z ∈ Ω, u₀ z.2 - C₀ * z.1 ≤ u z ∧ u z ≤ u₀ z.2 + C₀ * z.1 := fun z hz => by
    constructor
    · exact le_csSup (hbdd z hz) ⟨φ₁, hφ₁_mem, rfl⟩
    · exact csSup_le (hne_val z) fun _ ⟨v, hv, hveq⟩ => hveq ▸ (hv.2.1 z hz).2
  -- Step 4: u is a viscosity subsolution (by Lemma 1.29)
  have hH_on : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.2.1 q.2.2) (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) :=
    (hH_cont.comp continuous_snd).continuousOn
  have hu_sub : IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) u :=
    isViscositySubsolution_sSup isOpen_Ioi hH_on ⟨φ₁, hφ₁_mem⟩
      (fun v hv => hv.1) (fun v hv => hv.2.2) hbdd hu_cont
  -- Step 5: u is a viscosity supersolution (Tran lines 1733–1771)
  have hu_sup : IsViscositySupersolution (Set.Ioi 0) (fun _ x p => H x p) u := by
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
      have hpde_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ ψ z (1, 0) + H z.2 ((fderiv ℝ ψ z).comp inrCLM)) := by
        have hfd_c : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv one_ne_zero
        have ht_c : Continuous (fun z => fderiv ℝ ψ z (1, 0)) :=
          (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.comp
            hfd_c
        have hx_c : Continuous (fun z => (fderiv ℝ ψ z).comp inrCLM) :=
          ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
            (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrCLM).continuous.comp hfd_c
        exact ht_c.add (hH_cont.comp (continuous_snd.prodMk hx_c))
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
            u z₀ - φ z₀ ≤ u z - φ z :=
        hev_Ω.and (hev_φ₂.and (hev_pde.and hmin))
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
        have hmin_y₀ := (hr₀ (hB_lt y₀ (Metric.sphere_subset_closedBall hy₀_mem))).2.2.2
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
      have hu_tilde_mem : u_tilde ∈ F := ⟨hu_tilde_cont, hu_tilde_bounds, hu_tilde_sub⟩
      -- Contradiction: ũ z₀ = u z₀ + ε > u z₀ ≥ ũ z₀
      have hle_u : u_tilde z₀ ≤ u z₀ := le_csSup (hbdd z₀ hz₀_Ω) ⟨u_tilde, hu_tilde_mem, rfl⟩
      have hu_tilde_z₀ : u_tilde z₀ = u z₀ + ε := by
        have hz₀_B : z₀ ∈ B := Metric.mem_closedBall_self hr_pos.le
        simp only [u_tilde, hz₀_B, ↓reduceIte, hψ_z₀]
        exact max_eq_right (by linarith)
      linarith
  exact ⟨⟨hu_sub, hu_sup⟩, hbounds⟩

end PDEBase.HamiltonJacobi
