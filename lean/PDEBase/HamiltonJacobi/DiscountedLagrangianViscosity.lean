/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.DiscountedLagrangianValue
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Discounted Lagrangian Value Function is a Viscosity Solution

This file formalizes Theorem 2.18 (`chapter2-HJ.tex`, lines 647–665) and Remark 2.19 (lines
670–685) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: for `λ > 0` and
`H : ℝⁿ × ℝⁿ → ℝ` bounded and uniformly continuous on `ℝⁿ × B(0, R)` for each `R > 0`, convex in
`p`, and uniformly superlinear in `p`, the discounted Lagrangian value function
`u(x) = inf_ω ∫₀^∞ e^{-λ s} L(path x 0 ω s, -ω s) ds` (`L = lagrangianOfHamiltonian H`) is a
static viscosity solution of `λ u + H(x, Du) = 0` in `ℝⁿ`.

The book's `H ∈ C²` hypothesis (display `optimal control L`, lines 653–660) is not needed and is
omitted, matching `CauchyValueViscosity.lean`, so the statement is strictly stronger. As indicated
in Tran (`chapter2-HJ.tex`, lines 667–668), the proof follows Theorem 2.11 (`thm: Static
Hamilton--Jacobi equation for the value function`, lines 364–460), using the Lagrangian DPP
(`discountedLagrangianValue_dpp` / `discountedLagrangianValue_le_segment` /
`discountedLagrangianAction_split`) together with the `L¹`-velocity chain rule and uniform
superlinearity displacement estimate from `CauchyValueViscosity.lean`.

## Main results

* `PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySubsolution`: subsolution half.
* `PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySupersolution`: supersolution
  half.
* `PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySolution`: Tran Theorem 2.18.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open AnalysisBase.Convex PDEBase.Control
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Private Lagrangian and gradient helpers -/

private lemma exists_velocity_maximizer {n : ℕ}
    {H : E n → E n → ℝ} {x : E n}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x))
    (p : E n) :
    ∃ v : E n, H x p = inner ℝ p v - lagrangianOfHamiltonian H x v := by
  have hL_conv := convexOn_lagrangianOfHamiltonian hconv hsup
  have hL_sup := superlinear_lagrangianOfHamiltonian hconv hsup
  obtain ⟨v₀, hv₀⟩ := exists_conjugate_maximizer hL_conv hL_sup p
  refine ⟨v₀, ?_⟩
  rw [← lagrangianOfHamiltonian_biconjugate hconv hsup p,
    lagrangianOfHamiltonian_eq_iSup hL_conv hL_sup p]
  apply le_antisymm
  · refine ciSup_le fun w => ?_
    simpa [real_inner_comm] using hv₀ w
  · have hbdd : BddAbove (Set.range fun w : E n => inner ℝ w p - lagrangianOfHamiltonian H x w) :=
      ⟨inner ℝ v₀ p - lagrangianOfHamiltonian H x v₀, by
        rintro _ ⟨w, rfl⟩; simpa [real_inner_comm] using hv₀ w⟩
    simpa [real_inner_comm] using le_ciSup hbdd v₀

private lemma continuous_gradient_of_contDiff {n : ℕ}
    {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  have heq : gradient φ = fun z => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ φ z) := by
    ext z; rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
    (hφ.continuous_fderiv one_ne_zero)

/-! ### Private `L¹`-velocity discounted FTC along forward paths -/

private lemma continuousOn_path_zero {n : ℕ} {x : E n} {h : ℝ} (hh : 0 ≤ h)
    {ω : ℝ → E n} (hω : IntervalIntegrable ω volume 0 h) :
    ContinuousOn (path x 0 ω) (Set.Icc 0 h) := by
  have h1 : ContinuousOn (fun r => ∫ τ in (0 : ℝ)..r, ω τ) (Set.Icc 0 h) := by
    have hint_icc : IntegrableOn ω (Set.uIcc 0 h) volume := by
      rw [Set.uIcc_of_le hh]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp hω
    have hprim := intervalIntegral.continuousOn_primitive_interval hint_icc
    simpa only [Set.uIcc_of_le hh] using hprim
  exact continuousOn_const.add h1

private lemma norm_path_zero_sub_le_integral {n : ℕ} {x : E n} {r h : ℝ}
    (hr : 0 ≤ r) (hrh : r ≤ h)
    {ω₁ ω₂ : ℝ → E n} (hω₁ : IntervalIntegrable ω₁ volume 0 h)
    (hω₂ : IntervalIntegrable ω₂ volume 0 h) :
    ‖path x 0 ω₁ r - path x 0 ω₂ r‖ ≤ ∫ τ in (0 : ℝ)..h, ‖ω₁ τ - ω₂ τ‖ := by
  have h1_int : IntervalIntegrable ω₁ volume 0 r :=
    hω₁.mono_set (by rw [uIcc_of_le hr, uIcc_of_le (hr.trans hrh)]; exact Icc_subset_Icc le_rfl hrh)
  have h2_int : IntervalIntegrable ω₂ volume 0 r :=
    hω₂.mono_set (by rw [uIcc_of_le hr, uIcc_of_le (hr.trans hrh)]; exact Icc_subset_Icc le_rfl hrh)
  have hdiff : path x 0 ω₁ r - path x 0 ω₂ r = ∫ τ in (0 : ℝ)..r, (ω₁ τ - ω₂ τ) := by
    unfold path
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1_int h2_int]
  rw [hdiff]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm hr (μ := volume)
    (f := fun τ => ω₁ τ - ω₂ τ)
  have hsub_int : IntervalIntegrable (fun τ => ‖ω₁ τ - ω₂ τ‖) volume 0 h := (hω₁.sub hω₂).norm
  have h2 : (∫ τ in (0 : ℝ)..r, ‖ω₁ τ - ω₂ τ‖) ≤ ∫ τ in (0 : ℝ)..h, ‖ω₁ τ - ω₂ τ‖ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hsub_int.mono_set (by
        rw [uIcc_of_le hr, uIcc_of_le (hr.trans hrh)]; exact Icc_subset_Icc le_rfl hrh))
      (hsub_int.mono_set (by
        rw [uIcc_of_le hrh, uIcc_of_le (hr.trans hrh)]; exact Icc_subset_Icc hr le_rfl))
    have hnn : 0 ≤ ∫ τ in r..h, ‖ω₁ τ - ω₂ τ‖ :=
      intervalIntegral.integral_nonneg hrh fun τ _ => norm_nonneg _
    linarith
  exact hnorm.trans h2

private lemma intervalIntegrable_fderiv_comp_path_zero {n : ℕ}
    {Φ : ℝ × E n → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {x : E n} {h : ℝ} (hh : 0 ≤ h)
    {ω : ℝ → E n} (hω : IntervalIntegrable ω volume 0 h) :
    IntervalIntegrable (fun r => fderiv ℝ Φ (r, path x 0 ω r) (1, ω r)) volume 0 h := by
  have hγ_cont : ContinuousOn (fun r => (r, path x 0 ω r)) (Set.Icc 0 h) :=
    continuousOn_id.prodMk (continuousOn_path_zero hh hω)
  have hfd_cont : ContinuousOn (fun r => fderiv ℝ Φ (r, path x 0 ω r)) (Set.Icc 0 h) :=
    (hΦ.continuous_fderiv one_ne_zero).comp_continuousOn hγ_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hfd_cont.norm
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, ⟨le_rfl, hh⟩, rfl⟩)
  have hmeas_fd : AEStronglyMeasurable (fun r => fderiv ℝ Φ (r, path x 0 ω r))
      (volume.restrict (Set.Ioc 0 h)) :=
    (hfd_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hmeas_v : AEStronglyMeasurable (fun r : ℝ => ((1 : ℝ), ω r))
      (volume.restrict (Set.Ioc 0 h)) :=
    aestronglyMeasurable_const.prodMk hω.1.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun r => fderiv ℝ Φ (r, path x 0 ω r) (1, ω r))
      (volume.restrict (Set.Ioc 0 h)) :=
    (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable (hmeas_fd.prodMk hmeas_v)
  have hdom : IntervalIntegrable (fun r => M * (1 + ‖ω r‖)) volume 0 h :=
    (intervalIntegrable_const.add hω.norm).const_mul M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at hdom ⊢
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hfd_le : ‖fderiv ℝ Φ (r, path x 0 ω r)‖ ≤ M := hM ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩
  have hpair : ‖((1 : ℝ), ω r)‖ ≤ 1 + ‖ω r‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
    exact max_le (by linarith [norm_nonneg (ω r)]) (by linarith)
  calc ‖fderiv ℝ Φ (r, path x 0 ω r) (1, ω r)‖
      ≤ ‖fderiv ℝ Φ (r, path x 0 ω r)‖ * ‖((1 : ℝ), ω r)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * (1 + ‖ω r‖) := mul_le_mul hfd_le hpair (norm_nonneg _) hM_nn

private lemma integral_fderiv_comp_path_zero {n : ℕ}
    {Φ : ℝ × E n → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {x : E n} {h : ℝ} (hh : 0 ≤ h)
    {ω : ℝ → E n} (hω : IntervalIntegrable ω volume 0 h) :
    (∫ r in (0 : ℝ)..h, fderiv ℝ Φ (r, path x 0 ω r) (1, ω r)) =
      Φ (h, path x 0 ω h) - Φ (0, x) := by
  have hint_lhs := intervalIntegrable_fderiv_comp_path_zero (x := x) hΦ hh hω
  suffices hε : ∀ ε > 0,
      |(∫ r in (0 : ℝ)..h, fderiv ℝ Φ (r, path x 0 ω r) (1, ω r)) -
        (Φ (h, path x 0 ω h) - Φ (0, x))| ≤ ε by
    by_contra hne
    have hpos : 0 < |(∫ r in (0 : ℝ)..h, fderiv ℝ Φ (r, path x 0 ω r) (1, ω r)) -
        (Φ (h, path x 0 ω h) - Φ (0, x))| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hε _ (half_pos hpos)]
  intro ε hε
  let Iω : ℝ := ∫ τ in (0 : ℝ)..h, ‖ω τ‖
  have hIω_nn : 0 ≤ Iω := intervalIntegral.integral_nonneg hh fun τ _ => norm_nonneg _
  let K : Set (ℝ × E n) := Set.Icc 0 h ×ˢ Metric.closedBall x (Iω + 1)
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x (Iω + 1))
  have hfd_cont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := hK_compact.bddAbove_image hfd_cont.norm.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ p ∈ K, ‖fderiv ℝ Φ p‖ ≤ M := fun p hp =>
    (hM₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hΦ.continuous.continuousAt
    (ε / 3) (by linarith)
  let Ctot : ℝ := h + Iω + 1
  have hCtot_pos : 0 < Ctot := by dsimp [Ctot]; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous hfd_cont.continuousOn)
    (ε / (3 * Ctot)) (by positivity)
  let η : ℝ := min (1 / 2) (min (δ₁ / 2) (min (δ₂ / 2) (ε / (3 * M))))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hind_int : Integrable ((Set.Ioc 0 h).indicator ω) volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp hω
  obtain ⟨g, _, hg_approx, hg_cont, hg_int_vol⟩ :=
    hind_int.exists_hasCompactSupport_integral_sub_le hη_pos
  have hg_int : IntervalIntegrable g volume 0 h := hg_cont.intervalIntegrable 0 h
  have hsub_le : (∫ τ in (0 : ℝ)..h, ‖ω τ - g τ‖) ≤ η := by
    rw [intervalIntegral.integral_of_le hh]
    have h1 : (∫ τ in Set.Ioc 0 h, ‖ω τ - g τ‖) =
        ∫ τ in Set.Ioc 0 h, ‖(Set.Ioc 0 h).indicator ω τ - g τ‖ :=
      setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by simp [Set.indicator_of_mem hτ]
    rw [h1]
    exact (setIntegral_le_integral (hind_int.sub hg_int_vol).norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans hg_approx
  have hpath_ω_mem : ∀ r ∈ Set.Icc 0 h, (r, path x 0 ω r) ∈ K := by
    intro r hr
    refine ⟨hr, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h0 : path x 0 (fun _ => (0 : E n)) r = x := by simp [path]
    have hle := norm_path_zero_sub_le_integral (x := x) hr.1 hr.2 hω
      (intervalIntegrable_const (μ := volume) (c := (0 : E n)))
    rw [h0] at hle
    simp only [sub_zero] at hle
    exact hle.trans (by dsimp [Iω]; linarith)
  have hpath_dist : ∀ r ∈ Set.Icc 0 h, ‖path x 0 ω r - path x 0 g r‖ ≤ η := fun r hr =>
    (norm_path_zero_sub_le_integral hr.1 hr.2 hω hg_int).trans hsub_le
  have hpath_g_mem : ∀ r ∈ Set.Icc 0 h, (r, path x 0 g r) ∈ K := by
    intro r hr
    refine ⟨hr, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖path x 0 ω r - x‖ ≤ Iω := by
      have h0 : path x 0 (fun _ => (0 : E n)) r = x := by simp [path]
      have hle := norm_path_zero_sub_le_integral (x := x) hr.1 hr.2 hω
        (intervalIntegrable_const (μ := volume) (c := (0 : E n)))
      rw [h0] at hle
      simpa [Iω] using hle
    have h2 : ‖path x 0 g r - path x 0 ω r‖ ≤ η := by rw [norm_sub_rev]; exact hpath_dist r hr
    have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htri : ‖path x 0 g r - x‖ ≤ ‖path x 0 g r - path x 0 ω r‖ + ‖path x 0 ω r - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (path x 0 g r - path x 0 ω r) (path x 0 ω r - x)
    linarith
  have hftc_g : (∫ r in (0 : ℝ)..h, fderiv ℝ Φ (r, path x 0 g r) (1, g r)) =
      Φ (h, path x 0 g h) - Φ (0, x) := by
    have hderiv : ∀ r ∈ Set.uIcc 0 h,
        HasDerivAt (fun τ => Φ (τ, path x 0 g τ)) (fderiv ℝ Φ (r, path x 0 g r) (1, g r)) r := by
      intro r _
      have hpath_d : HasDerivAt (path x 0 g) (g r) r := by
        have hprim := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hg_cont.continuousAt
        change HasDerivAt (fun τ => x + ∫ σ in (0 : ℝ)..τ, g σ) (g r) r
        exact hprim.const_add x
      exact (((hΦ.differentiable one_ne_zero).differentiableAt).hasFDerivAt).comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk hpath_d)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_fderiv_comp_path_zero (x := x) hΦ hh hg_int)
    have hpath0 : path x 0 g 0 = x := by simp [path]
    rwa [hpath0] at hval
  have hend : |Φ (h, path x 0 g h) - Φ (h, path x 0 ω h)| ≤ ε / 3 := by
    have hd : dist (h, path x 0 g h) (h, path x 0 ω h) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, norm_sub_rev]
      have hη_lt : η < δ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (by linarith)
      exact lt_of_le_of_lt (hpath_dist h ⟨hh, le_rfl⟩) hη_lt
    exact le_of_lt (by simpa [Real.dist_eq] using hδ₁ hd)
  have hint_g := intervalIntegrable_fderiv_comp_path_zero (x := x) hΦ hh hg_int
  have hint_diff :
      |(∫ r in (0 : ℝ)..h, fderiv ℝ Φ (r, path x 0 ω r) (1, ω r)) -
        (∫ r in (0 : ℝ)..h, fderiv ℝ Φ (r, path x 0 g r) (1, g r))| ≤ 2 * ε / 3 := by
    rw [← intervalIntegral.integral_sub hint_lhs hint_g]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm hh (μ := volume)
      (f := fun r => fderiv ℝ Φ (r, path x 0 ω r) (1, ω r) -
        fderiv ℝ Φ (r, path x 0 g r) (1, g r))
    rw [Real.norm_eq_abs] at hnorm
    have hdom_int : IntervalIntegrable
        (fun r => (ε / (3 * Ctot)) * (1 + ‖ω r‖) + M * ‖ω r - g r‖) volume 0 h :=
      ((intervalIntegrable_const.add hω.norm).const_mul _).add ((hω.sub hg_int).norm.const_mul _)
    have hpt : ∀ r ∈ Set.Icc 0 h,
        ‖fderiv ℝ Φ (r, path x 0 ω r) (1, ω r) - fderiv ℝ Φ (r, path x 0 g r) (1, g r)‖ ≤
          (ε / (3 * Ctot)) * (1 + ‖ω r‖) + M * ‖ω r - g r‖ := by
      intro r hr
      have hsplit : fderiv ℝ Φ (r, path x 0 ω r) (1, ω r) -
            fderiv ℝ Φ (r, path x 0 g r) (1, g r) =
          (fderiv ℝ Φ (r, path x 0 ω r) - fderiv ℝ Φ (r, path x 0 g r)) (1, ω r) +
            fderiv ℝ Φ (r, path x 0 g r) (0, ω r - g r) := by
        simp only [sub_apply]
        have hlin : fderiv ℝ Φ (r, path x 0 g r) (1, ω r) -
              fderiv ℝ Φ (r, path x 0 g r) (1, g r) =
            fderiv ℝ Φ (r, path x 0 g r) (0, ω r - g r) := by
          rw [← map_sub]; congr 1; ext <;> simp
        linarith
      rw [hsplit]
      have hd : dist (r, path x 0 ω r) (r, path x 0 g r) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        have hη_lt : η < δ₂ := lt_of_le_of_lt
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
        exact lt_of_le_of_lt (hpath_dist r hr) hη_lt
      have hfd_close : ‖fderiv ℝ Φ (r, path x 0 ω r) - fderiv ℝ Φ (r, path x 0 g r)‖ ≤
          ε / (3 * Ctot) := by
        have h := hδ₂ (r, path x 0 ω r) (hpath_ω_mem r hr) (r, path x 0 g r) (hpath_g_mem r hr) hd
        rw [dist_eq_norm] at h
        exact h.le
      have hpair1 : ‖((1 : ℝ), ω r)‖ ≤ 1 + ‖ω r‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
        exact max_le (by linarith [norm_nonneg (ω r)]) (by linarith)
      have hpair2 : ‖((0 : ℝ), ω r - g r)‖ = ‖ω r - g r‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      have ht1 := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hfd_close hpair1 (norm_nonneg _) (by positivity))
      have ht2 : ‖fderiv ℝ Φ (r, path x 0 g r) (0, ω r - g r)‖ ≤ M * ‖ω r - g r‖ := by
        calc ‖fderiv ℝ Φ (r, path x 0 g r) (0, ω r - g r)‖
            ≤ ‖fderiv ℝ Φ (r, path x 0 g r)‖ * ‖((0 : ℝ), ω r - g r)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * ‖ω r - g r‖ := by
              rw [hpair2]
              exact mul_le_mul_of_nonneg_right (hM_bound _ (hpath_g_mem r hr)) (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hmono := intervalIntegral.integral_mono_on hh (hint_lhs.sub hint_g).norm hdom_int hpt
    have hdom_eval :
        (∫ r in (0 : ℝ)..h, ((ε / (3 * Ctot)) * (1 + ‖ω r‖) + M * ‖ω r - g r‖)) ≤ 2 * ε / 3 := by
      rw [intervalIntegral.integral_add ((intervalIntegrable_const.add hω.norm).const_mul _)
        ((hω.sub hg_int).norm.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hω.norm,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      have hterm1 : (ε / (3 * Ctot)) * (h + Iω) ≤ ε / 3 := by
        have hlt : h + Iω ≤ Ctot := by dsimp [Ctot]; linarith
        calc (ε / (3 * Ctot)) * (h + Iω) ≤ (ε / (3 * Ctot)) * Ctot :=
              mul_le_mul_of_nonneg_left hlt (by positivity)
          _ = ε / 3 := by field_simp [hCtot_pos.ne']
      have hterm2 : M * (∫ r in (0 : ℝ)..h, ‖ω r - g r‖) ≤ ε / 3 := by
        have hη_le : η ≤ ε / (3 * M) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        calc
            M * (∫ r in (0 : ℝ)..h, ‖ω r - g r‖) ≤ M * η :=
            mul_le_mul_of_nonneg_left hsub_le hM_pos.le
          _ ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left hη_le hM_pos.le
          _ = ε / 3 := by field_simp [hM_pos.ne']
      linarith
    exact hnorm.trans (hmono.trans hdom_eval)
  rw [hftc_g] at hint_diff
  have htri :
      (∫ r in (0 : ℝ)..h, fderiv ℝ Φ (r, path x 0 ω r) (1, ω r)) -
          (Φ (h, path x 0 ω h) - Φ (0, x)) =
      ((∫ r in (0 : ℝ)..h, fderiv ℝ Φ (r, path x 0 ω r) (1, ω r)) -
          (Φ (h, path x 0 g h) - Φ (0, x))) +
        (Φ (h, path x 0 g h) - Φ (h, path x 0 ω h)) := by ring
  rw [htri]
  exact (abs_add_le _ _).trans (by linarith)

private lemma discounted_test_ftc_of_L1 {n : ℕ} {lam : ℝ}
    {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x : E n} {h : ℝ} (hh : 0 ≤ h)
    {ω : ℝ → E n} (hω : IntervalIntegrable ω volume 0 h) :
    IntervalIntegrable
      (fun s => Real.exp (-(lam * s)) * (-lam * φ (path x 0 ω s) + ⟪gradient φ (path x 0 ω s),
          ω s⟫))
      volume 0 h ∧
    Real.exp (-(lam * h)) * φ (path x 0 ω h) - φ x =
      ∫ s in (0 : ℝ)..h,
        Real.exp (-(lam * s)) * (-lam * φ (path x 0 ω s) + ⟪gradient φ (path x 0 ω s), ω s⟫) := by
  let Φ : ℝ × E n → ℝ := fun q => Real.exp (-(lam * q.1)) * φ q.2
  have hΦ : ContDiff ℝ 1 Φ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst).neg).mul (hφ.comp contDiff_snd)
  have hfd_eq : ∀ (s : ℝ) (z w : E n),
      fderiv ℝ Φ (s, z) (1, w) = Real.exp (-(lam * s)) * (-lam * φ z + ⟪gradient φ z, w⟫) := by
    intro s z w
    have hlin : HasDerivAt (fun r : ℝ => -(lam * r)) (-lam) s := by
      simpa [neg_mul] using (hasDerivAt_id s).const_mul (-lam)
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-(lam * r)))
        (Real.exp (-(lam * s)) * (-lam)) s := hlin.exp
    have h1 := hexp.hasFDerivAt.comp (s, z) (ContinuousLinearMap.fst ℝ ℝ (E n)).hasFDerivAt
    have hφ_fd : HasFDerivAt φ (fderiv ℝ φ z) z := (hφ.differentiable one_ne_zero z).hasFDerivAt
    have h2 := hφ_fd.comp (s, z) (ContinuousLinearMap.snd ℝ ℝ (E n)).hasFDerivAt
    have hmul : HasFDerivAt Φ _ (s, z) := h1.mul h2
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
    have hgrad : (fderiv ℝ φ z) w = ⟪gradient φ z, w⟫ := by simp [gradient]
    rw [hgrad]
    ring
  have hint_raw := intervalIntegrable_fderiv_comp_path_zero (x := x) hΦ hh hω
  have hftc_raw := integral_fderiv_comp_path_zero (x := x) hΦ hh hω
  refine ⟨hint_raw.congr (fun s _ => hfd_eq s (path x 0 ω s) (ω s)), ?_⟩
  have hcongr : (∫ s in (0 : ℝ)..h, fderiv ℝ Φ (s, path x 0 ω s) (1, ω s)) =
      ∫ s in (0 : ℝ)..h,
        Real.exp (-(lam * s)) * (-lam * φ (path x 0 ω s) + ⟪gradient φ (path x 0 ω s), ω s⟫) :=
    intervalIntegral.integral_congr fun s _ => hfd_eq s (path x 0 ω s) (ω s)
  rw [← hcongr, hftc_raw]
  simp [Φ]

/-! ### Subsolution half (Item 4) -/

/-- **Subsolution half of Theorem 2.18** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 647–668; following Theorem 2.11 subsolution test at
lines 380–411): for `λ > 0` and `H` bounded/uniformly continuous on `ℝⁿ × B(0, R)`, convex and
uniformly superlinear in `p`, `u = discountedLagrangianValue (lagrangianOfHamiltonian H) lam` is
a static viscosity subsolution of `λ u + H(x, Du) = 0` in `ℝⁿ` (omitting `H ∈ C²`). -/
theorem discountedLagrangianValue_isStaticViscositySubsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p)
      (discountedLagrangianValue (lagrangianOfHamiltonian H) lam) := by
  let L := lagrangianOfHamiltonian H
  let u := discountedLagrangianValue L lam
  obtain ⟨cL, hL_lb⟩ := lagrangianOfHamiltonian_lower_bound hH_bdd hH_conv hH_sup
  have hL_cont : Continuous (Function.uncurry L) :=
    continuous_of_uniformContinuousOn_balls fun R hR =>
      lagrangianOfHamiltonian_uniformContinuousOn_ball hH_bdd hH_uc hH_conv hH_sup hR
  obtain ⟨Ku, hKu⟩ :=
      exists_lipschitzWith_discountedLagrangianValue hlam hH_bdd hH_uc hH_conv hH_sup
  rw [isStaticViscositySubsolution_iff_contDiff isOpen_univ hKu.continuous.continuousOn]
  intro φ hφ x₀ _ hmax
  let φ' : E n → ℝ := fun z => φ z + (u x₀ - φ x₀)
  have hφ'_cd : ContDiff ℝ 1 φ' := hφ.add contDiff_const
  have hφ'_grad : ∀ z, gradient φ' z = gradient φ z := fun z => by
    simp only [gradient, φ', fderiv_add_const]
  have hφ'_x0 : φ' x₀ = u x₀ := by simp [φ']
  obtain ⟨r, hr_pos, hr_le⟩ := Metric.eventually_nhds_iff.mp hmax
  have hu_le_φ' : ∀ z, dist z x₀ < r → u z ≤ φ' z := by
    intro z hz
    have h := hr_le hz
    dsimp only [u] at *; linarith [show u z - φ z ≤ u x₀ - φ x₀ from h]
  suffices hpt : ∀ v : E n, lam * u x₀ + (⟪gradient φ x₀, v⟫ - L x₀ v) ≤ 0 by
    obtain ⟨v₀, hv₀⟩ := exists_velocity_maximizer (hH_conv x₀) (superlinear_of_uniform hH_sup x₀)
      (gradient φ x₀)
    have h0 := hpt v₀
    dsimp only [L] at h0
    linarith
  intro v
  let ω : ℝ → E n := fun _ => -v
  have hpath_eq : ∀ s : ℝ, path x₀ 0 ω s = x₀ - s • v := fun s => by
    simp [path, ω, sub_eq_add_neg]
  have hpath_cont : Continuous (path x₀ 0 ω) := by
    have : path x₀ 0 ω = fun s => x₀ - s • v := funext hpath_eq
    rw [this]; exact continuous_const.sub (continuous_id.smul continuous_const)
  let g : ℝ → ℝ := fun s => Real.exp (-(lam * s)) *
    (Function.uncurry L (path x₀ 0 ω s, v) - lam * φ' (path x₀ 0 ω s) -
      ⟪gradient φ' (path x₀ 0 ω s), v⟫)
  have hg_cont : Continuous g := by
    have hexp : Continuous (fun s : ℝ => Real.exp (-(lam * s))) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
    have hLc : Continuous (fun s => Function.uncurry L (path x₀ 0 ω s, v)) :=
      hL_cont.comp (hpath_cont.prodMk continuous_const)
    have hφc : Continuous (fun s => lam * φ' (path x₀ 0 ω s)) :=
      continuous_const.mul (hφ'_cd.continuous.comp hpath_cont)
    have hgradc : Continuous (fun s => ⟪gradient φ' (path x₀ 0 ω s), v⟫) :=
      ((continuous_gradient_of_contDiff hφ'_cd).comp hpath_cont).inner continuous_const
    exact hexp.mul ((hLc.sub hφc).sub hgradc)
  have hint_nonneg : ∀ t : ℝ, 0 ≤ t → t < r / (‖v‖ + 1) → 0 ≤ ∫ s in (0 : ℝ)..t, g s := by
    intro t ht htr
    have hdist_xt : dist (path x₀ 0 ω t) x₀ < r := by
      rw [hpath_eq t, dist_eq_norm, show x₀ - t • v - x₀ = -(t • v) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg ht]
      have hpos : 0 < ‖v‖ + 1 := by positivity
      have h3 : t * (‖v‖ + 1) < r := (lt_div_iff₀ hpos).mp htr
      nlinarith
    have hu_t : u (path x₀ 0 ω t) ≤ φ' (path x₀ 0 ω t) := hu_le_φ' _ hdist_xt
    have hL_cont_s : Continuous (fun s => Real.exp (-(lam * s)) *
        Function.uncurry L (path x₀ 0 ω s, v)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (hL_cont.comp (hpath_cont.prodMk continuous_const))
    have hL_int : IntervalIntegrable
        (fun s => Real.exp (-(lam * s)) * L (path x₀ 0 ω s) (-ω s)) volume 0 t :=
      (hL_cont_s.intervalIntegrable 0 t).congr fun s _ => by simp [ω]
    have hω_int : IntervalIntegrable ω volume 0 t := intervalIntegrable_const
    have hdpp_le := discountedLagrangianValue_le_segment hlam hL_lb x₀ ht hω_int hL_int
    obtain ⟨hftc_int, hftc_eq⟩ := discounted_test_ftc_of_L1 (x := x₀) (lam := lam) hφ'_cd ht hω_int
    have hsum : (∫ s in (0 : ℝ)..t, g s) =
        (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x₀ 0 ω s) (-ω s)) +
          ∫ s in (0 : ℝ)..t,
            Real.exp (-(lam * s)) * (-lam * φ' (path x₀ 0 ω s) + ⟪gradient φ' (path x₀ 0 ω s), ω s⟫)
                := by
      rw [← intervalIntegral.integral_add hL_int hftc_int]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hneg : -ω s = v := by simp [ω]
      have hinn : ⟪gradient φ' (path x₀ 0 ω s), ω s⟫ = -⟪gradient φ' (path x₀ 0 ω s), v⟫ := by
        simp [ω, inner_neg_right]
      dsimp only [g, Function.uncurry]; rw [hneg, hinn]; ring
    have hexp_mul : Real.exp (-(lam * t)) * u (path x₀ 0 ω t) ≤
        Real.exp (-(lam * t)) * φ' (path x₀ 0 ω t) :=
      mul_le_mul_of_nonneg_left hu_t (Real.exp_pos _).le
    change discountedLagrangianValue L lam x₀ ≤ _ at hdpp_le
    dsimp only [u] at hu_t hφ'_x0 ⊢; linarith
  have hg0_nn : 0 ≤ g 0 := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (-(g 0) / 2)
      (by linarith)
    let t : ℝ := min (δ / 2) (r / (2 * (‖v‖ + 1)))
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by positivity)
    have ht_lt : t < r / (‖v‖ + 1) := (min_le_right _ _).trans_lt (by
      have hpos : 0 < ‖v‖ + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hpos]; nlinarith)
    have h1 := hint_nonneg t ht_pos.le ht_lt
    have h2 : (∫ s in (0 : ℝ)..t, g s) ≤ ∫ _ in (0 : ℝ)..t, (g 0 / 2) := by
      refine intervalIntegral.integral_mono_on ht_pos.le (hg_cont.intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs => ?_
      have hd : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      have hgs := hδ hd
      rw [Real.dist_eq] at hgs
      linarith [(abs_lt.mp hgs).2]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    nlinarith
  have hg0_eq : g 0 = L x₀ v - lam * u x₀ - ⟪gradient φ x₀, v⟫ := by
    simp [g, hpath_eq 0, hφ'_x0, hφ'_grad]
  linarith

/-! ### Supersolution half (Item 5) -/

/-- **Supersolution half of Theorem 2.18** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 647–668; following Theorem 2.11 supersolution test at
lines 412–459 with `CauchyValueViscosity.lean`'s uniform superlinearity and `L¹`-FTC estimates):
`discountedLagrangianValue (lagrangianOfHamiltonian H) lam` is a static viscosity supersolution
of `λ u + H(x, Du) = 0` in `ℝⁿ`. -/
theorem discountedLagrangianValue_isStaticViscositySupersolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    IsStaticViscositySupersolution Set.univ (fun x r p => lam * r + H x p)
      (discountedLagrangianValue (lagrangianOfHamiltonian H) lam) := by
  let L := lagrangianOfHamiltonian H
  let u := discountedLagrangianValue L lam
  obtain ⟨cL, hL_lb⟩ := lagrangianOfHamiltonian_lower_bound hH_bdd hH_conv hH_sup
  obtain ⟨Cu, hCu⟩ := exists_abs_le_discountedLagrangianValue hlam hH_bdd hH_conv hH_sup
  have hH_cont : Continuous (Function.uncurry H) := continuous_of_uniformContinuousOn_balls hH_uc
  obtain ⟨Ku, hKu⟩ :=
      exists_lipschitzWith_discountedLagrangianValue hlam hH_bdd hH_uc hH_conv hH_sup
  rw [isStaticViscositySupersolution_iff_contDiff isOpen_univ hKu.continuous.continuousOn]
  intro ψ hψ x₀ _ hmin
  let ψ' : E n → ℝ := fun z => ψ z + (u x₀ - ψ x₀)
  have hψ'_cd : ContDiff ℝ 1 ψ' := hψ.add contDiff_const
  have hψ'_grad : ∀ z, gradient ψ' z = gradient ψ z := fun z => by
    simp only [gradient, ψ', fderiv_add_const]
  have hψ'_x0 : ψ' x₀ = u x₀ := by simp [ψ']
  obtain ⟨r, hr_pos, hr_ge⟩ := Metric.eventually_nhds_iff.mp hmin
  have hψ'_le_u : ∀ z, dist z x₀ < r → ψ' z ≤ u z := by
    intro z hz
    have h := hr_ge hz
    dsimp only [u] at *; linarith [show u x₀ - ψ x₀ ≤ u z - ψ z from h]
  let G : E n → ℝ := fun z => lam * ψ' z + H z (gradient ψ' z)
  have hG_cont : Continuous G :=
    (continuous_const.mul hψ'_cd.continuous).add
      (hH_cont.comp (continuous_id.prodMk (continuous_gradient_of_contDiff hψ'_cd)))
  have hG_x0 : G x₀ = lam * u x₀ + H x₀ (gradient ψ x₀) := by simp [G, hψ'_x0, hψ'_grad]
  suffices hη_all : ∀ η > 0, 0 ≤ G x₀ + η by
    by_contra hlt; push Not at hlt
    linarith [hη_all (-(G x₀) / 2) (by linarith)]
  intro η hη
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := x₀)) η hη
  let δ : ℝ := min r δ₁
  have hδ_pos : 0 < δ := lt_min hr_pos hδ₁_pos
  let B : ℝ := max (Real.exp lam * (Cu + 1 + |cL| / lam)) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : ℝ := 2 * B / δ + 1
  obtain ⟨M₁, hM₁⟩ := lagrangianOfHamiltonian_uniform_superlinear hH_bdd hH_conv hH_sup K
  let M : ℝ := max M₁ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let h : ℝ := min 1 (min (δ / 2) (δ / (4 * M)))
  have hh_pos : 0 < h := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hh_le1 : h ≤ 1 := min_le_left _ _
  have hh_lt_δ : h < δ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hMh_lt : M * h < δ / 2 := by
    have h1 : h ≤ δ / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : M * (δ / (4 * M)) = δ / 4 := by field_simp [hM_pos.ne']
    nlinarith
  have hint_exp_pos : 0 < ∫ s in (0 : ℝ)..h, Real.exp (-(lam * s)) :=
    intervalIntegral.integral_pos hh_pos
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
      (fun s _ => (Real.exp_pos _).le) ⟨0, Set.left_mem_Icc.mpr hh_pos.le, Real.exp_pos _⟩
  suffices hε_all : ∀ ε, 0 < ε → ε < 1 →
      -ε ≤ (G x₀ + η) * ∫ s in (0 : ℝ)..h, Real.exp (-(lam * s)) by
    have hprod_nn : 0 ≤ (G x₀ + η) * ∫ s in (0 : ℝ)..h, Real.exp (-(lam * s)) := by
      by_contra hlt; push Not at hlt
      let ε := min (1 / 2) (-((G x₀ + η) * ∫ s in (0 : ℝ)..h, Real.exp (-(lam * s))) / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
      linarith [hε_all ε hε_pos ((min_le_left _ _).trans_lt (by norm_num)),
        min_le_right (1 / 2) (-((G x₀ + η) * ∫ s in (0 : ℝ)..h, Real.exp (-(lam * s))) / 2)]
    exact nonneg_of_mul_nonneg_left hprod_nn hint_exp_pos
  intro ε hε_pos hε_lt1
  have hne : {r' : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x₀ ω ∧
      r' = discountedLagrangianAction L lam x₀ ω}.Nonempty :=
    ⟨_, 0, discountedLagrangianAdmissible_zero L hlam x₀, rfl⟩
  obtain ⟨_, ⟨ω, hω, rfl⟩, hω_near⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (discountedLagrangianValue L lam x₀) hε_pos)
  obtain ⟨hω_shift, hsplit⟩ := discountedLagrangianAction_split hh_pos.le hω
  have hu_h_le := discountedLagrangianValue_le_action hlam hL_lb hω_shift
  have hdisc_near : (∫ s in (0 : ℝ)..h, Real.exp (-(lam * s)) * L (path x₀ 0 ω s) (-ω s)) +
      Real.exp (-(lam * h)) * u (path x₀ 0 ω h) < u x₀ + ε := by
    have hexp_nn : 0 ≤ Real.exp (-(lam * h)) := (Real.exp_pos _).le
    change discountedLagrangianAction L lam x₀ ω < u x₀ + ε at hω_near
    nlinarith
  have hL_Ioi_sum : IntegrableOn
      (fun s => Real.exp (-(lam * s)) * (L (path x₀ 0 ω s) (-ω s) + |cL|)) (Set.Ioi 0) volume := by
    have h2 : IntegrableOn (fun s => Real.exp (-(lam * s)) * |cL|) (Set.Ioi 0) volume := by
      have hexp : IntegrableOn (fun s : ℝ => Real.exp (-(lam * s))) (Set.Ioi 0) volume := by
        rw [show (fun s : ℝ => Real.exp (-(lam * s))) = fun s => Real.exp (-lam * s) from
          funext fun s => by rw [neg_mul]]
        exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
      exact hexp.mul_const |cL|
    refine (hω.2.add h2).congr_fun (fun s _ => by dsimp; ring) measurableSet_Ioi
  have hIoc_bound : (∫ s in Set.Ioc 0 h,
        Real.exp (-(lam * s)) * (L (path x₀ 0 ω s) (-ω s) + |cL|)) ≤ Cu + 1 + |cL| / lam := by
    have hmono := setIntegral_mono_set hL_Ioi_sum (Filter.Eventually.of_forall fun s => by
      have hnn : 0 ≤ L (path x₀ 0 ω s) (-ω s) + |cL| := by
        linarith [hL_lb (path x₀ 0 ω s) (-ω s), neg_abs_le cL]
      exact mul_nonneg (Real.exp_pos _).le hnn)
      ((Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) h ⊆ Set.Ioi 0).eventuallyLE)
    have hcalc : (∫ s in Set.Ioi 0, Real.exp (-(lam * s)) * (L (path x₀ 0 ω s) (-ω s) + |cL|)) =
        discountedLagrangianAction L lam x₀ ω + |cL| / lam := by
      have h2 : IntegrableOn (fun s => Real.exp (-(lam * s)) * |cL|) (Set.Ioi 0) volume := by
        rw [show (fun s : ℝ => Real.exp (-(lam * s)) * |cL|) =
            fun s => Real.exp (-lam * s) * |cL| from funext fun s => by rw [neg_mul]]
        exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const |cL|
      have hval2 : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(lam * s)) * |cL|) = |cL| / lam := by
        rw [show (fun s : ℝ => Real.exp (-(lam * s)) * |cL|) =
            fun s => Real.exp (-lam * s) * |cL| from funext fun s => by rw [neg_mul],
          MeasureTheory.integral_mul_const |cL| (fun s => Real.exp (-lam * s)),
          integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
        simp [div_eq_mul_inv, mul_comm]
      rw [← hval2]
      dsimp only [discountedLagrangianAction]
      rw [← MeasureTheory.integral_add hω.2 h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
    have hu_ub : u x₀ ≤ Cu := (abs_le.mp (hCu x₀)).2
    change discountedLagrangianAction L lam x₀ ω < u x₀ + ε at hω_near
    linarith
  have hL_st_int : IntervalIntegrable (fun s => L (path x₀ 0 ω s) (-ω s)) volume 0 h := by
    have hsum_Ioc : IntegrableOn (fun s => L (path x₀ 0 ω s) (-ω s) + |cL|)
        (Set.Ioc 0 h) volume := by
      have hsub : Set.Ioc (0 : ℝ) h ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
      have hdom := (hL_Ioi_sum.mono_set hsub).const_mul (Real.exp lam)
      refine hdom.mono' ?_ ?_
      · have hexp_meas : AEStronglyMeasurable (fun s : ℝ => Real.exp (lam * s))
            (volume.restrict (Set.Ioc 0 h)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        have hm := hexp_meas.mul (hL_Ioi_sum.mono_set hsub).aestronglyMeasurable
        refine hm.congr (Filter.Eventually.of_forall fun s => ?_)
        simp only [Pi.mul_apply]
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hnn : 0 ≤ L (path x₀ 0 ω s) (-ω s) + |cL| := by
          linarith [hL_lb (path x₀ 0 ω s) (-ω s), neg_abs_le cL]
        have hexp_le : Real.exp (-lam) ≤ Real.exp (-(lam * s)) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.2.trans hh_le1])
        have hmul : Real.exp (-lam) * (L (path x₀ 0 ω s) (-ω s) + |cL|) ≤
            Real.exp (-(lam * s)) * (L (path x₀ 0 ω s) (-ω s) + |cL|) :=
          mul_le_mul_of_nonneg_right hexp_le hnn
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos lam).le
        have hcancel : Real.exp lam * (Real.exp (-lam) * (L (path x₀ 0 ω s) (-ω s) + |cL|)) =
            L (path x₀ 0 ω s) (-ω s) + |cL| := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hcancel.symm.trans_le hmul2
    have hcL_int : IntervalIntegrable (fun _ : ℝ => |cL|) volume 0 h := intervalIntegrable_const
    have hIoc := hsum_Ioc.sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mp hcL_int)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mpr ?_
    exact hIoc.congr_fun (fun s _ => by dsimp; ring) measurableSet_Ioc
  have hL_bound : (∫ s in (0 : ℝ)..h, (L (path x₀ 0 ω s) (-ω s) + |cL|)) ≤ B := by
    rw [intervalIntegral.integral_of_le hh_pos.le]
    have h1 : (∫ s in Set.Ioc 0 h, (L (path x₀ 0 ω s) (-ω s) + |cL|)) ≤
        ∫ s in Set.Ioc 0 h,
          Real.exp lam * (Real.exp (-(lam * s)) * (L (path x₀ 0 ω s) (-ω s) + |cL|)) := by
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mp
          (hL_st_int.add (intervalIntegrable_const (μ := volume) (c := |cL|))))
        ((hL_Ioi_sum.mono_set Set.Ioc_subset_Ioi_self).const_mul (Real.exp lam))
        measurableSet_Ioc fun s hs => ?_
      have hnn : 0 ≤ L (path x₀ 0 ω s) (-ω s) + |cL| := by
        linarith [hL_lb (path x₀ 0 ω s) (-ω s), neg_abs_le cL]
      have hexp_le : Real.exp (-lam) ≤ Real.exp (-(lam * s)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2.trans hh_le1])
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le hnn)
        (Real.exp_pos lam).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    rw [integral_const_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hIoc_bound (Real.exp_pos lam).le).trans
      (le_max_left _ _))
  have hpt_vel : ∀ τ, ‖ω τ‖ ≤ (δ / (2 * B)) * (L (path x₀ 0 ω τ) (-ω τ) + |cL|) + M := by
    intro τ
    have hL_nn : 0 ≤ L (path x₀ 0 ω τ) (-ω τ) + |cL| := by
      linarith [hL_lb (path x₀ 0 ω τ) (-ω τ), neg_abs_le cL]
    by_cases hM_case : M ≤ ‖-ω τ‖
    · have hsup_v := hM₁ (path x₀ 0 ω τ) (-ω τ) ((le_max_left M₁ 1).trans hM_case)
      rw [norm_neg] at hM_case hsup_v
      have h1 : (2 * B / δ) * ‖ω τ‖ ≤ L (path x₀ 0 ω τ) (-ω τ) + |cL| := by
        dsimp only [K] at hsup_v; linarith [norm_nonneg (ω τ), abs_nonneg cL]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ / (2 * B))
      have hcancel : (δ / (2 * B)) * ((2 * B / δ) * ‖ω τ‖) = ‖ω τ‖ := by
        field_simp [hδ_pos.ne', hB_pos.ne']
      linarith
    · rw [norm_neg] at hM_case; have hlt : ‖ω τ‖ < M := not_le.mp hM_case
      have hterm_nn : 0 ≤ (δ / (2 * B)) * (L (path x₀ 0 ω τ) (-ω τ) + |cL|) := by positivity
      linarith
  have hω_0h : IntervalIntegrable ω volume 0 h := hω.1 h hh_pos.le
  have hint_vel : (∫ τ in (0 : ℝ)..h, ‖ω τ‖) < δ := by
    have hcL_int : IntervalIntegrable (fun _ : ℝ => |cL|) volume 0 h := intervalIntegrable_const
    have hM_int : IntervalIntegrable (fun _ : ℝ => M) volume 0 h := intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on hh_pos.le hω_0h.norm
      (((hL_st_int.add hcL_int).const_mul (δ / (2 * B))).add hM_int)
      fun τ _ => hpt_vel τ
    rw [intervalIntegral.integral_add ((hL_st_int.add hcL_int).const_mul (δ / (2 * B))) hM_int,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hterm1 : (δ / (2 * B)) * (∫ τ in (0 : ℝ)..h, (L (path x₀ 0 ω τ) (-ω τ) + |cL|)) ≤
        δ / 2 := by
      calc
          (δ / (2 * B)) * _ ≤ (δ / (2 * B)) * B :=
          mul_le_mul_of_nonneg_left hL_bound (by positivity)
        _ = δ / 2 := by field_simp [hB_pos.ne']
    linarith
  have hdisp : ∀ s ∈ Set.Icc 0 h, dist (path x₀ 0 ω s) x₀ < δ := by
    intro s hs
    have h0 : path x₀ 0 (fun _ => (0 : E n)) s = x₀ := by simp [path]
    have hle := norm_path_zero_sub_le_integral (x := x₀) hs.1 hs.2 hω_0h
      (intervalIntegrable_const (μ := volume) (c := (0 : E n)))
    rw [h0] at hle
    simp only [sub_zero] at hle
    simpa only [dist_eq_norm, sub_zero] using lt_of_le_of_lt hle hint_vel
  have hψ'_yt : ψ' (path x₀ 0 ω h) ≤ u (path x₀ 0 ω h) :=
    hψ'_le_u _ ((hdisp h ⟨hh_pos.le, le_rfl⟩).trans_le (min_le_left _ _))
  obtain ⟨hftc_int, hftc_eq⟩ := discounted_test_ftc_of_L1 (x := x₀) (lam := lam) hψ'_cd hh_pos.le
    hω_0h
  have hL_disc_int : IntervalIntegrable
      (fun s => Real.exp (-(lam * s)) * L (path x₀ 0 ω s) (-ω s)) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mpr
      (hω.2.mono_set Set.Ioc_subset_Ioi_self)
  have hL_neg_int : IntervalIntegrable
      (fun s => -(Real.exp (-(lam * s)) * L (path x₀ 0 ω s) (-ω s))) volume 0 h :=
    hL_disc_int.neg
  have h_eq : ∀ s, Real.exp (-(lam * s)) *
        (lam * ψ' (path x₀ 0 ω s) - ⟪gradient ψ' (path x₀ 0 ω s), ω s⟫ -
          L (path x₀ 0 ω s) (-ω s)) =
      -(Real.exp (-(lam * s)) * L (path x₀ 0 ω s) (-ω s)) -
        Real.exp (-(lam * s)) * (-lam * ψ' (path x₀ 0 ω s) +
          ⟪gradient ψ' (path x₀ 0 ω s), ω s⟫) := fun s => by ring
  have hint_bound : (∫ s in (0 : ℝ)..h, Real.exp (-(lam * s)) *
        (lam * ψ' (path x₀ 0 ω s) - ⟪gradient ψ' (path x₀ 0 ω s), ω s⟫ -
          L (path x₀ 0 ω s) (-ω s))) ≤
      (G x₀ + η) * ∫ s in (0 : ℝ)..h, Real.exp (-(lam * s)) := by
    have hint_lhs : IntervalIntegrable (fun s => Real.exp (-(lam * s)) *
        (lam * ψ' (path x₀ 0 ω s) - ⟪gradient ψ' (path x₀ 0 ω s), ω s⟫ -
          L (path x₀ 0 ω s) (-ω s))) volume 0 h :=
      (hL_neg_int.sub hftc_int).congr fun s _ => (h_eq s).symm
    have hexp_int : IntervalIntegrable (fun s : ℝ => Real.exp (-(lam * s))) volume 0 h :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 h
    have hint_rhs := hexp_int.const_mul (G x₀ + η)
    have hmono := intervalIntegral.integral_mono_on hh_pos.le hint_lhs hint_rhs fun s hs => ?_
    · rw [intervalIntegral.integral_const_mul] at hmono; exact hmono
    · have hfenchel := fenchel_ineq_hamiltonian (hH_conv (path x₀ 0 ω s))
        (superlinear_of_uniform hH_sup (path x₀ 0 ω s)) (gradient ψ' (path x₀ 0 ω s)) (-ω s)
      have hG_close : G (path x₀ 0 ω s) < G x₀ + η := by
        have h1 := hδ₁ ((hdisp s hs).trans_le (min_le_right _ _))
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2]
      have hinn : ⟪gradient ψ' (path x₀ 0 ω s), -ω s⟫ = -⟪gradient ψ' (path x₀ 0 ω s), ω s⟫ :=
        inner_neg_right _ _
      have hpt : lam * ψ' (path x₀ 0 ω s) - ⟪gradient ψ' (path x₀ 0 ω s), ω s⟫ -
          L (path x₀ 0 ω s) (-ω s) ≤ G x₀ + η := by
        dsimp only [G, L] at hG_close hfenchel ⊢; linarith
      rw [mul_comm (G x₀ + η)]
      exact mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
  have hcomb : (∫ s in (0 : ℝ)..h, Real.exp (-(lam * s)) *
        (lam * ψ' (path x₀ 0 ω s) - ⟪gradient ψ' (path x₀ 0 ω s), ω s⟫ -
          L (path x₀ 0 ω s) (-ω s))) =
      -(∫ s in (0 : ℝ)..h, Real.exp (-(lam * s)) * L (path x₀ 0 ω s) (-ω s)) -
        (Real.exp (-(lam * h)) * ψ' (path x₀ 0 ω h) - ψ' x₀) := by
    rw [intervalIntegral.integral_congr fun s _ => h_eq s,
      intervalIntegral.integral_sub hL_neg_int hftc_int,
      intervalIntegral.integral_neg, hftc_eq]
  have hexp_mul : Real.exp (-(lam * h)) * ψ' (path x₀ 0 ω h) ≤
      Real.exp (-(lam * h)) * u (path x₀ 0 ω h) :=
    mul_le_mul_of_nonneg_left hψ'_yt (Real.exp_pos _).le
  linarith

/-! ### Theorem 2.18: discounted Lagrangian value function is a viscosity solution -/

/-- **Theorem 2.18** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`,
lines 647–665): for `λ > 0` and `H : ℝⁿ × ℝⁿ → ℝ` bounded and uniformly continuous on
`ℝⁿ × B(0, R)` for each `R > 0`, convex in `p`, and uniformly superlinear in `p`, the discounted
Lagrangian value function `u(x) = inf_ω ∫₀^∞ e^{-λ s} L(path x 0 ω s, -ω s) ds`
(`L = lagrangianOfHamiltonian H`) is a static viscosity solution of `λ u + H(x, Du) = 0` in `ℝⁿ`.

The book's additional hypothesis `H ∈ C²` is not used and is omitted, making the formal theorem
stronger. -/
theorem discountedLagrangianValue_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p)
      (PDEBase.Control.discountedLagrangianValue (lagrangianOfHamiltonian H) lam) :=
  ⟨discountedLagrangianValue_isStaticViscositySubsolution hlam hH_bdd hH_uc hH_conv hH_sup,
   discountedLagrangianValue_isStaticViscositySupersolution hlam hH_bdd hH_uc hH_conv hH_sup⟩

end PDEBase.HamiltonJacobi
