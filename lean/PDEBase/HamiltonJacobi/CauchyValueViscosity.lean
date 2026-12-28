/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.CauchyValue
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# The Cauchy Value Function is a Viscosity Solution

This file formalizes Theorem 2.25 (`thm: optimal control formula for Cauchy problem`,
`chapter2-HJ.tex`, lines 816–820; proof in `appendix-HJ-problems.tex`, lines 522–603, Solution to
Exercise 2.22) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*.

Given a Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` that is bounded and uniformly continuous on `ℝⁿ × B(0, R)`
for every `R > 0`, convex in `p`, and uniformly superlinear in `p`, its Legendre transform
`L = lagrangianOfHamiltonian H` satisfies Lemma 2.20 (`LagrangianOfHamiltonian`).
For any bounded initial datum `u₀ : ℝⁿ → ℝ`, the Cauchy value function
`(t, x) ↦ cauchyValue L u₀ x t` (`PDEBase.Control.CauchyValue`) is a viscosity solution of
`∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝⁿ` with `u(x, 0) = u₀(x)`.

## Proof outline (Tran, `appendix-HJ-problems.tex`, lines 522–603)

* **Subsolution** (`cauchyValue_isViscositySubsolution`): for `φ ∈ C¹` touching `u` from above at
  `(t₀, x₀)` and any constant velocity `v ∈ ℝⁿ`, comparing via `cauchyValue_dpp` along the straight
  path `γ(r) = x₀ + (r - t₀) • v` and letting `s → t₀⁻` gives `∂_t φ(t₀, x₀) + ⟪D_x φ(t₀, x₀), v⟫
  ≤ L(x₀, v)`; applying biconjugation `H(x₀, ·) = L(x₀, ·)*` yields `∂_t φ + H(x₀, D_x φ) ≤ 0`.
* **Supersolution** (`cauchyValue_isViscositySupersolution`): for `φ ∈ C¹` touching `u` from below
  at `(t₀, x₀)`, fix `η > 0`, choose `δ > 0` from continuity of `(r, y) ↦ ∂_t φ(r, y) +
  H(y, D_x φ(r, y))` at `(t₀, x₀)` and the local minimum neighborhood, and choose `M > 0` from
  uniform superlinearity of `L`. For any nearly optimal admissible velocity `ω` with
  `cauchyAction L u₀ x₀ t₀ ω < u(x₀, t₀) + ε` (`0 < ε < 1`), splitting `F = {r ∈ [s, t₀] :
  M ≤ ‖ω r‖}` keeps `path x₀ t₀ ω r` inside `B(x₀, δ)` for all `r ∈ [s, t₀]` once `s` is close to
  `t₀`. Integrating `d/dr φ(r, γ(r))` via `L¹` approximation by continuous velocities and applying
  Fenchel's inequality gives `-ε < (t₀ - s) * (∂_t φ(t₀, x₀) + H(x₀, D_x φ(t₀, x₀)) + η)`;
  letting `ε → 0⁺` and `η → 0⁺` concludes the proof.

## Main declarations

* `PDEBase.HamiltonJacobi.cauchyValue_isViscositySubsolution`
* `PDEBase.HamiltonJacobi.cauchyValue_isViscositySupersolution`
* `PDEBase.HamiltonJacobi.cauchyValue_isViscositySolution`
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral
open AnalysisBase.Convex PDEBase.Control
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Helper lemmas for `H`, `L`, and `cauchyValue` -/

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
        rintro _ ⟨w, rfl⟩
        simpa [real_inner_comm] using hv₀ w⟩
    have hle := le_ciSup hbdd v₀
    simpa [real_inner_comm] using hle

private lemma cauchyValue_abs_le {n : ℕ}
    {L : E n → E n → ℝ} {u₀ : E n → ℝ} {cL M_L M₀ t₀ : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v)
    (hL0_ub : ∀ z, L z 0 ≤ M_L)
    (hu₀_bdd : ∀ z, |u₀ z| ≤ M₀)
    (ht₀ : 0 ≤ t₀) :
    ∀ x : E n, ∀ t ∈ Set.Icc (0 : ℝ) t₀,
      |cauchyValue L u₀ x t| ≤ max |cL| (max M_L 0) * t₀ + max M₀ 0 := by
  intro x t ht
  have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
  have hML_nn : 0 ≤ max M_L 0 := le_max_right _ _
  have hM_nn : 0 ≤ max |cL| (max M_L 0) := le_trans (abs_nonneg cL) (le_max_left _ _)
  have hu₀_lb : ∀ z, -M₀ ≤ u₀ z := fun z => (abs_le.mp (hu₀_bdd z)).1
  have hu₀_ub : ∀ z, u₀ z ≤ M₀ := fun z => (abs_le.mp (hu₀_bdd z)).2
  have hne : {r : ℝ | ∃ ω : ℝ → E n,
      CauchyAdmissible L x t ω ∧ r = cauchyAction L u₀ x t ω}.Nonempty :=
    ⟨cauchyAction L u₀ x t 0, 0, cauchyAdmissible_zero L x t, rfl⟩
  have hlow : -(max |cL| (max M_L 0) * t₀ + max M₀ 0) ≤ cauchyValue L u₀ x t := by
    refine le_csInf hne ?_
    rintro _ ⟨ω, hω, rfl⟩
    unfold cauchyAction
    have hint : cL * t ≤ ∫ r in (0 : ℝ)..t, L (path x t ω r) (ω r) := by
      have h := intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hω.2
        fun r _ => hL_lb (path x t ω r) (ω r)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    have h1 : -|cL| * t ≤ cL * t :=
      mul_le_mul_of_nonneg_right (neg_abs_le cL) ht.1
    have h2 : |cL| * t ≤ max |cL| (max M_L 0) * t₀ :=
      mul_le_mul (le_max_left _ _) ht.2 ht.1 hM_nn
    have h3 : -max M₀ 0 ≤ u₀ (path x t ω 0) :=
      (neg_le_neg (le_max_left M₀ 0)).trans (hu₀_lb _)
    linarith
  have hup : cauchyValue L u₀ x t ≤ max |cL| (max M_L 0) * t₀ + max M₀ 0 := by
    have hle := cauchyValue_le_action hL_lb hu₀_lb ht.1 (cauchyAdmissible_zero L x t)
    unfold cauchyAction at hle
    have hpath0 : ∀ r, path x t (0 : ℝ → E n) r = x := fun r => by simp [path]
    simp only [hpath0, Pi.zero_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have h1 : t * L x 0 ≤ max |cL| (max M_L 0) * t₀ := by
      have ha : t * L x 0 ≤ t * max M_L 0 :=
        mul_le_mul_of_nonneg_left ((hL0_ub x).trans (le_max_left _ _)) ht.1
      have hb : t * max M_L 0 ≤ t₀ * max |cL| (max M_L 0) :=
        mul_le_mul ht.2 (le_max_right _ _) hML_nn ht₀
      linarith
    have h2 : u₀ x ≤ max M₀ 0 := (hu₀_ub x).trans (le_max_left _ _)
    linarith
  exact abs_le.mpr ⟨hlow, hup⟩

/-! ### Chain-rule FTC for `C¹` functions along `L¹`-velocity paths -/

private lemma continuousOn_path {n : ℕ} {x : E n} {s t : ℝ} (hst : s ≤ t)
    {ω : ℝ → E n} (hω : IntervalIntegrable ω volume s t) :
    ContinuousOn (path x t ω) (Set.Icc s t) := by
  have h1 : ContinuousOn (fun r => ∫ τ in t..r, ω τ) (Set.Icc s t) := by
    have hint_icc : IntegrableOn ω (Set.uIcc t s) volume := by
      rw [Set.uIcc_of_ge hst]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp hω
    have hprim := intervalIntegral.continuousOn_primitive_interval hint_icc
    simpa only [Set.uIcc_of_ge hst] using hprim
  exact continuousOn_const.add h1

private lemma intervalIntegrable_fderiv_comp_path {n : ℕ}
    {φ : ℝ × E n → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x : E n} {s t : ℝ} (hst : s ≤ t)
    {ω : ℝ → E n} (hω : IntervalIntegrable ω volume s t) :
    IntervalIntegrable (fun r => fderiv ℝ φ (r, path x t ω r) (1, ω r)) volume s t := by
  have hγ_cont : ContinuousOn (fun r => (r, path x t ω r)) (Set.Icc s t) :=
    continuousOn_id.prodMk (continuousOn_path hst hω)
  have hfd_cont : ContinuousOn (fun r => fderiv ℝ φ (r, path x t ω r)) (Set.Icc s t) :=
    (hφ.continuous_fderiv one_ne_zero).comp_continuousOn hγ_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hfd_cont.norm
  have hM_nn : 0 ≤ M := by
    have : ‖fderiv ℝ φ (s, path x t ω s)‖ ≤ M := hM ⟨s, ⟨le_rfl, hst⟩, rfl⟩
    exact (norm_nonneg _).trans this
  have hmeas_fd : AEStronglyMeasurable (fun r => fderiv ℝ φ (r, path x t ω r))
      (volume.restrict (Set.Ioc s t)) :=
    (hfd_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hmeas_v : AEStronglyMeasurable (fun r : ℝ => ((1 : ℝ), ω r))
      (volume.restrict (Set.Ioc s t)) :=
    aestronglyMeasurable_const.prodMk hω.1.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun r => fderiv ℝ φ (r, path x t ω r) (1, ω r))
      (volume.restrict (Set.Ioc s t)) :=
    (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable (hmeas_fd.prodMk hmeas_v)
  have hdom : IntervalIntegrable (fun r => M * (1 + ‖ω r‖)) volume s t :=
    (intervalIntegrable_const.add hω.norm).const_mul M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hdom ⊢
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr_icc : r ∈ Set.Icc s t := ⟨hr.1.le, hr.2⟩
  have hfd_le : ‖fderiv ℝ φ (r, path x t ω r)‖ ≤ M := hM ⟨r, hr_icc, rfl⟩
  have hpair : ‖((1 : ℝ), ω r)‖ ≤ 1 + ‖ω r‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
    exact max_le (by linarith [norm_nonneg (ω r)]) (by linarith)
  calc ‖fderiv ℝ φ (r, path x t ω r) (1, ω r)‖
      ≤ ‖fderiv ℝ φ (r, path x t ω r)‖ * ‖((1 : ℝ), ω r)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * (1 + ‖ω r‖) := mul_le_mul hfd_le hpair (norm_nonneg _) hM_nn

private lemma norm_path_sub_le_integral {n : ℕ} {x : E n} {s t r : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t)
    {ω₁ ω₂ : ℝ → E n} (hω₁ : IntervalIntegrable ω₁ volume s t)
    (hω₂ : IntervalIntegrable ω₂ volume s t) :
    ‖path x t ω₁ r - path x t ω₂ r‖ ≤ ∫ τ in s..t, ‖ω₁ τ - ω₂ τ‖ := by
  have hdiff : path x t ω₁ r - path x t ω₂ r = -(∫ τ in r..t, (ω₁ τ - ω₂ τ)) := by
    unfold path
    have hω₁_rt : IntervalIntegrable ω₁ volume r t := hω₁.mono_set (by
      rw [uIcc_of_le hrt, uIcc_of_le (hsr.trans hrt)]; exact Icc_subset_Icc hsr le_rfl)
    have hω₂_rt : IntervalIntegrable ω₂ volume r t := hω₂.mono_set (by
      rw [uIcc_of_le hrt, uIcc_of_le (hsr.trans hrt)]; exact Icc_subset_Icc hsr le_rfl)
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hω₁_rt.symm hω₂_rt.symm,
      intervalIntegral.integral_symm r t]
  rw [hdiff, norm_neg]
  have h1 := intervalIntegral.norm_integral_le_integral_norm hrt (μ := volume)
    (f := fun τ => ω₁ τ - ω₂ τ)
  have hsub_int : IntervalIntegrable (fun τ => ‖ω₁ τ - ω₂ τ‖) volume s t := (hω₁.sub hω₂).norm
  have h2 : (∫ τ in r..t, ‖ω₁ τ - ω₂ τ‖) ≤ ∫ τ in s..t, ‖ω₁ τ - ω₂ τ‖ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hsub_int.mono_set (by
        rw [uIcc_of_le hsr, uIcc_of_le (hsr.trans hrt)]; exact Icc_subset_Icc le_rfl hrt))
      (hsub_int.mono_set (by
        rw [uIcc_of_le hrt, uIcc_of_le (hsr.trans hrt)]; exact Icc_subset_Icc hsr le_rfl))
    have hnn : 0 ≤ ∫ τ in s..r, ‖ω₁ τ - ω₂ τ‖ :=
      intervalIntegral.integral_nonneg hsr fun τ _ => norm_nonneg _
    linarith
  exact h1.trans h2

/-- Fundamental theorem of calculus for a `C¹` function `φ : ℝ × ℝⁿ → ℝ` composed with
`r ↦ (r, path x t ω r)` for an `L¹` velocity `ω` on `[s, t]`, proved by `L¹` approximation of `ω`
by compactly supported continuous velocities. -/
private lemma integral_fderiv_comp_path {n : ℕ}
    {φ : ℝ × E n → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x : E n} {s t : ℝ} (hst : s ≤ t)
    {ω : ℝ → E n} (hω : IntervalIntegrable ω volume s t) :
    (∫ r in s..t, fderiv ℝ φ (r, path x t ω r) (1, ω r)) =
      φ (t, x) - φ (s, path x t ω s) := by
  have hint_lhs := intervalIntegrable_fderiv_comp_path (x := x) hφ hst hω
  suffices hε : ∀ ε > 0,
      |(∫ r in s..t, fderiv ℝ φ (r, path x t ω r) (1, ω r)) -
        (φ (t, x) - φ (s, path x t ω s))| ≤ ε by
    by_contra hne
    have hpos : 0 < |(∫ r in s..t, fderiv ℝ φ (r, path x t ω r) (1, ω r)) -
        (φ (t, x) - φ (s, path x t ω s))| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hε _ (half_pos hpos)]
  intro ε hε
  let Iω : ℝ := ∫ τ in s..t, ‖ω τ‖
  have hIω_nn : 0 ≤ Iω := intervalIntegral.integral_nonneg hst fun τ _ => norm_nonneg _
  let R : ℝ := Iω + 1
  let K : Set (ℝ × E n) := Set.Icc s t ×ˢ Metric.closedBall x R
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x R)
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := hK_compact.bddAbove_image hfd_cont.norm.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ p ∈ K, ‖fderiv ℝ φ p‖ ≤ M := fun p hp =>
    (hM₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  -- Continuity of φ at (s, path x t ω s)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hφ.continuous.continuousAt
    (ε / 3) (by linarith)
  -- Uniform continuity of fderiv φ on compact K
  let Ctot : ℝ := (t - s) + Iω + 1
  have hCtot_pos : 0 < Ctot := by dsimp [Ctot]; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous hfd_cont.continuousOn)
    (ε / (3 * Ctot)) (by positivity)
  let η : ℝ := min (1 / 2) (min (δ₁ / 2) (min (δ₂ / 2) (ε / (3 * M))))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  -- Approximate ω on Ioc s t by a continuous function g in L¹
  have hind_int : Integrable ((Set.Ioc s t).indicator ω) volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hω
  obtain ⟨g, _, hg_approx, hg_cont, hg_int_vol⟩ :=
    hind_int.exists_hasCompactSupport_integral_sub_le hη_pos
  have hg_int : IntervalIntegrable g volume s t := hg_cont.intervalIntegrable s t
  have hsub_le : (∫ τ in s..t, ‖ω τ - g τ‖) ≤ η := by
    rw [intervalIntegral.integral_of_le hst]
    have h1 : (∫ τ in Set.Ioc s t, ‖ω τ - g τ‖) =
        ∫ τ in Set.Ioc s t, ‖(Set.Ioc s t).indicator ω τ - g τ‖ :=
      setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by simp [Set.indicator_of_mem hτ]
    rw [h1]
    have h2 : (∫ τ in Set.Ioc s t, ‖(Set.Ioc s t).indicator ω τ - g τ‖) ≤
        ∫ τ, ‖(Set.Ioc s t).indicator ω τ - g τ‖ :=
      setIntegral_le_integral (hind_int.sub hg_int_vol).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    exact h2.trans hg_approx
  -- Every point along both paths stays in K
  have hpath_ω_mem : ∀ r ∈ Set.Icc s t, (r, path x t ω r) ∈ K := by
    intro r hr
    refine ⟨hr, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h0 : path x t (fun _ => (0 : E n)) r = x := by simp [path]
    have hle := norm_path_sub_le_integral (x := x) hr.1 hr.2 hω
      (intervalIntegrable_const (c := (0 : E n)))
    rw [h0] at hle
    simp only [sub_zero] at hle
    exact hle.trans (by dsimp [R, Iω]; linarith)
  have hpath_dist : ∀ r ∈ Set.Icc s t, ‖path x t ω r - path x t g r‖ ≤ η := fun r hr =>
    (norm_path_sub_le_integral hr.1 hr.2 hω hg_int).trans hsub_le
  have hpath_g_mem : ∀ r ∈ Set.Icc s t, (r, path x t g r) ∈ K := by
    intro r hr
    refine ⟨hr, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖path x t ω r - x‖ ≤ Iω := by
      have h0 : path x t (fun _ => (0 : E n)) r = x := by simp [path]
      have hle := norm_path_sub_le_integral (x := x) hr.1 hr.2 hω
        (intervalIntegrable_const (c := (0 : E n)))
      rw [h0] at hle
      simpa [Iω] using hle
    have h2 : ‖path x t g r - path x t ω r‖ ≤ η := by
      rw [norm_sub_rev]; exact hpath_dist r hr
    have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htri : ‖path x t g r - x‖ ≤ ‖path x t g r - path x t ω r‖ + ‖path x t ω r - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (path x t g r - path x t ω r) (path x t ω r - x)
    dsimp [R]
    linarith
  -- Ordinary FTC for the smooth-path approximation g
  have hftc_g : (∫ r in s..t, fderiv ℝ φ (r, path x t g r) (1, g r)) =
      φ (t, x) - φ (s, path x t g s) := by
    have hderiv : ∀ r ∈ Set.uIcc s t,
        HasDerivAt (fun τ => φ (τ, path x t g τ)) (fderiv ℝ φ (r, path x t g r) (1, g r)) r := by
      intro r _
      have hpath_d : HasDerivAt (path x t g) (g r) r := by
        have hprim := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t r)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hg_cont.continuousAt
        change HasDerivAt (fun τ => x + ∫ σ in t..τ, g σ) (g r) r
        exact hprim.const_add x
      have hpair_d : HasDerivAt (fun τ => (τ, path x t g τ)) (1, g r) r :=
        (hasDerivAt_id r).prodMk hpath_d
      exact (((hφ.differentiable one_ne_zero).differentiableAt).hasFDerivAt).comp_hasDerivAt r
        hpair_d
    have hint_g := intervalIntegrable_fderiv_comp_path (x := x) hφ hst hg_int
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g
    have hpath_t : path x t g t = x := by simp [path]
    rwa [hpath_t] at hval
  -- Endpoint difference ≤ ε / 3
  have hend : |φ (s, path x t g s) - φ (s, path x t ω s)| ≤ ε / 3 := by
    have hd : dist (s, path x t g s) (s, path x t ω s) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, norm_sub_rev]
      have hη_lt : η < δ₁ :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
      exact lt_of_le_of_lt (hpath_dist s ⟨le_rfl, hst⟩) hη_lt
    exact (le_of_lt (by simpa [Real.dist_eq] using hδ₁ hd))
  -- Integral difference ≤ 2 * ε / 3
  have hint_g := intervalIntegrable_fderiv_comp_path (x := x) hφ hst hg_int
  have hint_diff :
      |(∫ r in s..t, fderiv ℝ φ (r, path x t ω r) (1, ω r)) -
        (∫ r in s..t, fderiv ℝ φ (r, path x t g r) (1, g r))| ≤ 2 * ε / 3 := by
    rw [← intervalIntegral.integral_sub hint_lhs hint_g]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm hst (μ := volume)
      (f := fun r => fderiv ℝ φ (r, path x t ω r) (1, ω r) -
        fderiv ℝ φ (r, path x t g r) (1, g r))
    rw [Real.norm_eq_abs] at hnorm
    have hdom_int : IntervalIntegrable
        (fun r => (ε / (3 * Ctot)) * (1 + ‖ω r‖) + M * ‖ω r - g r‖) volume s t :=
      ((intervalIntegrable_const.add hω.norm).const_mul _).add ((hω.sub hg_int).norm.const_mul _)
    have hpt : ∀ r ∈ Set.Icc s t,
        ‖fderiv ℝ φ (r, path x t ω r) (1, ω r) - fderiv ℝ φ (r, path x t g r) (1, g r)‖ ≤
          (ε / (3 * Ctot)) * (1 + ‖ω r‖) + M * ‖ω r - g r‖ := by
      intro r hr
      have hsplit : fderiv ℝ φ (r, path x t ω r) (1, ω r) -
            fderiv ℝ φ (r, path x t g r) (1, g r) =
          (fderiv ℝ φ (r, path x t ω r) - fderiv ℝ φ (r, path x t g r)) (1, ω r) +
            fderiv ℝ φ (r, path x t g r) (0, ω r - g r) := by
        simp only [sub_apply]
        have hlin : fderiv ℝ φ (r, path x t g r) (1, ω r) -
              fderiv ℝ φ (r, path x t g r) (1, g r) =
            fderiv ℝ φ (r, path x t g r) (0, ω r - g r) := by
          rw [← map_sub]; congr 1; ext <;> simp
        linarith
      rw [hsplit]
      have hd : dist (r, path x t ω r) (r, path x t g r) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        have hη_lt : η < δ₂ :=
          lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            (by linarith)
        exact lt_of_le_of_lt (hpath_dist r hr) hη_lt
      have hfd_close : ‖fderiv ℝ φ (r, path x t ω r) - fderiv ℝ φ (r, path x t g r)‖ ≤
          ε / (3 * Ctot) := by
        have h := hδ₂ (r, path x t ω r) (hpath_ω_mem r hr) (r, path x t g r) (hpath_g_mem r hr) hd
        rw [dist_eq_norm] at h
        exact h.le
      have hpair1 : ‖((1 : ℝ), ω r)‖ ≤ 1 + ‖ω r‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
        exact max_le (by linarith [norm_nonneg (ω r)]) (by linarith)
      have hpair2 : ‖((0 : ℝ), ω r - g r)‖ = ‖ω r - g r‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      have ht1 : ‖(fderiv ℝ φ (r, path x t ω r) - fderiv ℝ φ (r, path x t g r)) (1, ω r)‖ ≤
          (ε / (3 * Ctot)) * (1 + ‖ω r‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hfd_close hpair1 (norm_nonneg _) (by positivity))
      have ht2 : ‖fderiv ℝ φ (r, path x t g r) (0, ω r - g r)‖ ≤ M * ‖ω r - g r‖ := by
        calc ‖fderiv ℝ φ (r, path x t g r) (0, ω r - g r)‖
            ≤ ‖fderiv ℝ φ (r, path x t g r)‖ * ‖((0 : ℝ), ω r - g r)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * ‖ω r - g r‖ := by
              rw [hpair2]
              exact mul_le_mul_of_nonneg_right (hM_bound _ (hpath_g_mem r hr)) (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hmono := intervalIntegral.integral_mono_on hst (hint_lhs.sub hint_g).norm hdom_int hpt
    have hdom_eval :
        (∫ r in s..t, ((ε / (3 * Ctot)) * (1 + ‖ω r‖) + M * ‖ω r - g r‖)) ≤ 2 * ε / 3 := by
      rw [intervalIntegral.integral_add ((intervalIntegrable_const.add hω.norm).const_mul _)
        ((hω.sub hg_int).norm.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hω.norm,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hterm1 : (ε / (3 * Ctot)) * ((t - s) + Iω) ≤ ε / 3 := by
        have hlt : (t - s) + Iω ≤ Ctot := by dsimp [Ctot]; linarith
        calc (ε / (3 * Ctot)) * ((t - s) + Iω) ≤ (ε / (3 * Ctot)) * Ctot :=
              mul_le_mul_of_nonneg_left hlt (by positivity)
          _ = ε / 3 := by field_simp [hCtot_pos.ne']
      have hterm2 : M * (∫ r in s..t, ‖ω r - g r‖) ≤ ε / 3 := by
        have hη_le : η ≤ ε / (3 * M) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        calc M * (∫ r in s..t, ‖ω r - g r‖) ≤ M * η := mul_le_mul_of_nonneg_left hsub_le hM_pos.le
          _ ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left hη_le hM_pos.le
          _ = ε / 3 := by field_simp [hM_pos.ne']
      linarith
    exact hnorm.trans (hmono.trans hdom_eval)
  rw [hftc_g] at hint_diff
  have htri :
      (∫ r in s..t, fderiv ℝ φ (r, path x t ω r) (1, ω r)) - (φ (t, x) - φ (s, path x t ω s)) =
      ((∫ r in s..t, fderiv ℝ φ (r, path x t ω r) (1, ω r)) - (φ (t, x) - φ (s, path x t g s))) -
        (φ (s, path x t g s) - φ (s, path x t ω s)) := by ring
  rw [htri]
  exact (abs_sub _ _).trans (by linarith)

/-! ### Subsolution half of Theorem 2.25 -/

/-- **Subsolution half of Theorem 2.25** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 816–820; proof `appendix-HJ-problems.tex`, lines 526–550):
For `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` for all `R > 0`, convex and uniformly
superlinear in `p`, and bounded `u₀`, `(t, x) ↦ cauchyValue (lagrangianOfHamiltonian H) u₀ x t` is
a viscosity subsolution of `∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem cauchyValue_isViscositySubsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ z, |u₀ z| ≤ M₀) :
    IsViscositySubsolution (Set.Ioi (0 : ℝ))
      (fun _ x D => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      (fun p => PDEBase.Control.cauchyValue (lagrangianOfHamiltonian H) u₀ p.2 p.1) := by
  let L := lagrangianOfHamiltonian H
  obtain ⟨cL, hL_lb⟩ := lagrangianOfHamiltonian_lower_bound hH_bdd hH_conv hH_sup
  obtain ⟨M₀, hM₀⟩ := hu₀_bdd
  have hu₀_lb : ∀ z, -M₀ ≤ u₀ z := fun z => (abs_le.mp (hM₀ z)).1
  have hL_cont : Continuous (Function.uncurry L) :=
    continuous_of_uniformContinuousOn_balls fun R hR =>
      lagrangianOfHamiltonian_uniformContinuousOn_ball hH_bdd hH_uc hH_conv hH_sup hR
  intro φ hφ t₀ ht₀ x₀ hmax
  replace hmax := (isLocalMaxOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmax
  have ht₀_pos : 0 < t₀ := ht₀
  let D : E n →L[ℝ] ℝ :=
    (fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E n))
  let p : E n := (InnerProductSpace.toDual ℝ (E n)).symm D
  have hp_apply : ∀ v : E n, inner ℝ p v = fderiv ℝ φ (t₀, x₀) (0, v) := fun v => by
    have h : inner ℝ p v = D v := InnerProductSpace.toDual_symm_apply
    simpa [D] using h
  -- For any constant velocity v, ∂_t φ(t₀, x₀) + ⟪p, v⟫ - L(x₀, v) ≤ 0
  have hpoint : ∀ v : E n, fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v - L x₀ v ≤ 0 := by
    intro v
    let ω : ℝ → E n := fun _ => v
    have hpath_eq : ∀ r, path x₀ t₀ ω r = x₀ + (r - t₀) • v := fun r => by
      simp [path, ω]
    have hL_path_cont : Continuous (fun r => L (path x₀ t₀ ω r) v) := by
      have hpair : Continuous (fun r => (x₀ + (r - t₀) • v, v)) :=
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).prodMk
          continuous_const
      simpa only [hpath_eq, Function.comp_def, Function.uncurry] using hL_cont.comp hpair
    have hω_adm : CauchyAdmissible L x₀ t₀ ω :=
      ⟨intervalIntegrable_const, hL_path_cont.intervalIntegrable 0 t₀⟩
    -- Derivative of h ↦ φ(t₀ - h, x₀ - h • v) at h = 0
    have hcurve : HasDerivAt (fun h : ℝ => (t₀ - h, x₀ - h • v)) ((-1 : ℝ), -v) 0 := by
      have h1' : HasDerivAt (fun h : ℝ => t₀ - h) (0 - 1 : ℝ) 0 :=
        (hasDerivAt_const (0 : ℝ) t₀).sub (hasDerivAt_id (0 : ℝ))
      have h1 : HasDerivAt (fun h : ℝ => t₀ - h) (-1 : ℝ) 0 := by
        simpa only [zero_sub] using h1'
      have h2' : HasDerivAt (fun h : ℝ => x₀ - h • v) (0 - (1 : ℝ) • v) 0 :=
        (hasDerivAt_const (0 : ℝ) x₀).sub ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have h2 : HasDerivAt (fun h : ℝ => x₀ - h • v) (-v) 0 := by
        simpa only [one_smul, zero_sub] using h2'
      exact h1.prodMk h2
    have hφ_diff : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀, x₀) :=
      ((hφ.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have hcomp : HasDerivAt (fun h : ℝ => φ (t₀ - h, x₀ - h • v))
        (-(fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v)) 0 := by
      have hφ_diff' : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀ - 0, x₀ - (0 : ℝ) • v) := by
        simpa only [sub_zero, zero_smul] using hφ_diff
      have hc := hφ_diff'.comp_hasDerivAt 0 hcurve
      have hval : fderiv ℝ φ (t₀, x₀) (-1, -v) = -(fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v) := by
        have hdecomp : ((-1 : ℝ), -v) = -((1 : ℝ), (0 : E n)) + -((0 : ℝ), v) := by
          ext <;> simp
        rw [hdecomp, map_add, map_neg, map_neg, hp_apply]
        ring
      rwa [hval] at hc
    -- Limit of (φ(t₀, x₀) - φ(t₀ - h, x₀ - h • v)) / h as h → 0⁺
    have htend_lhs : Tendsto (fun h : ℝ => (φ (t₀, x₀) - φ (t₀ - h, x₀ - h • v)) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v)) := by
      have hsl := hcomp.tendsto_slope_zero_right
      simp only [sub_zero, zero_smul, smul_eq_mul] at hsl
      have hneg := hsl.neg
      simp only [neg_neg] at hneg
      refine hneg.congr fun h => ?_
      simp only [zero_add]
      ring
    -- Limit of (∫ r in (t₀ - h)..t₀, L(γ r) v) / h as h → 0⁺
    have htend_rhs : Tendsto
        (fun h : ℝ => (∫ r in (t₀ - h)..t₀, L (path x₀ t₀ ω r) v) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (L x₀ v)) := by
      have hprim : HasDerivAt (fun s => ∫ r in t₀..s, L (path x₀ t₀ ω r) v)
          (L (path x₀ t₀ ω t₀) v) t₀ :=
        intervalIntegral.integral_hasDerivAt_right (hL_path_cont.intervalIntegrable t₀ t₀)
          (hL_path_cont.stronglyMeasurableAtFilter volume (𝓝 t₀)) hL_path_cont.continuousAt
      have hshift : HasDerivAt (fun h : ℝ => ∫ r in t₀..(t₀ - h), L (path x₀ t₀ ω r) v)
          (-L x₀ v) 0 := by
        have hsub' : HasDerivAt (fun h : ℝ => t₀ - h) (0 - 1 : ℝ) 0 :=
          (hasDerivAt_const (0 : ℝ) t₀).sub (hasDerivAt_id (0 : ℝ))
        have hsub : HasDerivAt (fun h : ℝ => t₀ - h) (-1 : ℝ) 0 := by
          simpa only [zero_sub] using hsub'
        have hprim' : HasDerivAt (fun s => ∫ r in t₀..s, L (path x₀ t₀ ω r) v)
            (L (path x₀ t₀ ω t₀) v) (t₀ - 0) := by
          simpa only [sub_zero] using hprim
        have hc := hprim'.comp 0 hsub
        have hpt0 : path x₀ t₀ ω t₀ = x₀ := by simp [path]
        simpa only [hpt0, Function.comp_def, mul_neg_one] using hc
      have hsl := hshift.tendsto_slope_zero_right
      simp only [sub_zero, intervalIntegral.integral_same, smul_eq_mul] at hsl
      have hneg := hsl.neg
      simp only [neg_neg] at hneg
      refine hneg.congr fun h => ?_
      rw [intervalIntegral.integral_symm t₀ (t₀ - h)]
      simp only [zero_add]
      ring
    -- Eventual inequality on 𝓝[>] 0 via DPP and local max
    have hev_ineq : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
        (φ (t₀, x₀) - φ (t₀ - h, x₀ - h • v)) / h ≤
          (∫ r in (t₀ - h)..t₀, L (path x₀ t₀ ω r) v) / h := by
      have hcont_c : ContinuousAt (fun h : ℝ => (t₀ - h, x₀ - h • v)) 0 :=
        hcurve.continuousAt
      have hmem : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
          cauchyValue L u₀ (x₀ - h • v) (t₀ - h) - φ (t₀ - h, x₀ - h • v) ≤
            cauchyValue L u₀ x₀ t₀ - φ (t₀, x₀) := by
        have h1 : (fun h : ℝ => (t₀ - h, x₀ - h • v)) 0 = (t₀, x₀) := by simp
        filter_upwards [hcont_c.tendsto.eventually (h1 ▸ hmax)] with h hh
        simpa only [L, sub_zero, zero_smul] using hh
      have hmem_right : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
          cauchyValue L u₀ (x₀ - h • v) (t₀ - h) - φ (t₀ - h, x₀ - h • v) ≤
            cauchyValue L u₀ x₀ t₀ - φ (t₀, x₀) :=
        nhdsWithin_le_nhds hmem
      have hpos_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
      have hlt_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < t₀ :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht₀_pos)
      filter_upwards [hmem_right, hpos_ev, hlt_ev] with h hloc hh_pos hh_lt
      have hs0 : 0 ≤ t₀ - h := by linarith
      have hst : t₀ - h ≤ t₀ := by linarith
      have hdpp := cauchyValue_dpp hL_lb hu₀_lb x₀ hs0 hst
      have hbdd_rhs : BddBelow {r : ℝ | ∃ ω' : ℝ → E n, CauchyAdmissible L x₀ t₀ ω' ∧
          r = (∫ τ in (t₀ - h)..t₀, L (path x₀ t₀ ω' τ) (ω' τ)) +
              cauchyValue L u₀ (path x₀ t₀ ω' (t₀ - h)) (t₀ - h)} := by
        refine ⟨cL * t₀ + (-M₀), ?_⟩
        rintro _ ⟨ω', hω', rfl⟩
        have hL_st : IntervalIntegrable (fun τ => L (path x₀ t₀ ω' τ) (ω' τ)) volume (t₀ - h) t₀ :=
          hω'.2.mono_set (by
            rw [uIcc_of_le hst, uIcc_of_le ht₀_pos.le]; exact Icc_subset_Icc hs0 le_rfl)
        have h1 : cL * h ≤ ∫ τ in (t₀ - h)..t₀, L (path x₀ t₀ ω' τ) (ω' τ) := by
          have hi := intervalIntegral.integral_mono_on hst intervalIntegrable_const hL_st
            fun τ _ => hL_lb _ _
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi
        have hne_s : {r : ℝ | ∃ ω₁ : ℝ → E n,
            CauchyAdmissible L (path x₀ t₀ ω' (t₀ - h)) (t₀ - h) ω₁ ∧
            r = cauchyAction L u₀ (path x₀ t₀ ω' (t₀ - h)) (t₀ - h) ω₁}.Nonempty :=
          ⟨_, 0, cauchyAdmissible_zero _ _ _, rfl⟩
        have h2 : cL * (t₀ - h) + (-M₀) ≤ cauchyValue L u₀ (path x₀ t₀ ω' (t₀ - h)) (t₀ - h) := by
          refine le_csInf hne_s ?_
          rintro _ ⟨ω₁, hω₁, rfl⟩
          unfold cauchyAction
          have hi := intervalIntegral.integral_mono_on hs0 intervalIntegrable_const hω₁.2
            fun τ _ => hL_lb _ _
          have h1' : cL * (t₀ - h) ≤ ∫ τ in (0 : ℝ)..(t₀ - h),
              L (path (path x₀ t₀ ω' (t₀ - h)) (t₀ - h) ω₁ τ) (ω₁ τ) := by
            simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi
          linarith [hu₀_lb (path (path x₀ t₀ ω' (t₀ - h)) (t₀ - h) ω₁ 0)]
        linarith
      have hdpp_le : cauchyValue L u₀ x₀ t₀ ≤
          (∫ τ in (t₀ - h)..t₀, L (path x₀ t₀ ω τ) v) +
            cauchyValue L u₀ (path x₀ t₀ ω (t₀ - h)) (t₀ - h) := by
        rw [hdpp]
        exact csInf_le hbdd_rhs ⟨ω, hω_adm, rfl⟩
      have hpath_end : path x₀ t₀ ω (t₀ - h) = x₀ - h • v := by
        rw [hpath_eq]; simp [sub_eq_add_neg, neg_smul]
      rw [hpath_end] at hdpp_le
      have hdiff : φ (t₀, x₀) - φ (t₀ - h, x₀ - h • v) ≤
          ∫ τ in (t₀ - h)..t₀, L (path x₀ t₀ ω τ) v := by linarith
      exact div_le_div_of_nonneg_right hdiff hh_pos.le
    have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs hev_ineq
    linarith
  obtain ⟨v₀, hv₀⟩ := exists_velocity_maximizer (hH_conv x₀) (superlinear_of_uniform hH_sup x₀) p
  have hpt := hpoint v₀
  dsimp only [L] at hpt
  linarith

/-! ### Supersolution half of Theorem 2.25 -/

/-- **Supersolution half of Theorem 2.25** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 816–820; proof `appendix-HJ-problems.tex`, lines 552–603):
Under the same hypotheses on `H` and `u₀`, `(t, x) ↦ cauchyValue (lagrangianOfHamiltonian H) u₀ x t`
is a viscosity supersolution of `∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem cauchyValue_isViscositySupersolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ z, |u₀ z| ≤ M₀) :
    IsViscositySupersolution (Set.Ioi (0 : ℝ))
      (fun _ x D => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      (fun p => PDEBase.Control.cauchyValue (lagrangianOfHamiltonian H) u₀ p.2 p.1) := by
  let L := lagrangianOfHamiltonian H
  obtain ⟨cL, hL_lb⟩ := lagrangianOfHamiltonian_lower_bound hH_bdd hH_conv hH_sup
  obtain ⟨M_L, hML⟩ := lagrangianOfHamiltonian_bounded_on_ball hH_bdd hH_conv hH_sup zero_lt_one
  have hL0_ub : ∀ z, L z 0 ≤ M_L := fun z => (abs_le.mp (hML z 0 (by simp))).2
  obtain ⟨M₀, hM₀⟩ := hu₀_bdd
  have hu₀_lb : ∀ z, -M₀ ≤ u₀ z := fun z => (abs_le.mp (hM₀ z)).1
  have hH_cont : Continuous (Function.uncurry H) :=
    continuous_of_uniformContinuousOn_balls hH_uc
  intro φ hφ t₀ ht₀ x₀ hmin
  replace hmin := (isLocalMinOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmin
  have ht₀_pos : 0 < t₀ := ht₀
  -- Define G(r, y) = ∂_t φ(r, y) + H(y, D_x φ(r, y))
  let gradVec : ℝ × E n → E n := fun q =>
    (InnerProductSpace.toDual ℝ (E n)).symm
      ((fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ (E n)))
  let G : ℝ × E n → ℝ := fun q => fderiv ℝ φ q (1, 0) + H q.2 (gradVec q)
  have hgrad_cont : Continuous gradVec := by
    have h1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    have h2 : Continuous (fun q => (fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ (E n))) :=
      ((ContinuousLinearMap.compL ℝ (E n) (ℝ × E n) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (E n))).continuous.comp h1
    exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp h2
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun q => fderiv ℝ φ q (1, 0)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (fun q => H q.2 (gradVec q)) :=
      hH_cont.comp (continuous_snd.prodMk hgrad_cont)
    exact h1.add h2
  -- Local minimum ball around (t₀, x₀)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hmin
  -- Uniform bound on u on ℝⁿ × [0, t₀]
  let Cu : ℝ := max |cL| (max M_L 0) * t₀ + max M₀ 0
  have hu_bdd : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) t₀, |cauchyValue L u₀ x t| ≤ Cu :=
    cauchyValue_abs_le hL_lb hL0_ub hM₀ ht₀_pos.le
  -- Action upper bound B for almost optimal paths with action < u(x₀, t₀) + 1
  let B : ℝ := max (Cu + max M₀ 0 + 1 + |cL| * t₀) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Show 0 ≤ G(t₀, x₀) + η for every η > 0
  suffices hη_all : ∀ η > 0, 0 ≤ G (t₀, x₀) + η by
    by_contra hlt
    push Not at hlt
    linarith [hη_all (-G (t₀, x₀) / 2) (by linarith)]
  intro η hη
  -- Choose δ ∈ (0, min δ₀ t₀) so G(r, y) < G(t₀, x₀) + η on B((t₀, x₀), δ)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt η hη
  let δ : ℝ := min δ₀ (min δ₁ t₀)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min hδ₁_pos ht₀_pos)
  -- Choose M > 0 from uniform superlinearity of L so L(x, v) ≥ (2B/δ + 1) * ‖v‖ for ‖v‖ ≥ M
  let K : ℝ := 2 * B / δ + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  obtain ⟨M₁, hM₁⟩ := lagrangianOfHamiltonian_uniform_superlinear hH_bdd hH_conv hH_sup K
  let M : ℝ := max M₁ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_super : ∀ x v, M ≤ ‖v‖ → K * ‖v‖ ≤ L x v := fun x v hv =>
    hM₁ x v ((le_max_left M₁ 1).trans hv)
  -- Choose s ∈ (0, t₀) close to t₀ so t₀ - s < δ and M * (t₀ - s) < δ / 2
  let hstep : ℝ := min (δ / 2) (δ / (4 * M))
  have hhstep_pos : 0 < hstep := lt_min (by positivity) (by positivity)
  have hhstep_lt_δ : hstep < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hhstep_lt_t₀ : hstep < t₀ :=
    lt_of_lt_of_le hhstep_lt_δ ((min_le_right _ _).trans (min_le_right _ _))
  let s : ℝ := t₀ - hstep
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hst : s ≤ t₀ := by dsimp [s]; linarith
  have hMs : M * (t₀ - s) < δ / 2 := by
    have h1 : t₀ - s ≤ δ / (4 * M) := by
      dsimp [s]; linarith [min_le_right (δ / 2) (δ / (4 * M))]
    have h2 : M * (t₀ - s) ≤ M * (δ / (4 * M)) := mul_le_mul_of_nonneg_left h1 hM_pos.le
    have h3 : M * (δ / (4 * M)) = δ / 4 := by field_simp [hM_pos.ne']
    linarith
  -- Show -ε ≤ (t₀ - s) * (G(t₀, x₀) + η) for every ε ∈ (0, 1)
  suffices hε_all : ∀ ε, 0 < ε → ε < 1 → -ε ≤ (t₀ - s) * (G (t₀, x₀) + η) by
    have h0 : 0 ≤ (t₀ - s) * (G (t₀, x₀) + η) := by
      by_contra hneg
      push Not at hneg
      let ε : ℝ := min (1 / 2) (-(t₀ - s) * (G (t₀, x₀) + η) / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε_le : ε ≤ -(t₀ - s) * (G (t₀, x₀) + η) / 2 := min_le_right _ _
      linarith [hε_all ε hε_pos hε_lt1]
    exact nonneg_of_mul_nonneg_right h0 (by dsimp [s]; linarith)
  intro ε hε_pos hε_lt1
  -- Pick an admissible velocity ω with action < u(x₀, t₀) + ε (hence < u(x₀, t₀) + 1)
  have hne_act : {r : ℝ | ∃ ω : ℝ → E n,
      CauchyAdmissible L x₀ t₀ ω ∧ r = cauchyAction L u₀ x₀ t₀ ω}.Nonempty :=
    ⟨cauchyAction L u₀ x₀ t₀ 0, 0, cauchyAdmissible_zero L x₀ t₀, rfl⟩
  obtain ⟨_, ⟨ω, hω, rfl⟩, hω_near⟩ :=
    exists_lt_of_csInf_lt hne_act (lt_add_of_pos_right (cauchyValue L u₀ x₀ t₀) hε_pos)
  -- Split the action at s
  obtain ⟨hω_sub, hsplit_eq⟩ := cauchyAction_split (u₀ := u₀) hs_pos.le hst hω
  have hval_s_le : cauchyValue L u₀ (path x₀ t₀ ω s) s ≤
      cauchyAction L u₀ (path x₀ t₀ ω s) s ω :=
    cauchyValue_le_action hL_lb hu₀_lb hs_pos.le hω_sub
  have hdpp_near : (∫ r in s..t₀, L (path x₀ t₀ ω r) (ω r)) +
      cauchyValue L u₀ (path x₀ t₀ ω s) s < cauchyValue L u₀ x₀ t₀ + ε := by
    linarith
  -- Key speed/displacement estimate: ‖path x₀ t₀ ω r - x₀‖ < δ for all r ∈ [s, t₀]
  have hω_st : IntervalIntegrable ω volume s t₀ :=
    hω.1.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le ht₀_pos.le]; exact Icc_subset_Icc hs_pos.le le_rfl)
  have hL_st : IntervalIntegrable (fun r => L (path x₀ t₀ ω r) (ω r)) volume s t₀ :=
    hω.2.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le ht₀_pos.le]; exact Icc_subset_Icc hs_pos.le le_rfl)
  have hdisp : ∀ r ∈ Set.Icc s t₀, ‖path x₀ t₀ ω r - x₀‖ < δ := by
    -- Split by ‖ω τ‖ ≥ M vs ‖ω τ‖ < M to bound ‖ω τ‖ pointwise by (δ/(2B))*(L + |cL|) + M
    have hpt_vel : ∀ τ, ‖ω τ‖ ≤ (δ / (2 * B)) * (L (path x₀ t₀ ω τ) (ω τ) + |cL|) + M := by
      intro τ
      have hL_nn : 0 ≤ L (path x₀ t₀ ω τ) (ω τ) + |cL| := by
        linarith [hL_lb (path x₀ t₀ ω τ) (ω τ), neg_abs_le cL]
      by_cases hM_case : M ≤ ‖ω τ‖
      · have hsup_v := hL_super (path x₀ t₀ ω τ) (ω τ) hM_case
        have h1 : (2 * B / δ) * ‖ω τ‖ ≤ L (path x₀ t₀ ω τ) (ω τ) + |cL| := by
          dsimp [K] at hsup_v
          linarith [norm_nonneg (ω τ), abs_nonneg cL]
        have h2 : ‖ω τ‖ ≤ (δ / (2 * B)) * (L (path x₀ t₀ ω τ) (ω τ) + |cL|) := by
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ / (2 * B))
          have hcancel : (δ / (2 * B)) * ((2 * B / δ) * ‖ω τ‖) = ‖ω τ‖ := by
            field_simp [hδ_pos.ne', hB_pos.ne']
          linarith
        linarith
      · push Not at hM_case
        have hterm_nn : 0 ≤ (δ / (2 * B)) * (L (path x₀ t₀ ω τ) (ω τ) + |cL|) := by positivity
        linarith
    have hL_st_bound : (∫ τ in s..t₀, (L (path x₀ t₀ ω τ) (ω τ) + |cL|)) ≤ B := by
      have hnonneg : ∀ τ, 0 ≤ L (path x₀ t₀ ω τ) (ω τ) + |cL| := fun τ => by
        linarith [hL_lb (path x₀ t₀ ω τ) (ω τ), neg_abs_le cL]
      have hle0t : (∫ τ in s..t₀, (L (path x₀ t₀ ω τ) (ω τ) + |cL|)) ≤
          ∫ τ in (0 : ℝ)..t₀, (L (path x₀ t₀ ω τ) (ω τ) + |cL|) := by
        have hsum_int : IntervalIntegrable (fun τ => L (path x₀ t₀ ω τ) (ω τ) + |cL|) volume 0 t₀ :=
          hω.2.add intervalIntegrable_const
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hsum_int.mono_set (by
            rw [uIcc_of_le hs_pos.le, uIcc_of_le ht₀_pos.le]; exact Icc_subset_Icc le_rfl hst))
          (hsum_int.mono_set (by
            rw [uIcc_of_le hst, uIcc_of_le ht₀_pos.le]; exact Icc_subset_Icc hs_pos.le le_rfl))
        have h0s_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, (L (path x₀ t₀ ω τ) (ω τ) + |cL|) :=
          intervalIntegral.integral_nonneg hs_pos.le fun τ _ => hnonneg τ
        linarith
      rw [intervalIntegral.integral_add hω.2 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle0t
      have hu_t₀ : cauchyValue L u₀ x₀ t₀ ≤ Cu :=
        (abs_le.mp (hu_bdd x₀ t₀ ⟨ht₀_pos.le, le_rfl⟩)).2
      have hu₀_low : -max M₀ 0 ≤ u₀ (path x₀ t₀ ω 0) :=
        (neg_le_neg (le_max_left M₀ 0)).trans (hu₀_lb _)
      unfold cauchyAction at hω_near
      have hB_ge : Cu + max M₀ 0 + 1 + |cL| * t₀ ≤ B := le_max_left _ _
      linarith
    have hint_vel : (∫ τ in s..t₀, ‖ω τ‖) < δ := by
      have hmono := intervalIntegral.integral_mono_on hst hω_st.norm
        (((hL_st.add intervalIntegrable_const).const_mul _).add intervalIntegrable_const)
        fun τ _ => hpt_vel τ
      rw [intervalIntegral.integral_add ((hL_st.add intervalIntegrable_const).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hterm1 : (δ / (2 * B)) * (∫ τ in s..t₀, (L (path x₀ t₀ ω τ) (ω τ) + |cL|)) ≤ δ / 2 := by
        calc (δ / (2 * B)) * (∫ τ in s..t₀, (L (path x₀ t₀ ω τ) (ω τ) + |cL|))
            ≤ (δ / (2 * B)) * B := mul_le_mul_of_nonneg_left hL_st_bound (by positivity)
          _ = δ / 2 := by field_simp [hB_pos.ne']
      linarith
    intro r hr
    have h0 : path x₀ t₀ (fun _ => (0 : E n)) r = x₀ := by simp [path]
    have hle := norm_path_sub_le_integral (x := x₀) hr.1 hr.2 hω_st
      (intervalIntegrable_const (c := (0 : E n)))
    rw [h0] at hle
    simp only [sub_zero] at hle
    exact lt_of_le_of_lt hle hint_vel
  -- Apply local min at (s, path x₀ t₀ ω s)
  have hloc_s : cauchyValue L u₀ x₀ t₀ - φ (t₀, x₀) ≤
      cauchyValue L u₀ (path x₀ t₀ ω s) s - φ (s, path x₀ t₀ ω s) := by
    have hd : dist (s, path x₀ t₀ ω s) (t₀, x₀) < δ₀ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · dsimp only
        rw [Real.dist_eq, abs_of_neg (by dsimp [s]; linarith), neg_sub]
        have : t₀ - s < δ := by dsimp [s]; linarith
        exact lt_of_lt_of_le this (min_le_left _ _)
      · dsimp only
        rw [dist_eq_norm]
        exact lt_of_lt_of_le (hdisp s ⟨le_rfl, hst⟩) (min_le_left _ _)
    simpa only [L] using hδ₀ hd
  -- Apply chain-rule FTC on φ along path x₀ t₀ ω
  have hftc := integral_fderiv_comp_path (x := x₀) hφ hst hω_st
  have hint_fd := intervalIntegrable_fderiv_comp_path (x := x₀) hφ hst hω_st
  -- Pointwise bound: fderiv φ (r, γ r) (1, ω r) - L(γ r, ω r) ≤ G(r, γ r) ≤ G(t₀, x₀) + η
  have hpt_G : ∀ r ∈ Set.Icc s t₀,
      fderiv ℝ φ (r, path x₀ t₀ ω r) (1, ω r) - L (path x₀ t₀ ω r) (ω r) ≤ G (t₀, x₀) + η := by
    intro r hr
    have hdecomp : ((1 : ℝ), ω r) = ((1 : ℝ), (0 : E n)) + ((0 : ℝ), ω r) := by ext <;> simp
    have hfd_split : fderiv ℝ φ (r, path x₀ t₀ ω r) (1, ω r) =
        fderiv ℝ φ (r, path x₀ t₀ ω r) (1, 0) +
          inner ℝ (gradVec (r, path x₀ t₀ ω r)) (ω r) := by
      rw [hdecomp, map_add]
      congr 1
      have h : inner ℝ (gradVec (r, path x₀ t₀ ω r)) (ω r) =
          ((fderiv ℝ φ (r, path x₀ t₀ ω r)).comp (ContinuousLinearMap.inr ℝ ℝ (E n))) (ω r) :=
        InnerProductSpace.toDual_symm_apply
      simpa using h.symm
    have hfenchel := fenchel_ineq_hamiltonian (hH_conv (path x₀ t₀ ω r))
      (superlinear_of_uniform hH_sup (path x₀ t₀ ω r)) (gradVec (r, path x₀ t₀ ω r)) (ω r)
    have hG_close : G (r, path x₀ t₀ ω r) ≤ G (t₀, x₀) + η := by
      have hd : dist (r, path x₀ t₀ ω r) (t₀, x₀) < δ₁ := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · dsimp only
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.2]), neg_sub]
          have : t₀ - r < δ := by dsimp [s] at hr; linarith [hr.1]
          exact lt_of_lt_of_le this ((min_le_right _ _).trans (min_le_left _ _))
        · dsimp only
          rw [dist_eq_norm]
          exact lt_of_lt_of_le (hdisp r hr) ((min_le_right _ _).trans (min_le_left _ _))
      have h := hδ₁ hd
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    dsimp only [G, L] at hG_close ⊢
    linarith
  have hint_bound :
      (∫ r in s..t₀, (fderiv ℝ φ (r, path x₀ t₀ ω r) (1, ω r) - L (path x₀ t₀ ω r) (ω r))) ≤
        (t₀ - s) * (G (t₀, x₀) + η) := by
    have hmono := intervalIntegral.integral_mono_on hst (hint_fd.sub hL_st)
      intervalIntegrable_const hpt_G
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  rw [intervalIntegral.integral_sub hint_fd hL_st, hftc] at hint_bound
  linarith

/-! ### Theorem 2.25: full viscosity solution statement -/

/-- **Theorem 2.25** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 816–820; proof `appendix-HJ-problems.tex`, lines 522–603):
For a Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` that is bounded and uniformly continuous on `ℝⁿ × B(0, R)`
for every `R > 0`, convex in `p`, and uniformly superlinear in `p`, and a bounded initial datum
`u₀ : ℝⁿ → ℝ`, the Cauchy value function `(t, x) ↦ cauchyValue (lagrangianOfHamiltonian H) u₀ x t`
is a viscosity solution of `∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝⁿ` satisfying
`cauchyValue (lagrangianOfHamiltonian H) u₀ x 0 = u₀ x`. -/
theorem cauchyValue_isViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ z, |u₀ z| ≤ M₀) :
    IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ x D => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      (fun p => PDEBase.Control.cauchyValue (lagrangianOfHamiltonian H) u₀ p.2 p.1) ∧
    ∀ x, PDEBase.Control.cauchyValue (lagrangianOfHamiltonian H) u₀ x 0 = u₀ x :=
  ⟨⟨cauchyValue_isViscositySubsolution hH_bdd hH_uc hH_conv hH_sup hu₀_bdd,
    cauchyValue_isViscositySupersolution hH_bdd hH_uc hH_conv hH_sup hu₀_bdd⟩,
   cauchyValue_zero (lagrangianOfHamiltonian H) u₀⟩

end PDEBase.HamiltonJacobi
