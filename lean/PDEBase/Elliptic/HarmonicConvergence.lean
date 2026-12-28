/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Interface.Harmonic

/-!
# Harnack's Inequality, Mean-Value Characterization, and Convergence of Harmonic Functions

This module formalizes four results from Chapter 2 of D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Classics in Mathematics, Springer,
2001):

1. **Theorem 2.5 (Harnack's inequality, p. 16):** for a nonnegative harmonic function `u` in a
   domain `Ω` and any bounded subset `Ω' ⊂⊂ Ω` (with `closure Ω' ⊆ Ω`), there exists `C ≥ 0`
   depending only on `E`, `Ω'`, and `Ω` such that `sSup (u '' Ω') ≤ C * sInf (u '' Ω')`.
2. **Theorem 2.7 (Mean-value characterization, p. 21):** a continuous function `u` on an open
   set `Ω` is harmonic if and only if for every ball `B_R(y)` with `closedBall y R ⊆ Ω`, `u y`
   equals its spherical average `⨍ θ : sphere (0 : E) 1, u (y + R • (θ : E)) ∂μ.toSphere`.
3. **Theorem 2.8 (Uniform limit of harmonic functions, p. 21):** the uniform limit on an open
   set `Ω` of a sequence of harmonic functions on `Ω` is harmonic on `Ω`.
4. **Theorem 2.9 (Harnack's convergence theorem, p. 22):** a monotone increasing sequence of
   harmonic functions in a domain `Ω` that is bounded above at one point `y ∈ Ω` converges
   uniformly on every bounded subset `Ω'` with `closure Ω' ⊆ Ω` to a harmonic function on `Ω`.

## Main results

* `PDEBase.Elliptic.gt_harnack_inequality`: Theorem 2.5 (p. 16).
* `PDEBase.Elliptic.gt_harmonicOnNhd_iff_spherical_mean_value`: Theorem 2.7 (p. 21).
* `PDEBase.Elliptic.gt_harmonicOnNhd_of_tendstoUniformlyOn`: Theorem 2.8 (p. 21).
* `PDEBase.Elliptic.gt_harnack_convergence`: Theorem 2.9 (p. 22).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter InnerProductSpace MeasureTheory Metric Set Topology

namespace PDEBase.Elliptic

/-! ### Private helper lemmas -/

/-- Polar-coordinate decomposition of the integral of a continuous function over `ball 0 R` in a
nontrivial finite-dimensional real normed space equipped with an additive Haar measure. -/
private theorem integral_ball_eq_polar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {R : ℝ} {f : E → ℝ} (hf : ContinuousOn f (closedBall (0 : E) R)) :
    ∫ z in ball (0 : E) R, f z ∂μ =
      ∫ r : Ioi (0 : ℝ),
        (∫ θ : sphere (0 : E) 1,
          (ball (0 : E) R).indicator f ((r : ℝ) • (θ : E)) ∂μ.toSphere)
        ∂(.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  let g : E → ℝ := (ball (0 : E) R).indicator f
  let G : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p => g ((p.2 : ℝ) • (p.1 : E))
  have hf_int : IntegrableOn f (ball (0 : E) R) μ :=
    (hf.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set ball_subset_closedBall
  have hg_int : Integrable g μ := (integrable_indicator_iff measurableSet_ball).mpr hf_int
  have hcomp_eq : G ∘ homeomorphUnitSphereProd E = fun z : ({(0 : E)}ᶜ : Set E) => g z.1 := by
    funext z
    have hnz : (z : E) ≠ 0 := z.2
    simp only [Function.comp_apply, G, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hnz)]
  have hg_compl_int :
      Integrable (fun z : ({(0 : E)}ᶜ : Set E) => g z.1) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp
      hg_int.integrableOn
  have hG_int : Integrable G (μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    have hmp := μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb (g := G)
      (Homeomorph.measurableEmbedding _)
    rw [← hmp, hcomp_eq]
    exact hg_compl_int
  calc
    ∫ z in ball (0 : E) R, f z ∂μ = ∫ z, g z ∂μ := (integral_indicator measurableSet_ball).symm
    _ = ∫ z : ({(0 : E)}ᶜ : Set E), g z.1 ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl g,
        restrict_compl_singleton]
    _ = ∫ p, G p ∂(μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      have h := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) G
      have h1 : (fun z : ({(0 : E)}ᶜ : Set E) => g z.1) =
          fun z => G (homeomorphUnitSphereProd E z) := hcomp_eq.symm
      rw [h1]
      exact h
    _ = ∫ r : Ioi (0 : ℝ), (∫ θ : sphere (0 : E) 1, G (θ, r) ∂μ.toSphere)
        ∂(.volumeIoiPow (Module.finrank ℝ E - 1)) :=
      integral_prod_symm G hG_int

/-- Passing from the spherical mean-value property on all radii `r ∈ (0, R)` to the solid-ball
mean-value property on `ball y R`. -/
private theorem setAverage_ball_eq_of_spherical_mean_value
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} {y : E} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall y R))
    (hsphere : ∀ r ∈ Ioo (0 : ℝ) R,
      ⨍ θ : sphere (0 : E) 1, u (y + r • (θ : E)) ∂μ.toSphere = u y) :
    ⨍ x in ball y R, u x ∂μ = u y := by
  let f : E → ℝ := fun z => u (y + z)
  have hf_cont : ContinuousOn f (closedBall (0 : E) R) := by
    refine hu.comp (continuous_const.add continuous_id).continuousOn ?_
    intro z hz
    simpa [mem_closedBall, dist_eq_norm] using hz
  have hconst_cont : ContinuousOn (fun _ : E => u y) (closedBall (0 : E) R) :=
    continuousOn_const
  have hpolar_f := integral_ball_eq_polar (μ := μ) hf_cont
  have hpolar_c := integral_ball_eq_polar (μ := μ) hconst_cont
  have hinner_eq : ∀ r : Ioi (0 : ℝ),
      ∫ θ : sphere (0 : E) 1, (ball (0 : E) R).indicator f ((r : ℝ) • (θ : E)) ∂μ.toSphere =
      ∫ θ : sphere (0 : E) 1,
        (ball (0 : E) R).indicator (fun _ => u y) ((r : ℝ) • (θ : E)) ∂μ.toSphere := by
    intro r
    by_cases hr : (r : ℝ) < R
    · have hmem : ∀ θ : sphere (0 : E) 1, (r : ℝ) • (θ : E) ∈ ball (0 : E) R := by
        intro θ
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos r.2,
          mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        exact hr
      have h1 : ∀ θ : sphere (0 : E) 1,
          (ball (0 : E) R).indicator f ((r : ℝ) • (θ : E)) = u (y + (r : ℝ) • (θ : E)) :=
        fun θ => indicator_of_mem (hmem θ) f
      have h2 : ∀ θ : sphere (0 : E) 1,
          (ball (0 : E) R).indicator (fun _ => u y) ((r : ℝ) • (θ : E)) = u y :=
        fun θ => indicator_of_mem (hmem θ) (fun _ => u y)
      simp_rw [h1, h2]
      have havg := hsphere r.1 ⟨r.2, hr⟩
      have hmeas_pos : 0 < μ.toSphere.real univ := by
        rw [μ.toSphere_real_apply_univ]
        have hdim : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
        have hball : 0 < μ.real (ball (0 : E) 1) :=
          ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
        positivity
      rw [average_eq, smul_eq_mul] at havg
      rw [integral_const, smul_eq_mul]
      have hmul := congrArg (fun t => μ.toSphere.real univ * t) havg
      rw [← mul_assoc, mul_inv_cancel₀ hmeas_pos.ne', one_mul] at hmul
      exact hmul
    · have hnot : ∀ θ : sphere (0 : E) 1, (r : ℝ) • (θ : E) ∉ ball (0 : E) R := by
        intro θ
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos r.2,
          mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        exact hr
      have h1 : ∀ θ : sphere (0 : E) 1,
          (ball (0 : E) R).indicator f ((r : ℝ) • (θ : E)) = 0 :=
        fun θ => indicator_of_notMem (hnot θ) f
      have h2 : ∀ θ : sphere (0 : E) 1,
          (ball (0 : E) R).indicator (fun _ => u y) ((r : ℝ) • (θ : E)) = 0 :=
        fun θ => indicator_of_notMem (hnot θ) (fun _ => u y)
      simp_rw [h1, h2]
  have hint_eq : ∫ z in ball (0 : E) R, f z ∂μ = ∫ _ in ball (0 : E) R, u y ∂μ := by
    rw [hpolar_f, hpolar_c]
    exact integral_congr_ae (Eventually.of_forall hinner_eq)
  have hshift_eq : ∀ v : E → ℝ,
      ∫ x in ball y R, v x ∂μ = ∫ z in ball (0 : E) R, v (y + z) ∂μ := by
    intro v
    have hpre : (fun z : E => y + z) ⁻¹' ball y R = ball (0 : E) R := by
      ext z
      simp [mem_ball, dist_eq_norm]
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun z => (ball y R).indicator v z) (μ := μ) y]
    congr 1
    funext z
    rw [← hpre]
    rfl
  have hball_pos : 0 < μ.real (ball y R) :=
    ENNReal.toReal_pos (measure_ball_pos μ y hR).ne' measure_ball_lt_top.ne
  have hint_u : ∫ x in ball y R, u x ∂μ = ∫ _ in ball y R, u y ∂μ := by
    rw [hshift_eq u, hshift_eq (fun _ => u y)]
    exact hint_eq
  rw [setAverage_eq, smul_eq_mul, hint_u, setIntegral_const, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hball_pos.ne', one_mul]

/-- Uniform convergence on `ball x r` passes to convergence of solid-ball averages. -/
private theorem tendsto_setAverage_ball_of_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu_cont : ∀ n, ContinuousOn (u n) Ω) (hv_cont : ContinuousOn v Ω)
    (hlim : TendstoUniformlyOn u v atTop Ω)
    {x : E} {r : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ Ω) :
    Tendsto (fun n => ⨍ y in ball x r, u n y ∂μ) atTop (𝓝 (⨍ y in ball x r, v y ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hball_pos : 0 < μ.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne
  have hv_int : IntegrableOn v (ball x r) μ :=
    ((hv_cont.mono hball).integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hu_int : ∀ n, IntegrableOn (u n) (ball x r) μ := fun n =>
    (((hu_cont n).mono hball).integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hsub : ball x r ⊆ Ω := ball_subset_closedBall.trans hball
  rw [Metric.tendstoUniformlyOn_iff] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  have hdiff_bound : ∀ y ∈ ball x r, ‖u n y - v y‖ ≤ ε / 2 := by
    intro y hy
    have hlt := hN n hn y (hsub hy)
    rw [Real.dist_eq, abs_sub_comm] at hlt
    exact hlt.le
  have hint_bound : ‖∫ y in ball x r, (u n y - v y) ∂μ‖ ≤ (ε / 2) * μ.real (ball x r) := by
    calc ‖∫ y in ball x r, (u n y - v y) ∂μ‖
        ≤ ∫ y in ball x r, ‖u n y - v y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in ball x r, (ε / 2) ∂μ := by
        refine setIntegral_mono_on ((hu_int n).sub hv_int).norm
          (integrableOn_const (by simp [measure_ball_lt_top.ne])) measurableSet_ball hdiff_bound
      _ = (ε / 2) * μ.real (ball x r) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [Real.dist_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_sub,
    ← integral_sub (hu_int n) hv_int, abs_mul, abs_of_pos (inv_pos.mpr hball_pos)]
  have hle : (μ.real (ball x r))⁻¹ * |∫ y in ball x r, (u n y - v y) ∂μ| ≤ ε / 2 := by
    calc (μ.real (ball x r))⁻¹ * |∫ y in ball x r, (u n y - v y) ∂μ|
        ≤ (μ.real (ball x r))⁻¹ * ((ε / 2) * μ.real (ball x r)) :=
          mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr hball_pos.le)
      _ = ε / 2 := by field_simp [hball_pos.ne']
  linarith

/-! ### Main results -/

/-- **Theorem 2.5: Harnack's inequality** (`GT-Harnack-Inequality-Sup-Inf`, Gilbarg and Trudinger
2001, Chapter 2, Section 2.3, p. 16): let `Ω` be an open connected (preconnected) set in a
finite-dimensional real inner product space `E`, and let `Ω' ⊂⊂ Ω` be bounded with
`closure Ω' ⊆ Ω`. Then there exists a constant `C ≥ 0`, depending only on `E`, `Ω'`, and `Ω`, such
that every nonnegative harmonic function `u` on `Ω` satisfies `sSup (u '' Ω') ≤ C * sInf (u '' Ω')`.
When `Ω' = ∅`, both `sSup` and `sInf` evaluate to `0` so the inequality holds trivially; when
`sInf (u '' Ω') = 0`, the pointwise bound forces `u = 0` on `Ω'` so the inequality holds without
requiring `sInf (u '' Ω') > 0`. -/
theorem gt_harnack_inequality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Ω' : Set E} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩ'_bdd : Bornology.IsBounded Ω') (hΩ'_cl : closure Ω' ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : E → ℝ, HarmonicOnNhd u Ω → (∀ z ∈ Ω, 0 ≤ u z) →
        sSup (u '' Ω') ≤ C * sInf (u '' Ω') := by
  have hK : IsCompact (closure Ω') := hΩ'_bdd.isCompact_closure
  obtain ⟨C, hC_nn, hC⟩ := harnack_inequality hK hΩ hΩc hΩ'_cl
  refine ⟨C, hC_nn, fun u hu hu_nn => ?_⟩
  rcases Ω'.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hbdd_below : BddBelow (u '' Ω') :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hu_nn x (hΩ'_cl (subset_closure hx))⟩
    have hsup_le_pt : ∀ y ∈ Ω', sSup (u '' Ω') ≤ C * u y := fun y hy =>
      csSup_le (hne.image u) <| by
        rintro _ ⟨x, hx, rfl⟩
        exact hC u hu hu_nn x (subset_closure hx) y (subset_closure hy)
    rcases eq_or_lt_of_le hC_nn with rfl | hC_pos
    · obtain ⟨y₀, hy₀⟩ := hne
      have hle0 : sSup (u '' Ω') ≤ 0 := by simpa using hsup_le_pt y₀ hy₀
      simpa using hle0
    · have hdiv : sSup (u '' Ω') / C ≤ sInf (u '' Ω') :=
        le_csInf (hne.image u) <| by
          rintro _ ⟨y, hy, rfl⟩
          exact (div_le_iff₀' hC_pos).mpr (hsup_le_pt y hy)
      exact (div_le_iff₀' hC_pos).mp hdiv

/-- **Theorem 2.7: Mean-value characterization of harmonic functions**
(`GT-Harmonic-Iff-Spherical-Mean-Value`, Gilbarg and Trudinger 2001, Chapter 2, Section 2.6,
p. 21): a continuous function `u` on an open subset `Ω` of a nontrivial finite-dimensional real
inner product space `E` (equipped with an additive Haar measure `μ`) is harmonic on `Ω` if and
only if for every ball `B_R(y)` with `R > 0` and `closedBall y R ⊆ Ω`, `u y` equals its spherical
average `⨍ θ : sphere (0 : E) 1, u (y + R • (θ : E)) ∂μ.toSphere`. (Here `μ.toSphere` carries the
normalized surface measure on the unit sphere, so the `R^{n-1}` scaling cancels in the average.) -/
theorem gt_harmonicOnNhd_iff_spherical_mean_value
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContinuousOn u Ω) :
    HarmonicOnNhd u Ω ↔
      ∀ y ∈ Ω, ∀ R : ℝ, 0 < R → closedBall y R ⊆ Ω →
        ⨍ θ : sphere (0 : E) 1, u (y + R • (θ : E)) ∂μ.toSphere = u y := by
  constructor
  · intro hharm y _ R hR hball
    exact harmonic_average_toSphere_eq (hharm.mono hball) hR.le
  · intro hmean
    refine harmonicOnNhd_of_setAverage_ball_eq (μ := μ) hΩ hu fun y hy => ?_
    obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ y hy
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ x in ball y r, u x ∂μ = u y := by
      filter_upwards [Ioo_mem_nhdsGT hR₀_pos] with r hr
      have hcl_sub : closedBall y r ⊆ Ω :=
        (closedBall_subset_ball hr.2).trans hR₀_sub
      refine setAverage_ball_eq_of_spherical_mean_value hr.1 (hu.mono hcl_sub) fun s hs => ?_
      exact hmean y hy s hs.1 ((closedBall_subset_closedBall hs.2.le).trans hcl_sub)
    exact hev.frequently

/-- **Theorem 2.8: Uniform limit of harmonic functions** (`GT-Uniform-Limit-Harmonic`, Gilbarg and
Trudinger 2001, Chapter 2, Section 2.6, p. 21): the limit `v` of a sequence `(u n)` of harmonic
functions converging uniformly on an open subset `Ω` of a finite-dimensional real inner product
space `E` is harmonic on `Ω`. -/
theorem gt_harmonicOnNhd_of_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ n, HarmonicOnNhd (u n) Ω) (hlim : TendstoUniformlyOn u v atTop Ω) :
    HarmonicOnNhd v Ω := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hu_cont : ∀ n, ContinuousOn (u n) Ω := fun n => (hu n).continuousOn
  have hv_cont : ContinuousOn v Ω := hlim.continuousOn (Frequently.of_forall hu_cont)
  refine harmonicOnNhd_of_setAverage_ball_eq (μ := μ) hΩ hv_cont fun x hx => ?_
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ y in ball x r, v y ∂μ = v x := by
    filter_upwards [Ioo_mem_nhdsGT hR₀_pos] with r hr
    have hcl_sub : closedBall x r ⊆ Ω := (closedBall_subset_ball hr.2).trans hR₀_sub
    have havg_lim :=
      tendsto_setAverage_ball_of_tendstoUniformlyOn (μ := μ) hu_cont hv_cont hlim hr.1 hcl_sub
    have havg_eq : ∀ n, ⨍ y in ball x r, u n y ∂μ = u n x :=
      fun n => harmonic_setAverage_ball_eq ((hu n).mono hcl_sub) hr.1
    simp_rw [havg_eq] at havg_lim
    exact tendsto_nhds_unique havg_lim (hlim.tendsto_at hx)
  exact hev.frequently

/-- **Theorem 2.9: Harnack's convergence theorem** (`GT-Harnack-Convergence-Theorem`, Gilbarg and
Trudinger 2001, Chapter 2, Section 2.6, p. 22): let `(u n)` be a pointwise monotone increasing
sequence of harmonic functions in a domain `Ω` (open and preconnected; nonempty since `y ∈ Ω`),
and suppose `{u n y}` is bounded above at some point `y ∈ Ω`. Then `(u n)` converges uniformly on
every bounded subset `Ω'` with `closure Ω' ⊆ Ω` to a harmonic function `v` on `Ω`. -/
theorem gt_harnack_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {u : ℕ → E → ℝ} (hu : ∀ n, HarmonicOnNhd (u n) Ω)
    (hmono : ∀ ⦃m n⦄, m ≤ n → ∀ x ∈ Ω, u m x ≤ u n x)
    {y : E} (hy : y ∈ Ω) (hbdd : BddAbove (range fun n => u n y)) :
    ∃ v : E → ℝ, HarmonicOnNhd v Ω ∧
      ∀ Ω' : Set E, Bornology.IsBounded Ω' → closure Ω' ⊆ Ω →
        TendstoUniformlyOn u v atTop Ω' := by
  let v : E → ℝ := fun x => ⨆ n, u n x
  have hmono_y : Monotone (fun n => u n y) := fun _ _ hmn => hmono hmn y hy
  have hy_lim : Tendsto (fun n => u n y) atTop (𝓝 (v y)) :=
    tendsto_atTop_ciSup hmono_y hbdd
  have hdiff_harm : ∀ m n, HarmonicOnNhd (u n - u m) Ω :=
    fun m n => (hu n).sub (hu m)
  have hpt_lim : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
    intro x hx
    have hK_comp : IsCompact ({x, y} : Set E) := isCompact_singleton.insert x
    have hK_sub : ({x, y} : Set E) ⊆ Ω := pair_subset hx hy
    obtain ⟨C, hC_nn, hC⟩ := harnack_inequality hK_comp hΩ hΩc hK_sub
    obtain ⟨M, hM⟩ := hbdd
    have hbdd_x : BddAbove (range fun n => u n x) := by
      refine ⟨u 0 x + C * (M - u 0 y), ?_⟩
      rintro _ ⟨n, rfl⟩
      have hnn : ∀ z ∈ Ω, 0 ≤ (u n - u 0) z := fun z hz =>
        sub_nonneg.mpr (hmono (Nat.zero_le n) z hz)
      have hle := hC (u n - u 0) (hdiff_harm 0 n) hnn x (mem_insert x {y}) y
        (mem_insert_of_mem x rfl)
      have hyn : u n y ≤ M := hM ⟨n, rfl⟩
      simp only [Pi.sub_apply] at hle
      have hmul : C * (u n y - u 0 y) ≤ C * (M - u 0 y) :=
        mul_le_mul_of_nonneg_left (by linarith) hC_nn
      linarith
    exact tendsto_atTop_ciSup (fun _ _ hmn => hmono hmn x hx) hbdd_x
  have hunif : ∀ Ω' : Set E, Bornology.IsBounded Ω' → closure Ω' ⊆ Ω →
      TendstoUniformlyOn u v atTop Ω' := by
    intro Ω' hΩ'_bdd hΩ'_cl
    have hK_comp : IsCompact (closure Ω' ∪ {y}) :=
      hΩ'_bdd.isCompact_closure.union isCompact_singleton
    have hK_sub : closure Ω' ∪ {y} ⊆ Ω := union_subset hΩ'_cl (singleton_subset_iff.mpr hy)
    obtain ⟨C, hC_nn, hC⟩ := harnack_inequality hK_comp hΩ hΩc hK_sub
    have hucauchy : UniformCauchySeqOn u atTop Ω' := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have hC1_pos : 0 < C + 1 := by linarith
      have hy_cauchy : CauchySeq (fun n => u n y) := hy_lim.cauchySeq
      rw [Metric.cauchySeq_iff] at hy_cauchy
      obtain ⟨N, hN⟩ := hy_cauchy (ε / (C + 1)) (div_pos hε hC1_pos)
      refine ⟨N, fun m hm n hn x hx => ?_⟩
      have hdist_y : |u m y - u n y| < ε / (C + 1) := by
        simpa [Real.dist_eq] using hN m hm n hn
      have hbound_pair : ∀ a b, a ≤ b → |u b x - u a x| ≤ C * |u b y - u a y| := by
        intro a b hab
        have hnn : ∀ z ∈ Ω, 0 ≤ (u b - u a) z := fun z hz =>
          sub_nonneg.mpr (hmono hab z hz)
        have hle := hC (u b - u a) (hdiff_harm a b) hnn x (Or.inl (subset_closure hx))
          y (Or.inr rfl)
        simp only [Pi.sub_apply] at hle
        rw [abs_of_nonneg (sub_nonneg.mpr (hmono hab x (hΩ'_cl (subset_closure hx)))),
          abs_of_nonneg (sub_nonneg.mpr (hmono hab y hy))]
        exact hle
      have hdist_x : |u m x - u n x| ≤ C * |u m y - u n y| := by
        rcases le_total m n with hmn | hnm
        · rw [abs_sub_comm (u m x), abs_sub_comm (u m y)]
          exact hbound_pair m n hmn
        · exact hbound_pair n m hnm
      rw [Real.dist_eq]
      calc |u m x - u n x| ≤ C * |u m y - u n y| := hdist_x
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist_y.le hC_nn
        _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hC1_pos)
        _ = ε := mul_div_cancel₀ ε hC1_pos.ne'
    exact hucauchy.tendstoUniformlyOn_of_tendsto fun x hx =>
      hpt_lim x (hΩ'_cl (subset_closure hx))
  have hv_harm : HarmonicOnNhd v Ω := by
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hcl_sub : closure (ball x (r / 2)) ⊆ Ω :=
      (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball (half_lt_self hr_pos))).trans hr_sub
    have hball_unif : TendstoUniformlyOn u v atTop (ball x (r / 2)) :=
      hunif (ball x (r / 2)) isBounded_ball hcl_sub
    have hball_harm : HarmonicOnNhd v (ball x (r / 2)) :=
      gt_harmonicOnNhd_of_tendstoUniformlyOn isOpen_ball
        (fun n => (hu n).mono (subset_closure.trans hcl_sub)) hball_unif
    exact hball_harm x (mem_ball_self (half_pos hr_pos))
  exact ⟨v, hv_harm, hunif⟩

end PDEBase.Elliptic
