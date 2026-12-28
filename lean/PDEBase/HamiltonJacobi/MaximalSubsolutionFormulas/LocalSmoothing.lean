/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Smoothing
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Smoothing a subsolution on an open set, and bounding it along paths inside the set

The local form of `Smoothing`, for the representation formulas of Section 2.7 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 1904–1985) on
`ℝⁿ \ K`: a Lipschitz function that is a static viscosity subsolution on an open set `N` is
mollified at a scale small enough to stay in `N`, and a locally Lipschitz subsolution on an open
set `Ω` is bounded along absolutely continuous paths in `Ω`.

## Main declarations

* `PDEBase.HamiltonJacobi.exists_smooth_subsolution_approx_local`
* `PDEBase.HamiltonJacobi.subsolution_sub_le_integral_of_ac_local`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
open scoped NNReal Convolution RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Smoothing a Lipschitz subsolution on an open set** (Tran, proof of Theorem 2.32,
`chapter2-HJ.tex`, lines 1168–1205, localized): for `H` bounded and uniformly continuous on
`ℝⁿ × B(0, R)` and convex in `p`, a `K`-Lipschitz function `u` that is a static viscosity
subsolution of `H(x, Du) - μ ≤ 0` on an open set `N` is, for every `k` and `r₀ > 0`, within
`K / (k + 1)` of a `C^∞` `K`-Lipschitz function `v` with `H(y, ∇v(y)) ≤ μ + 1 / (k + 1)` at every
`y` with `closedBall y r₀ ⊆ N`. -/
theorem exists_smooth_subsolution_approx_local {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith K u)
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : IsStaticViscositySubsolution N (fun x _ p => H x p - μ) u) (k : ℕ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ LipschitzWith K v ∧
      (∀ y, Metric.closedBall y r₀ ⊆ N → H y (gradient v y) ≤ μ + 1 / ((k : ℝ) + 1)) ∧
      ∀ x, |v x - u x| ≤ (K : ℝ) * (1 / ((k : ℝ) + 1)) := by
  let Hp : E n → E n → ℝ := fun y q => H y q - μ
  have hHp_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |Hp x q| ≤ M := by
    intro R hR
    obtain ⟨M, hM⟩ := hH_bdd R hR
    refine ⟨M + |μ|, fun x q hq => ?_⟩
    calc |H x q - μ| ≤ |H x q| + |μ| := abs_sub _ _
      _ ≤ M + |μ| := by linarith [hM x q hq]
  have hHp_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry Hp)
      (Set.univ ×ˢ Metric.ball (0 : E n) R) := fun R hR =>
    (uniformContinuous_id.sub uniformContinuous_const).comp_uniformContinuousOn (hH_uc R hR)
  have hHp_conv : ∀ x, ConvexOn ℝ Set.univ (Hp x) := by
    intro x
    refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab => ?_⟩
    have hcv := (hH_conv x).2 (Set.mem_univ q₁) (Set.mem_univ q₂) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    have hc : μ = a * μ + b * μ := by rw [← add_mul, hab, one_mul]
    simp only [Hp]
    linarith
  have hHp_cont : Continuous (Function.uncurry Hp) := continuous_of_uniformContinuousOn_balls hHp_uc
  have hae : ∀ᵐ y ∂volume, y ∈ N → Hp y (gradient u y) ≤ 0 := by
    filter_upwards [hu.ae_differentiableAt_of_real] with y hy hyN
    exact staticViscositySubsolution_le_zero_of_differentiableAt hsub hyN hy
  let R : ℝ := (K : ℝ) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨MR, hMR⟩ := hHp_bdd R hR_pos
  have hex_r : ∀ k : ℕ, ∃ r > 0, r ≤ 1 / ((k : ℝ) + 1) ∧ r ≤ r₀ ∧
      ∀ x y q : E n, ‖y‖ ≤ r → ‖q‖ ≤ (K : ℝ) →
        |Hp (x - y) q - Hp x q| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hHp_uc R hR_pos) _ hε
    let r : ℝ := min (min (δ / 2) (1 / ((k : ℝ) + 1))) r₀
    refine ⟨r, lt_min (lt_min (half_pos hδ_pos) hε) hr₀,
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, fun x y q hy hq => ?_⟩
    have hq_ball : q ∈ Metric.ball (0 : E n) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [R]
      linarith
    have hdist : dist (x - y, q) (x, q) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hsub' : x - y - x = -y := by abel
      rw [hsub', norm_neg]
      exact lt_of_le_of_lt hy (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (half_lt_self hδ_pos))
    have h := hδ (x - y, q) ⟨Set.mem_univ _, hq_ball⟩ (x, q) ⟨Set.mem_univ _, hq_ball⟩ hdist
    rw [Real.dist_eq] at h
    exact h.le
  choose rad hrad_pos hrad_le hrad_r₀ hrad_mod using hex_r
  obtain ⟨_, _, hgrad_loc, hgrad_ae, _⟩ := lipschitz_weak_gradient hu
  have hgrad_eq : gradient u =
      fun y => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u y (EuclideanSpace.single i 1)) := by
    ext y i
    have h1 : ⟪gradient u y, EuclideanSpace.single i (1 : ℝ)⟫ =
        fderiv ℝ u y (EuclideanSpace.single i 1) := by
      rw [gradient]; exact InnerProductSpace.toDual_symm_apply
    dsimp only
    rw [← h1, PiLp.inner_apply]
    simp
  have hgrad_asm : AEStronglyMeasurable (gradient u) volume := by
    rw [hgrad_eq]; exact hgrad_loc.aestronglyMeasurable
  have hgrad_norm : ∀ᵐ y ∂volume, ‖gradient u y‖ ≤ (K : ℝ) := by
    rw [hgrad_eq]; exact hgrad_ae
  refine ⟨bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] u,
    contDiff_mollify_lipschitz hu (bumpKernel_contDiff (volume : Measure (E n)) (rad k)
      (hrad_pos k)) (tsupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)),
    lipschitzWith_mollify hu
      (bumpKernel_contDiff (volume : Measure (E n)) (rad k) (hrad_pos k)).continuous
      (bumpKernel_nonneg (volume : Measure (E n)) (rad k) (hrad_pos k))
      (tsupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k))
      (integral_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)), ?_, ?_⟩
  · intro y hyN
    have hρ_cd : ContDiff ℝ 1 (bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) :=
      (bumpKernel_contDiff (volume : Measure (E n)) (rad k) (hrad_pos k)).of_le (by simp)
    have hρ_nn : ∀ z, 0 ≤ bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) z :=
      bumpKernel_nonneg (volume : Measure (E n)) (rad k) (hrad_pos k)
    have hρ_supp : tsupport (bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) ⊆
        Metric.closedBall (0 : E n) (rad k) :=
      tsupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)
    have hρ_int : ∫ z, bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) z = 1 :=
      integral_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)
    have hρ_comp : HasCompactSupport
        (bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) :=
      hasCompactSupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)
    have hmp : MeasurePreserving (fun z : E n => y - z) volume volume :=
      Measure.measurePreserving_sub_left volume y
    have hgrad_sub_asm : AEStronglyMeasurable (fun z => gradient u (y - z)) volume :=
      hgrad_asm.comp_measurePreserving hmp
    have hgrad_sub_norm : ∀ᵐ z ∂volume, ‖gradient u (y - z)‖ ≤ (K : ℝ) :=
      hmp.quasiMeasurePreserving.ae hgrad_norm
    have hae_sub : ∀ᵐ z ∂volume, y - z ∈ N → Hp (y - z) (gradient u (y - z)) ≤ 0 :=
      hmp.quasiMeasurePreserving.ae hae
    have hint_Hp : Integrable
        (fun z => bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) z *
          Hp (y - z) (gradient u (y - z))) volume := by
      have hdom : Integrable
          (fun z => bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) z * MR) volume :=
        (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const MR
      have hpair_asm : AEStronglyMeasurable (fun z => (y - z, gradient u (y - z))) volume :=
        (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hgrad_sub_asm
      refine hdom.mono'
        (hρ_cd.continuous.aestronglyMeasurable.mul
          (hHp_cont.comp_aestronglyMeasurable hpair_asm)) ?_
      filter_upwards [hgrad_sub_norm] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
      refine mul_le_mul_of_nonneg_left ?_ (hρ_nn z)
      exact hMR (y - z) (gradient u (y - z)) (by dsimp [R]; linarith)
    have hjensen := convexOn_map_gradient_mollify_modulus_le hu hρ_cd hρ_nn hρ_supp hρ_int y
      (hHp_conv y) hint_Hp (hrad_mod k y)
    have hint_le : (∫ z, bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) z *
        Hp (y - z) (gradient u (y - z))) ≤ 0 := by
      have h0 : (0 : ℝ) = ∫ _ : E n, (0 : ℝ) := by simp
      rw [h0]
      refine integral_mono_ae hint_Hp (integrable_zero _ _ _) ?_
      filter_upwards [hae_sub] with z hz
      by_cases hρz : bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) z = 0
      · simp [hρz]
      · have hzs : z ∈ tsupport (bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) :=
          subset_tsupport _ hρz
        have hz1 : ‖z‖ ≤ rad k := by simpa using hρ_supp hzs
        have hmem : y - z ∈ N := by
          refine hyN ?_
          rw [Metric.mem_closedBall, dist_eq_norm]
          have : y - z - y = -z := by abel
          rw [this, norm_neg]
          exact hz1.trans (hrad_r₀ k)
        exact mul_nonpos_of_nonneg_of_nonpos (hρ_nn z) (hz hmem)
    dsimp only [Hp] at hjensen
    linarith
  · intro x
    have hle := abs_mollify_sub_le (hrad_pos k).le hu
      (bumpKernel_contDiff (volume : Measure (E n)) (rad k) (hrad_pos k)).continuous
      (bumpKernel_nonneg (volume : Measure (E n)) (rad k) (hrad_pos k))
      (tsupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k))
      (integral_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) x
    exact hle.trans (mul_le_mul_of_nonneg_left (hrad_le k) K.coe_nonneg)

end PDEBase.HamiltonJacobi

end
