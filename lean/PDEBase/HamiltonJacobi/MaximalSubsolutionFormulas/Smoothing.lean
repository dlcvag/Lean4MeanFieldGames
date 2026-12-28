/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import PDEBase.HamiltonJacobi.StaticViscosity
import AnalysisBase.Lp.BumpKernel
import AnalysisBase.Sobolev.LipschitzMollification
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Smoothing a Lipschitz subsolution and bounding it along absolutely continuous paths

Tools for the representation formulas of Section 2.7 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter2-HJ.tex`, lines 1704–1985), following Step 1 of the proof of
Theorem 2.47 (lines 1740–1768).

## Main declarations

* `PDEBase.HamiltonJacobi.exists_smooth_subsolution_approx`: for `H` bounded and uniformly
  continuous on `ℝⁿ × B(0, R)` and convex in `p`, a Lipschitz static viscosity subsolution of
  `H(x, Du) ≤ μ` is the uniform limit of `C^∞` Lipschitz functions `v` with
  `H(x, Dv) ≤ μ + 1/(k + 1)` everywhere (mollification, as in the proof of Theorem 2.32).
* `PDEBase.HamiltonJacobi.subsolution_sub_le_integral_of_ac`: if `u` is such a subsolution and
  `γ` is absolutely continuous on `[0, t]`, with `⟨q, γ'⟩ ≤ F + C η` whenever `H(γ, q) ≤ μ + η`,
  then `u(γ(t)) - u(γ(0)) ≤ ∫₀ᵗ F`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
open scoped NNReal Convolution RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Smoothing a Lipschitz subsolution** (Tran, proof of Theorem 2.47, Step 1,
`chapter2-HJ.tex`, lines 1740–1752, with the mollification of the proof of Theorem 2.32,
lines 1168–1205): for `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0` and
convex in `p`, every `K`-Lipschitz static viscosity subsolution `u` of `H(x, Du) - μ ≤ 0` on `ℝⁿ`
is, for every `k`, within `K / (k + 1)` of a `C^∞` `K`-Lipschitz function `v` with
`H(x, ∇v(x)) ≤ μ + 1 / (k + 1)` for every `x`. -/
theorem exists_smooth_subsolution_approx {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith K u)
    (hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) u) (k : ℕ) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ LipschitzWith K v ∧
      (∀ y, H y (gradient v y) ≤ μ + 1 / ((k : ℝ) + 1)) ∧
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
  have hae : ∀ᵐ y ∂volume, Hp y (gradient u y) ≤ 0 := by
    have h0 := (isStaticViscositySubsolution_iff_ae_of_convex (lam := 0)
      hHp_bdd hHp_uc hHp_conv hu).mp (by simpa [Hp] using hsub)
    simpa only [zero_mul, zero_add] using h0
  let R : ℝ := (K : ℝ) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨MR, hMR⟩ := hHp_bdd R hR_pos
  have hex_r : ∀ k : ℕ, ∃ r > 0, r ≤ 1 / ((k : ℝ) + 1) ∧
      ∀ x y q : E n, ‖y‖ ≤ r → ‖q‖ ≤ (K : ℝ) →
        |Hp (x - y) q - Hp x q| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hHp_uc R hR_pos) _ hε
    let r : ℝ := min (δ / 2) (1 / ((k : ℝ) + 1))
    refine ⟨r, lt_min (half_pos hδ_pos) hε, min_le_right _ _, fun x y q hy hq => ?_⟩
    have hq_ball : q ∈ Metric.ball (0 : E n) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [R]
      linarith
    have hdist : dist (x - y, q) (x, q) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hsub' : x - y - x = -y := by abel
      rw [hsub', norm_neg]
      exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have h := hδ (x - y, q) ⟨Set.mem_univ _, hq_ball⟩ (x, q) ⟨Set.mem_univ _, hq_ball⟩ hdist
    rw [Real.dist_eq] at h
    exact h.le
  choose rad hrad_pos hrad_le hrad_mod using hex_r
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
  refine
      ⟨bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u,
    contDiff_mollify_lipschitz hu (bumpKernel_contDiff volume (rad k) (hrad_pos k))
      (tsupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)),
    lipschitzWith_mollify hu
      (bumpKernel_contDiff volume (rad k) (hrad_pos k)).continuous
      (bumpKernel_nonneg volume (rad k) (hrad_pos k))
      (tsupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k))
      (integral_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)), ?_, ?_⟩
  · intro y
    have hρ_cd : ContDiff ℝ 1 (bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) :=
      (bumpKernel_contDiff volume (rad k) (hrad_pos k)).of_le (by simp)
    have hρ_nn : ∀ z, 0 ≤ bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) z :=
      bumpKernel_nonneg volume (rad k) (hrad_pos k)
    have hρ_supp : tsupport (bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) ⊆
        Metric.closedBall (0 : E n) (rad k) :=
      tsupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)
    have hρ_int : ∫ z, bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k) z = 1 :=
      integral_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)
    have hρ_comp : HasCompactSupport (bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) :=
      hasCompactSupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)
    have hmp : MeasurePreserving (fun z : E n => y - z) volume volume :=
      Measure.measurePreserving_sub_left volume y
    have hgrad_sub_asm : AEStronglyMeasurable (fun z => gradient u (y - z)) volume :=
      hgrad_asm.comp_measurePreserving hmp
    have hgrad_sub_norm : ∀ᵐ z ∂volume, ‖gradient u (y - z)‖ ≤ (K : ℝ) :=
      hmp.quasiMeasurePreserving.ae hgrad_norm
    have hae_sub : ∀ᵐ z ∂volume, Hp (y - z) (gradient u (y - z)) ≤ 0 :=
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
      exact mul_nonpos_of_nonneg_of_nonpos (hρ_nn z) hz
    dsimp only [Hp] at hjensen
    linarith
  · intro x
    have hle := abs_mollify_sub_le (hrad_pos k).le hu
      (bumpKernel_contDiff volume (rad k) (hrad_pos k)).continuous
      (bumpKernel_nonneg volume (rad k) (hrad_pos k))
      (tsupport_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k))
      (integral_bumpKernel (volume : Measure (E n)) (rad k) (hrad_pos k)) x
    exact hle.trans (mul_le_mul_of_nonneg_left (hrad_le k) K.coe_nonneg)

/-- An absolutely continuous path `γ : ℝ → ℝⁿ` on `[0, t]` is differentiable at almost every point
of `(0, t)`: each coordinate is an absolutely continuous real function. -/
theorem ae_differentiableAt_of_absolutelyContinuousOnInterval {n : ℕ} {t : ℝ} (ht : 0 < t)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : AbsolutelyContinuousOnInterval γ 0 t) :
    ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), DifferentiableAt ℝ γ s := by
  have hcoord : ∀ i : Fin n, ∀ᵐ s : ℝ, s ∈ uIcc 0 t → DifferentiableAt ℝ (fun s => γ s i) s := by
    intro i
    have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) => x i) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      have := EuclideanSpace.norm_eq (x - y)
      calc |x i - y i| = ‖(x - y) i‖ := by simp
        _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
        _ = dist x y := (dist_eq_norm x y).symm
    exact (hlip.comp_absolutelyContinuousOnInterval hγ).ae_differentiableAt
  have hall : ∀ᵐ s : ℝ, ∀ i : Fin n, s ∈ uIcc 0 t → DifferentiableAt ℝ (fun s => γ s i) s :=
    ae_all_iff.mpr hcoord
  refine ae_restrict_of_ae_restrict_of_subset (s := Ioo 0 t) subset_rfl ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hall] with s hs hmem
  have hmem' : s ∈ uIcc 0 t := by
    rw [uIcc_of_le ht.le]; exact Ioo_subset_Icc_self hmem
  exact differentiableAt_euclidean.mpr fun i => hs i hmem'

/-- **Step 1 of Tran's Theorem 2.47 along an absolutely continuous path** (`chapter2-HJ.tex`,
lines 1740–1768): let `H` be bounded and uniformly continuous on `ℝⁿ × B(0, R)` and convex in `p`,
let `u` be a Lipschitz static viscosity subsolution of `H(x, Du) - μ ≤ 0`, and let `γ` be
absolutely continuous on `[0, t]`. If `F` is integrable on `[0, t]` and, for almost every `s`,
`⟨q, γ'(s)⟩ ≤ F(s) + C η` whenever `H(γ(s), q) ≤ μ + η` and `η ≥ 0`, then
`u(γ(t)) - u(γ(0)) ≤ ∫₀ᵗ F`. -/
theorem subsolution_sub_le_integral_of_ac {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith K u)
    (hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) u)
    {t : ℝ} (ht : 0 < t) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : AbsolutelyContinuousOnInterval γ 0 t) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 t) {C : ℝ}
    (hFγ : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), ∀ (q : EuclideanSpace ℝ (Fin n)) (η : ℝ),
      0 ≤ η → H (γ s) q ≤ μ + η → inner ℝ q (deriv γ s) ≤ F s + C * η) :
    u (γ t) - u (γ 0) ≤ ∫ s in (0 : ℝ)..t, F s := by
  have hdiff := ae_differentiableAt_of_absolutelyContinuousOnInterval ht hγ
  have hk : ∀ k : ℕ, u (γ t) - u (γ 0) ≤
      (∫ s in (0 : ℝ)..t, F s) + t * (C * (1 / ((k : ℝ) + 1))) +
        2 * ((K : ℝ) * (1 / ((k : ℝ) + 1))) := by
    intro k
    obtain ⟨v, hv_smooth, hv_lip, hv_pde, hv_close⟩ :=
      exists_smooth_subsolution_approx hH_bdd hH_uc hH_conv hu hsub k
    have hvγ_ac : AbsolutelyContinuousOnInterval (v ∘ γ) 0 t :=
      hv_lip.comp_absolutelyContinuousOnInterval hγ
    have hFTC : ∫ s in (0 : ℝ)..t, deriv (v ∘ γ) s = v (γ t) - v (γ 0) :=
      hvγ_ac.integral_deriv_eq_sub
    have hae_le : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)),
        deriv (v ∘ γ) s ≤ F s + C * (1 / ((k : ℝ) + 1)) := by
      filter_upwards [hdiff, hFγ] with s hs hFs
      have hv_diff : DifferentiableAt ℝ v (γ s) :=
        (hv_smooth.differentiable (by simp)) (γ s)
      have hcomp := hv_diff.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt
      have hgrad_apply : fderiv ℝ v (γ s) (deriv γ s) =
          inner ℝ (gradient v (γ s)) (deriv γ s) := by
        rw [gradient]
        exact (InnerProductSpace.toDual_symm_apply).symm
      rw [hgrad_apply] at hcomp
      have hd : deriv (v ∘ γ) s = inner ℝ (gradient v (γ s)) (deriv γ s) := hcomp.deriv
      rw [hd]
      exact hFs _ _ (by positivity) (hv_pde (γ s))
    have hint_rhs : IntervalIntegrable (fun s => F s + C * (1 / ((k : ℝ) + 1))) volume 0 t :=
      hF.add intervalIntegrable_const
    have hae_Icc : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)),
        deriv (v ∘ γ) s ≤ F s + C * (1 / ((k : ℝ) + 1)) := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.le
      hvγ_ac.intervalIntegrable_deriv hint_rhs hae_Icc
    rw [hFTC, intervalIntegral.integral_add hF intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsub0 : t - 0 = t := by ring
    rw [hsub0] at hmono
    have h1 := hv_close (γ t)
    have h2 := hv_close (γ 0)
    have h1' := (abs_le.mp h1).1
    have h2' := (abs_le.mp h2).2
    linarith
  have hlim : Tendsto (fun k : ℕ => (∫ s in (0 : ℝ)..t, F s) +
      t * (C * (1 / ((k : ℝ) + 1))) + 2 * ((K : ℝ) * (1 / ((k : ℝ) + 1))))
      atTop (𝓝 ((∫ s in (0 : ℝ)..t, F s) + t * (C * 0) + 2 * ((K : ℝ) * 0))) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul (h0.const_mul C))).add
      ((h0.const_mul (K : ℝ)).const_mul 2)
  have := ge_of_tendsto' hlim hk
  simpa using this

end PDEBase.HamiltonJacobi

end
