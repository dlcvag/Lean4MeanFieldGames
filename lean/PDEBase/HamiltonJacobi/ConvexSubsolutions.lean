/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.BumpKernel
import AnalysisBase.Sobolev.LipschitzMollification
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.StrictExtremaStability
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Almost-Everywhere Subsolutions of Convex Static Hamilton–Jacobi Equations

This file formalizes Theorem 2.32 (`Lec18 - thm1`, `chapter2-HJ.tex`, lines 1158–1166; proof at
lines 1168–1205) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (due to
Barron and Jensen): for a Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` that is bounded and uniformly continuous
on `ℝⁿ × B(0, R)` for every `R > 0` and convex in `p`, a Lipschitz function `u : ℝⁿ → ℝ` is a
static viscosity subsolution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if
`λ u(x) + H(x, ∇u(x)) ≤ 0` for Lebesgue-almost every `x ∈ ℝⁿ`.

We also prove the static viscosity subsolution stability lemma under locally uniform convergence
(`isStaticViscositySubsolution_of_tendstoLocallyUniformly`), using Lemma 1.12
(`PDEBase.HamiltonJacobi.StrictExtremaStability`) and `StaticViscosityTest`.

## Proof outline (Tran, `chapter2-HJ.tex`, lines 1168–1205)

* `(→)`: by Rademacher's theorem (`LipschitzWith.ae_differentiableAt`), `u` is differentiable
  almost everywhere; at every differentiability point,
  `staticViscositySubsolution_le_zero_of_differentiableAt` yields `λ u(x) + H(x, ∇u(x)) ≤ 0`.
* `(←)`: mollify `u` with `bumpKernel volume r_k` (`AnalysisBase.Lp.BumpKernel`) where `r_k → 0`
  is chosen from the uniform continuity modulus of `H` on `ℝⁿ × B(0, K + 1)`. By
  `convexOn_map_gradient_mollify_modulus_le` (`AnalysisBase.Sobolev.LipschitzMollification`), each
  mollification `u_k` is a `C^∞` classical subsolution of `λ u_k + H(x, Du_k) - 1/(k + 1) ≤ 0`.
  Since `u_k → u` uniformly (`abs_mollify_sub_le`), static subsolution stability concludes
  that `u` is a static viscosity subsolution.

## Main declarations

* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_tendstoLocallyUniformly`
* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_ae_of_convex`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
open scoped NNReal Convolution RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Stability of static viscosity subsolutions under locally uniform convergence -/

/-- **Stability of static viscosity subsolutions under locally uniform convergence** (via Tran,
Lemma 1.12, `StrictExtremaStability.lean`):
If `Ω ⊆ ℝⁿ` is open, `F` is continuous on `Ω × ℝ × ℝⁿ`, continuous functions `u k` converge
locally uniformly to `v`, `err k → 0`, and each `u k` is a static viscosity subsolution of
`F(x, u_k, Du_k) - err k ≤ 0` on `Ω`, then `v` is a static viscosity subsolution of
`F(x, v, Dv) ≤ 0` on `Ω`. -/
theorem isStaticViscositySubsolution_of_tendstoLocallyUniformly {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {err : ℕ → ℝ}
    (hu_cont : ∀ k, Continuous (u k))
    (htend : TendstoLocallyUniformly u v Filter.atTop)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hsub : ∀ k, IsStaticViscositySubsolution Ω (fun x r p => F x r p - err k) (u k)) :
    IsStaticViscositySubsolution Ω F v := by
  have hv_cont : Continuous v := htend.continuous (Filter.Frequently.of_forall hu_cont)
  rw [isStaticViscositySubsolution_iff_contDiff_strictLocalMax hΩ hv_cont.continuousOn]
  intro φ hφ x₀ hx₀ hstrict
  obtain ⟨seq, σ, hσ_mono, hseq_max, hseq_tend⟩ :=
    exists_isLocalMax_subseq_tendsto_of_strictLocalMax hu_cont hφ.continuous htend hstrict
  -- Along the subsequence σ, eventually seq (σ k) ∈ Ω and is a local max of u (σ k) - φ
  have hσ_atTop : Tendsto σ atTop atTop := hσ_mono.tendsto_atTop
  have hev_max : ∀ᶠ k in atTop, IsLocalMax (fun y => u (σ k) y - φ y) (seq (σ k)) :=
    hσ_atTop.eventually hseq_max
  have hev_mem : ∀ᶠ k in atTop, seq (σ k) ∈ Ω :=
    hseq_tend.eventually (hΩ.mem_nhds hx₀)
  have hev_ineq : ∀ᶠ k in atTop,
      F (seq (σ k)) (u (σ k) (seq (σ k))) (gradient φ (seq (σ k))) - err (σ k) ≤ 0 := by
    filter_upwards [hev_max, hev_mem] with k hk_max hk_mem
    exact (isStaticViscositySubsolution_iff_contDiff hΩ (hu_cont (σ k)).continuousOn).mp
      (hsub (σ k)) φ hφ (seq (σ k)) hk_mem hk_max
  -- u (σ k) (seq (σ k)) → v x₀ by locally uniform convergence
  have hval_tend : Tendsto (fun k => u (σ k) (seq (σ k))) atTop (𝓝 (v x₀)) := by
    have htend_sub : TendstoLocallyUniformly (fun k => u (σ k)) v atTop :=
      fun s hs x =>
        let ⟨t, ht, h⟩ := htend s hs x
        ⟨t, ht, hσ_atTop.eventually h⟩
    exact htend_sub.tendsto_comp hv_cont.continuousAt hseq_tend
  -- gradient φ (seq (σ k)) → gradient φ x₀ since φ ∈ C¹
  have hgrad_tend : Tendsto (fun k => gradient φ (seq (σ k))) atTop (𝓝 (gradient φ x₀)) := by
    have hfd_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    have hgr_cont : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hfd_cont
    exact hgr_cont.continuousAt.tendsto.comp hseq_tend
  have hF_at : ContinuousAt
      (fun q : E n × ℝ × E n => F q.1 q.2.1 q.2.2) (x₀, v x₀, gradient φ x₀) :=
    hF_cont.continuousAt ((hΩ.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨hx₀, trivial, trivial⟩)
  have hF_tend : Tendsto
      (fun k => F (seq (σ k)) (u (σ k) (seq (σ k))) (gradient φ (seq (σ k))) - err (σ k))
      atTop (𝓝 (F x₀ (v x₀) (gradient φ x₀) - 0)) :=
    (hF_at.tendsto.comp (hseq_tend.prodMk_nhds (hval_tend.prodMk_nhds hgrad_tend))).sub
      (herr.comp hσ_atTop)
  have hlim := le_of_tendsto hF_tend hev_ineq
  simpa only [sub_zero] using hlim

/-! ### Helper lemma: global continuity of `H` from uniform continuity on balls -/

/-! ### Theorem 2.32: Barron–Jensen characterization of Lipschitz subsolutions -/

/-- **Theorem 2.32** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`Lec18 - thm1`, `chapter2-HJ.tex`, lines 1158–1166; proof at lines 1168–1205):
For `λ ∈ ℝ` and a Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` that is bounded and uniformly continuous on
`ℝⁿ × B(0, R)` for every `R > 0` and convex in `p`, a `K`-Lipschitz function `u : ℝⁿ → ℝ` is a
static viscosity subsolution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if
`λ u(x) + H(x, ∇u(x)) ≤ 0` for Lebesgue-almost every `x ∈ ℝⁿ`. -/
theorem isStaticViscositySubsolution_iff_ae_of_convex {n : ℕ} {K : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hu : LipschitzWith K u) :
    IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p) u ↔
      ∀ᵐ x ∂MeasureTheory.volume, lam * u x + H x (gradient u x) ≤ 0 := by
  constructor
  · -- (i) → (ii): viscosity subsolution + Rademacher → a.e. subsolution
    intro hsub
    filter_upwards [hu.ae_differentiableAt] with x hx
    exact staticViscositySubsolution_le_zero_of_differentiableAt hsub (Set.mem_univ x) hx
  · -- (ii) → (i): mollify u, apply Jensen with spatial modulus, pass to the limit
    intro hae
    have hH_cont : Continuous (Function.uncurry H) :=
      continuous_of_uniformContinuousOn_balls hH_uc
    let R : ℝ := (K : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    obtain ⟨MR, hMR⟩ := hH_bdd R hR_pos
    have hMR_nn : 0 ≤ MR :=
      (abs_nonneg (H 0 0)).trans (hMR 0 0 (by simpa [norm_zero] using hR_pos))
    -- From uniform continuity of H on ℝⁿ × B(0, R), choose radius r_k > 0 for error 1 / (k + 1)
    have hex_r : ∀ k : ℕ, ∃ r > 0, r ≤ 1 / ((k : ℝ) + 1) ∧
        ∀ x y p : E n, ‖y‖ ≤ r → ‖p‖ ≤ (K : ℝ) →
          |H (x - y) p - H x p| ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hH_uc R hR_pos) _ hε
      let r : ℝ := min (δ / 2) (1 / ((k : ℝ) + 1))
      refine ⟨r, lt_min (half_pos hδ_pos) hε, min_le_right _ _, fun x y p hy hp => ?_⟩
      have hp_ball : p ∈ Metric.ball (0 : E n) R := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [R]
        linarith
      have hdist : dist (x - y, p) (x, p) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : x - y - x = -y := by abel
        rw [hsub, norm_neg]
        exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      have h := hδ (x - y, p) ⟨Set.mem_univ _, hp_ball⟩ (x, p) ⟨Set.mem_univ _, hp_ball⟩ hdist
      rw [Real.dist_eq] at h
      exact h.le
    choose rad hrad_pos hrad_le hrad_mod using hex_r
    -- Define the mollified sequence u_k = (bumpKernel volume (rad k)) ⋆ u
    let ρ : ℕ → E n → ℝ := fun k => bumpKernel volume (rad k) (hrad_pos k)
    let uSeq : ℕ → E n → ℝ := fun k =>
      ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    -- Weak gradient measurability and a.e. norm bound for u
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
    -- Each uSeq k is smooth (hence continuous)
    have huSeq_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (uSeq k) := fun k =>
      contDiff_mollify_lipschitz hu (bumpKernel_contDiff volume (rad k) (hrad_pos k))
        (tsupport_bumpKernel volume (rad k) (hrad_pos k))
    have huSeq_cont : ∀ k, Continuous (uSeq k) := fun k => (huSeq_smooth k).continuous
    -- uSeq k → u uniformly (hence locally uniformly)
    have htend : TendstoLocallyUniformly uSeq u atTop := by
      refine TendstoUniformly.tendstoLocallyUniformly ?_
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / ε)
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk x => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hle := abs_mollify_sub_le (hrad_pos k).le hu
        (bumpKernel_contDiff volume (rad k) (hrad_pos k)).continuous
        (bumpKernel_nonneg volume (rad k) (hrad_pos k))
        (tsupport_bumpKernel volume (rad k) (hrad_pos k))
        (integral_bumpKernel volume (rad k) (hrad_pos k)) x
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hKr : (K : ℝ) * rad k < ε := by
        have h1 : (K : ℝ) * rad k ≤ (K : ℝ) * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hrad_le k) K.coe_nonneg
        have hN_lt : (K : ℝ) / ε < (k : ℝ) + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
        have h2 : (K : ℝ) < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hN_lt
        have h3 : (K : ℝ) * (1 / ((k : ℝ) + 1)) < ε := by
          rw [mul_one_div, div_lt_iff₀ hk_pos]
          linarith
        exact lt_of_le_of_lt h1 h3
      exact lt_of_le_of_lt hle hKr
    -- Each uSeq k is a classical (hence static viscosity) subsolution with error 1 / (k + 1)
    have huSeq_sub : ∀ k : ℕ, IsStaticViscositySubsolution Set.univ
        (fun x r p => (lam * r + H x p) - 1 / ((k : ℝ) + 1)) (uSeq k) := by
      intro k
      refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ
        ((huSeq_smooth k).of_le (by simp)).contDiffOn fun x _ => ?_
      have hρ_cd : ContDiff ℝ 1 (ρ k) :=
        (bumpKernel_contDiff volume (rad k) (hrad_pos k)).of_le (by simp)
      have hρ_nn : ∀ y, 0 ≤ ρ k y := bumpKernel_nonneg volume (rad k) (hrad_pos k)
      have hρ_supp : tsupport (ρ k) ⊆ Metric.closedBall (0 : E n) (rad k) :=
        tsupport_bumpKernel volume (rad k) (hrad_pos k)
      have hρ_int : ∫ y, ρ k y = 1 := integral_bumpKernel volume (rad k) (hrad_pos k)
      have hρ_comp : HasCompactSupport (ρ k) :=
        hasCompactSupport_bumpKernel volume (rad k) (hrad_pos k)
      have hmp : MeasurePreserving (fun y : E n => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hgrad_sub_asm : AEStronglyMeasurable (fun y => gradient u (x - y)) volume :=
        hgrad_asm.comp_measurePreserving hmp
      have hgrad_sub_norm : ∀ᵐ y ∂volume, ‖gradient u (x - y)‖ ≤ (K : ℝ) :=
        hmp.quasiMeasurePreserving.ae hgrad_norm
      have hae_sub : ∀ᵐ y ∂volume,
          lam * u (x - y) + H (x - y) (gradient u (x - y)) ≤ 0 :=
        hmp.quasiMeasurePreserving.ae hae
      have hint_H : Integrable (fun y => ρ k y * H (x - y) (gradient u (x - y))) volume := by
        have hdom : Integrable (fun y => ρ k y * MR) volume :=
          (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const MR
        have hpair_asm : AEStronglyMeasurable (fun y => (x - y, gradient u (x - y))) volume :=
          (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hgrad_sub_asm
        refine hdom.mono'
          (hρ_cd.continuous.aestronglyMeasurable.mul
            (hH_cont.comp_aestronglyMeasurable hpair_asm)) ?_
        filter_upwards [hgrad_sub_norm] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
        refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
        exact hMR (x - y) (gradient u (x - y)) (by dsimp [R]; linarith)
      have hint_u : Integrable (fun y => ρ k y * (lam * u (x - y))) volume :=
        (hρ_cd.continuous.mul
          (continuous_const.mul (hu.continuous.comp (continuous_const.sub continuous_id))))
          |>.integrable_of_hasCompactSupport hρ_comp.mul_right
      have hjensen := convexOn_map_gradient_mollify_modulus_le hu hρ_cd hρ_nn hρ_supp hρ_int x
        (hH_conv x) hint_H (hrad_mod k x)
      have hlam_eq : lam * uSeq k x = ∫ y, ρ k y * (lam * u (x - y)) := by
        have hconv : uSeq k x = ∫ y, ρ k y * u (x - y) := by simp [uSeq, convolution_def]
        rw [hconv, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => by ring)
      have hsum_le : (∫ y, (ρ k y * (lam * u (x - y)) +
          ρ k y * H (x - y) (gradient u (x - y)))) ≤ 0 := by
        have h0 : (0 : ℝ) = ∫ _ : E n, (0 : ℝ) := by simp
        rw [h0]
        refine integral_mono_ae (hint_u.add hint_H) (integrable_zero _ _ _) ?_
        filter_upwards [hae_sub] with y hy
        have hfac : ρ k y * (lam * u (x - y)) + ρ k y * H (x - y) (gradient u (x - y)) =
            ρ k y * (lam * u (x - y) + H (x - y) (gradient u (x - y))) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (hρ_nn y) hy
      rw [integral_add hint_u hint_H] at hsum_le
      linarith
    -- Pass to the limit k → ∞ via static stability
    have hF_cont : ContinuousOn
        (fun q : E n × ℝ × E n => lam * q.2.1 + H q.1 q.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
      have h1 : Continuous (fun q : E n × ℝ × E n => lam * q.2.1) :=
        continuous_const.mul (continuous_fst.comp continuous_snd)
      have h2 : Continuous (fun q : E n × ℝ × E n => H q.1 q.2.2) :=
        hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (h1.add h2).continuousOn
    exact isStaticViscositySubsolution_of_tendstoLocallyUniformly isOpen_univ hF_cont
      huSeq_cont htend tendsto_one_div_add_atTop_nhds_zero_nat huSeq_sub

end PDEBase.HamiltonJacobi
