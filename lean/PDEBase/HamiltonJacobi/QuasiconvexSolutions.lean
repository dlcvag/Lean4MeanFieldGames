/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ConvexSolutions
import AnalysisBase.Sobolev.LipschitzMollification
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Barron–Jensen Theorems for Quasiconvex Hamilton–Jacobi Equations

This file formalizes Exercise `exe: BJ for quasiconvex H` (`chapter2-HJ.tex`, lines 1354–1357) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: Theorems 2.32 and 2.34 hold
with level-set quasiconvexity (`QuasiconvexOn ℝ Set.univ (H x)`) in place of convexity.

## Proof outline (Tran, `chapter2-HJ.tex`, lines 1168–1205, 1236–1272, 1354–1357)

* For `isStaticViscositySubsolution_iff_ae_of_quasiconvex` (Theorem 2.32 for quasiconvex `H`):
  the `(→)` direction follows from Rademacher's theorem and needs no convexity. In `(←)`, Jensen's
  inequality in the convex proof is replaced by the closed-convex-set integral theorem
  (`Convex.integral_mem`): for fixed `x`, a.e. `y ∈ B(0, r_k)` has `∇u(x - y)` in the closed convex
  sublevel set `{q | H x q ≤ -λ u_k(x) + 1 / (k + 1)}` by uniform continuity of `H` and the
  Lipschitz bound on `u`. Averaging via `gradient_mollify_eq_integral_sub` against the probability
  measure `ρ_k dy` puts `∇u_k(x)` in the same sublevel set, and subsolution stability passes to
  the limit `k → ∞`.
* For `isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_quasiconvex` (Theorem 2.34 for
  quasiconvex `H`): the reflection `v = -u` reduces the subdifferential equality to the
  quasiconvex Barron–Jensen subsolution theorem for `q ↦ λ u(y) + H(y, -q)` with `λ = 0`.

## Main declarations

* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_ae_of_quasiconvex`
* `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_quasiconvex`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
open scoped NNReal RealInnerProductSpace Convolution

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (frechetSubdiff_neg_iff)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Private helpers -/

private lemma quasiconvexOn_const_add_neg {n : ℕ} (c : ℝ) {f : E n → ℝ}
    (hf : QuasiconvexOn ℝ Set.univ f) :
    QuasiconvexOn ℝ Set.univ (fun q => c + f (-q)) := by
  intro r a ha b hb s t hs ht hst
  refine ⟨Set.mem_univ _, ?_⟩
  have ha' : -a ∈ {q ∈ Set.univ | f q ≤ r - c} :=
    ⟨Set.mem_univ _, by have := ha.2; dsimp only at this; linarith⟩
  have hb' : -b ∈ {q ∈ Set.univ | f q ≤ r - c} :=
    ⟨Set.mem_univ _, by have := hb.2; dsimp only at this; linarith⟩
  have hmem := (hf (r - c)) ha' hb' hs ht hst
  have hneg : -(s • a + t • b) = s • (-a) + t • (-b) := by module
  dsimp only
  rw [hneg]
  have hf_le : f (s • (-a) + t • (-b)) ≤ r - c := hmem.2
  linarith

/-! ### Quasiconvex Barron–Jensen theorem for subsolutions (Theorem 2.32 generalized) -/

/-- **Quasiconvex Barron–Jensen theorem for subsolutions** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Exercise `exe: BJ for quasiconvex H`, `chapter2-HJ.tex`, lines
1354–1357, generalizing Theorem 2.32 at lines 1158–1205):
For `λ ∈ ℝ` and a Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` that is bounded and uniformly continuous on
`ℝⁿ × B(0, R)` for every `R > 0` and level-set quasiconvex in `p`
(`QuasiconvexOn ℝ Set.univ (H x)`), a `K`-Lipschitz function `u : ℝⁿ → ℝ` is a static viscosity
subsolution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if `λ u(x) + H(x, ∇u(x)) ≤ 0` for
Lebesgue-almost every `x ∈ ℝⁿ`. -/
theorem isStaticViscositySubsolution_iff_ae_of_quasiconvex {n : ℕ} {K : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_qconv : ∀ x, QuasiconvexOn ℝ Set.univ (H x))
    (hu : LipschitzWith K u) :
    IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p) u ↔
      ∀ᵐ x ∂MeasureTheory.volume, lam * u x + H x (gradient u x) ≤ 0 := by
  let _ := hH_bdd
  constructor
  · intro hsub
    filter_upwards [hu.ae_differentiableAt] with x hx
    exact staticViscositySubsolution_le_zero_of_differentiableAt hsub (Set.mem_univ x) hx
  · intro hae
    have hH_cont : Continuous (Function.uncurry H) :=
      continuous_of_uniformContinuousOn_balls hH_uc
    let R : ℝ := (K : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    let C_lam : ℝ := 2 * |lam| * (K : ℝ) + 1
    have hC_pos : 0 < C_lam := by dsimp [C_lam]; positivity
    have hC_ge : 2 * |lam| * (K : ℝ) ≤ C_lam := by dsimp [C_lam]; linarith
    have hex_r : ∀ k : ℕ, ∃ r > 0,
        r ≤ 1 / ((k : ℝ) + 1) ∧
        2 * |lam| * (K : ℝ) * r ≤ 1 / (2 * ((k : ℝ) + 1)) ∧
        ∀ x y p : E n, ‖y‖ ≤ r → ‖p‖ ≤ (K : ℝ) →
          |H (x - y) p - H x p| ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      intro k
      have hε : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hH_uc R hR_pos) _ hε
      let r : ℝ := min (δ / 2) (min (1 / ((k : ℝ) + 1)) (1 / (2 * C_lam * ((k : ℝ) + 1))))
      have hr_pos : 0 < r := by
        refine lt_min (half_pos hδ_pos) (lt_min (by positivity) (by positivity))
      have hr_le₁ : r ≤ 1 / ((k : ℝ) + 1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hr_le₂ : 2 * |lam| * (K : ℝ) * r ≤ 1 / (2 * ((k : ℝ) + 1)) := by
        have hr_bound : r ≤ 1 / (2 * C_lam * ((k : ℝ) + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        calc
          2 * |lam| * (K : ℝ) * r ≤ C_lam * r :=
            mul_le_mul_of_nonneg_right hC_ge hr_pos.le
          _ ≤ C_lam * (1 / (2 * C_lam * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hr_bound hC_pos.le
          _ = 1 / (2 * ((k : ℝ) + 1)) := by
            have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
            have hC_ne : C_lam ≠ 0 := hC_pos.ne'
            field_simp [hk_ne, hC_ne]
      refine ⟨r, hr_pos, hr_le₁, hr_le₂, fun x y p hy hp => ?_⟩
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
    choose rad hrad_pos hrad_le hrad_lam hrad_mod using hex_r
    let ρ : ℕ → E n → ℝ := fun k => bumpKernel volume (rad k) (hrad_pos k)
    let uSeq : ℕ → E n → ℝ := fun k =>
      ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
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
    have huSeq_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (uSeq k) := fun k =>
      contDiff_mollify_lipschitz hu (bumpKernel_contDiff volume (rad k) (hrad_pos k))
        (tsupport_bumpKernel volume (rad k) (hrad_pos k))
    have huSeq_cont : ∀ k, Continuous (uSeq k) := fun k => (huSeq_smooth k).continuous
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
      have hρ_int_fun : Integrable (ρ k) volume :=
        hρ_cd.continuous.integrable_of_hasCompactSupport hρ_comp
      let μ : Measure (E n) := volume.withDensity (fun y => ENNReal.ofReal (ρ k y))
      have hμ_prob : IsProbabilityMeasure μ := by
        constructor
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hρ_int_fun (Eventually.of_forall hρ_nn),
          hρ_int, ENNReal.ofReal_one]
      have hdens_meas : Measurable (fun y => ENNReal.ofReal (ρ k y)) :=
        ENNReal.measurable_ofReal.comp hρ_cd.continuous.measurable
      have hdens_lt_top : ∀ᵐ y ∂volume, ENNReal.ofReal (ρ k y) < ⊤ :=
        Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      have hmp : MeasurePreserving (fun y : E n => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hgrad_sub_asm : AEStronglyMeasurable (fun y => gradient u (x - y)) volume :=
        hgrad_asm.comp_measurePreserving hmp
      have hgrad_sub_norm : ∀ᵐ y ∂volume, ‖gradient u (x - y)‖ ≤ (K : ℝ) :=
        hmp.quasiMeasurePreserving.ae hgrad_norm
      have hae_sub : ∀ᵐ y ∂volume,
          lam * u (x - y) + H (x - y) (gradient u (x - y)) ≤ 0 :=
        hmp.quasiMeasurePreserving.ae hae
      have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume _
      have hgrad_int_μ : Integrable (fun y => gradient u (x - y)) μ :=
        Integrable.of_bound (hgrad_sub_asm.mono_ac hμ_ac) (K : ℝ)
          (hμ_ac.ae_le hgrad_sub_norm)
      let bound : ℝ := -lam * uSeq k x + 1 / ((k : ℝ) + 1)
      let S : Set (E n) := {q : E n | H x q ≤ bound}
      have hS_conv : Convex ℝ S := by
        simpa [S] using hH_qconv x bound
      have hS_closed : IsClosed S :=
        isClosed_le (hH_cont.comp (continuous_const.prodMk continuous_id)) continuous_const
      have hux_sub : |uSeq k x - u x| ≤ (K : ℝ) * rad k :=
        abs_mollify_sub_le (hrad_pos k).le hu hρ_cd.continuous hρ_nn hρ_supp hρ_int x
      have hS_ae : ∀ᵐ y ∂μ, gradient u (x - y) ∈ S := by
        rw [MeasureTheory.ae_withDensity_iff hdens_meas]
        filter_upwards [hgrad_sub_norm, hae_sub] with y hy_norm hy_sub hdens_ne
        have hρ_pos : 0 < ρ k y := by
          by_contra hnot
          have hle0 : ρ k y ≤ 0 := not_lt.mp hnot
          exact hdens_ne (ENNReal.ofReal_of_nonpos hle0)
        have hy_tsupp : y ∈ tsupport (ρ k) := by
          by_contra hy_not
          exact hρ_pos.ne' (image_eq_zero_of_notMem_tsupport hy_not)
        have hy_ball : ‖y‖ ≤ rad k := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hρ_supp hy_tsupp
        have hmod : |H (x - y) (gradient u (x - y)) - H x (gradient u (x - y))| ≤
            1 / (2 * ((k : ℝ) + 1)) :=
          hrad_mod k x y (gradient u (x - y)) hy_ball hy_norm
        have hu_y : |u (x - y) - u x| ≤ (K : ℝ) * rad k := by
          have hdist := hu.dist_le_mul (x - y) x
          rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hdist
          exact hdist.trans (mul_le_mul_of_nonneg_left hy_ball K.coe_nonneg)
        have hu_diff : |uSeq k x - u (x - y)| ≤ 2 * (K : ℝ) * rad k := by
          calc
            |uSeq k x - u (x - y)| = |(uSeq k x - u x) + (u x - u (x - y))| := by ring_nf
            _ ≤ |uSeq k x - u x| + |u x - u (x - y)| := abs_add_le _ _
            _ ≤ (K : ℝ) * rad k + (K : ℝ) * rad k := by rw [abs_sub_comm (u x)]; linarith
            _ = 2 * (K : ℝ) * rad k := by ring
        have hlam_diff : |lam * (uSeq k x - u (x - y))| ≤ 1 / (2 * ((k : ℝ) + 1)) := by
          rw [abs_mul]
          calc
            |lam| * |uSeq k x - u (x - y)| ≤ |lam| * (2 * (K : ℝ) * rad k) :=
              mul_le_mul_of_nonneg_left hu_diff (abs_nonneg _)
            _ = 2 * |lam| * (K : ℝ) * rad k := by ring
            _ ≤ 1 / (2 * ((k : ℝ) + 1)) := hrad_lam k
        have h1 := (abs_le.mp hmod).1
        have h2 := (abs_le.mp hlam_diff).2
        have hsum_half : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) =
            (1 / ((k : ℝ) + 1) : ℝ) := by
          have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hk_ne]
          norm_num
        change H x (gradient u (x - y)) ≤ -lam * uSeq k x + 1 / ((k : ℝ) + 1)
        linarith
      have hint_mem : (∫ y, gradient u (x - y) ∂μ) ∈ S :=
        hS_conv.integral_mem hS_closed hS_ae hgrad_int_μ
      have hint_eq : (∫ y, gradient u (x - y) ∂μ) = gradient (uSeq k) x := by
        rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top,
          gradient_mollify_eq_integral_sub hu hρ_cd hρ_supp x]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hρ_nn y)]
      rw [hint_eq] at hint_mem
      have hbound_mem : H x (gradient (uSeq k) x) ≤ bound := hint_mem
      change lam * uSeq k x + H x (gradient (uSeq k) x) - 1 / ((k : ℝ) + 1) ≤ 0
      linarith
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

/-! ### Quasiconvex Barron–Jensen theorem for solutions (Theorem 2.34 generalized) -/

/-- **Quasiconvex Barron–Jensen theorem for solutions** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Exercise `exe: BJ for quasiconvex H`, `chapter2-HJ.tex`, lines
1354–1357, generalizing Theorem 2.34 at lines 1220–1272):
For `λ ∈ ℝ` and a Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` that is bounded and uniformly continuous on
`ℝⁿ × B(0, R)` for every `R > 0` and level-set quasiconvex in `p`
(`QuasiconvexOn ℝ Set.univ (H x)`), a `K`-Lipschitz function `u : ℝⁿ → ℝ` is a static viscosity
solution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if `λ u(x) + H(x, p) = 0` for every
`x ∈ ℝⁿ` and every `p ∈ D⁻u(x)`. -/
theorem isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_quasiconvex {n : ℕ} {K : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_qconv : ∀ x, QuasiconvexOn ℝ Set.univ (H x))
    (hu : LipschitzWith K u) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u ↔
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ p ∈ AnalysisBase.Convex.frechetSubdiff u x,
        lam * u x + H x p = 0 := by
  constructor
  · intro hu_sol x p hp
    have hge : 0 ≤ lam * u x + H x p := hu_sol.2.nonneg trivial hp
    let v : E n → ℝ := -u
    have hv_lip : LipschitzWith K v := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      simpa [v, Real.dist_eq, abs_sub_comm] using lipschitzWith_iff_dist_le_mul.mp hu a b
    let H' : E n → E n → ℝ := fun y q => lam * u y + H y (-q)
    obtain ⟨M₀, hM₀⟩ := bound_lam_mul_of_solution hH_bdd hu hu_sol
    have hH'_bdd : ∀ R > 0, ∃ M, ∀ y q, ‖q‖ < R → |H' y q| ≤ M := by
      intro R hR
      obtain ⟨MR, hMR⟩ := hH_bdd R hR
      refine ⟨M₀ + MR, fun y q hq => ?_⟩
      have hq' : ‖-q‖ < R := by simpa using hq
      calc
        |H' y q| = |lam * u y + H y (-q)| := rfl
        _ ≤ |lam * u y| + |H y (-q)| := abs_add_le _ _
        _ ≤ M₀ + MR := add_le_add (hM₀ y) (hMR y (-q) hq')
    have hH'_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H')
        (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
      intro R hR
      have h1 : UniformContinuousOn (fun q : E n × E n => lam * u q.1)
          (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
        have huc_u : UniformContinuous (fun y : E n => lam * u y) := by
          have h := (uniformContinuous_const_smul (M := ℝ) (X := ℝ) lam).comp hu.uniformContinuous
          have heq : ((fun x : ℝ => lam • x) ∘ u) = fun y : E n => lam * u y := by
            ext y; simp [smul_eq_mul]
          rwa [heq] at h
        exact (huc_u.comp uniformContinuous_fst).uniformContinuousOn
      have h2 : UniformContinuousOn (fun q : E n × E n => H q.1 (-q.2))
          (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
        have hneg : UniformContinuous (fun q : E n × E n => (q.1, -q.2)) :=
          uniformContinuous_fst.prodMk uniformContinuous_snd.neg
        refine (hH_uc R hR).comp hneg.uniformContinuousOn fun q hq => ?_
        refine ⟨trivial, ?_⟩
        simpa [mem_ball_zero_iff] using hq.2
      rw [uniformContinuousOn_iff_restrict] at h1 h2 ⊢
      exact uniformContinuous_add.comp (h1.prodMk h2)
    have hH'_qconv : ∀ y, QuasiconvexOn ℝ Set.univ (H' y) := fun y =>
      quasiconvexOn_const_add_neg (lam * u y) (hH_qconv y)
    have hv_ae : ∀ᵐ y ∂volume, (0 : ℝ) * v y + H' y (gradient v y) ≤ 0 := by
      filter_upwards [hu.ae_differentiableAt] with y hy
      have heq : lam * u y + H y (gradient u y) = 0 :=
        staticViscositySolution_eq_zero_of_differentiableAt hu_sol trivial hy
      have hgv : gradient v y = -gradient u y := by
        have hfd : fderiv ℝ v y = -fderiv ℝ u y := fderiv_neg
        simp [gradient, hfd]
      simp only [zero_mul, zero_add, H', hgv, neg_neg]
      exact heq.le
    have hv_sub : IsStaticViscositySubsolution Set.univ (fun y r q => (0 : ℝ) * r + H' y q) v :=
      (isStaticViscositySubsolution_iff_ae_of_quasiconvex hH'_bdd hH'_uc hH'_qconv hv_lip).mpr hv_ae
    have hneg_p : -p ∈ AnalysisBase.Convex.frechetSuperdiff v x :=
      (frechetSubdiff_neg_iff u x p).mpr hp
    have hle : (0 : ℝ) * v x + H' x (-p) ≤ 0 := hv_sub.le_zero trivial hneg_p
    simp only [zero_mul, zero_add, H', neg_neg] at hle
    exact le_antisymm hle hge
  · intro hsub
    refine ⟨?_, fun x _ p hp => (hsub x p (by rwa [frechetSubdiffWithin_univ] at hp)).ge⟩
    refine (isStaticViscositySubsolution_iff_ae_of_quasiconvex hH_bdd hH_uc hH_qconv hu).mpr ?_
    filter_upwards [hu.ae_differentiableAt] with x hx
    have hmem : gradient u x ∈ AnalysisBase.Convex.frechetSubdiff u x := by
      rw [(AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hx).2]
      exact Set.mem_singleton _
    exact (hsub x (gradient u x) hmem).le

end PDEBase.HamiltonJacobi

end
