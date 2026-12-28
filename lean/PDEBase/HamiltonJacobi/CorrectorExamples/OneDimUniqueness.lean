/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Sobolev.IntervalWeakDerivative
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.CorrectorExamples.OneDimLift
import PDEBase.HamiltonJacobi.CorrectorExamples.NonuniquenessExamples

/-!
# Proposition 4.44 and Example 5.9

Third part of `PDEBase.HamiltonJacobi.CorrectorExamples`: the uniqueness part of Proposition 4.44
in one dimension and Example 5.9.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains AnalysisBase.Sobolev
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi
open OneDim

/-! ### Item 4: Proposition 4.44, uniqueness part (`chapter-periodic.tex`, lines 2875–2918) -/

private lemma lineDeriv_one_eq_deriv_of_diff {v : ℝ → ℝ} {t : ℝ}
    (ht : DifferentiableAt ℝ v t) : lineDeriv ℝ v t 1 = deriv v t := by
  rw [ht.lineDeriv_eq_fderiv, ht.hasDerivAt.hasFDerivAt.fderiv]
  simp

private lemma lipschitz_integral_deriv_eq_sub {K : ℝ≥0} {v : ℝ → ℝ}
    (hv : LipschitzWith K v) (a b : ℝ) :
    ∫ x in a..b, deriv v x = v b - v a := by
  have hle_case : ∀ x y : ℝ, x < y → v y - v x = ∫ t in x..y, deriv v t := by
    intro x y hxy
    have hae : ∀ᵐ t ∂volume, DifferentiableAt ℝ v t := hv.ae_differentiableAt
    have hderiv_loc : LocallyIntegrable (deriv v) volume := by
      refine (hv.locallyIntegrable_lineDeriv (1 : ℝ)).congr ?_
      filter_upwards [hae] with t ht
      exact lineDeriv_one_eq_deriv_of_diff ht
    have hu_memLp : MemLp v 1 (volume.restrict (Set.Ioo x y)) :=
      memLp_one_iff_integrable.mpr (hv.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    have hg_memLp : MemLp (deriv v) 1 (volume.restrict (Set.Ioo x y)) :=
      memLp_one_iff_integrable.mpr
        ((hderiv_loc.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
    have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo x y →
        ∫ t in x..y, v t * deriv φ t = -∫ t in x..y, deriv v t * φ t := by
      intro φ hφ hcs hsupp
      obtain ⟨D, hφ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hφ one_ne_zero
      have hibp := hv.integral_lineDeriv_mul_eq (μ := volume) hφ_lip hcs (1 : ℝ)
      have h1 : ∫ t, lineDeriv ℝ v t 1 * φ t = ∫ t, deriv v t * φ t := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with t ht
        rw [lineDeriv_one_eq_deriv_of_diff ht]
      have h2 : ∫ t, lineDeriv ℝ φ t (-1) * v t = -∫ t, v t * deriv φ t := by
        have hφ_d : ∀ t, DifferentiableAt ℝ φ t :=
          fun t => (hφ.differentiable one_ne_zero).differentiableAt
        calc ∫ t, lineDeriv ℝ φ t (-1) * v t
            = ∫ t, -(v t * deriv φ t) := by
              refine integral_congr_ae (ae_of_all volume fun t => ?_)
              dsimp only
              rw [(hφ_d t).lineDeriv_eq_fderiv, (hφ_d t).hasDerivAt.hasFDerivAt.fderiv]
              simp [mul_comm]
          _ = -∫ t, v t * deriv φ t := integral_neg _
      have hglobal : ∫ t, v t * deriv φ t = -∫ t, deriv v t * φ t := by linarith
      have hset1 : ∫ t in x..y, v t * deriv φ t = ∫ t, v t * deriv φ t := by
        rw [intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have h0 : deriv φ t = 0 := by
          have : t ∉ tsupport (deriv φ) := fun hmem =>
            ht (hsupp (tsupport_deriv_subset hmem))
          exact image_eq_zero_of_notMem_tsupport this
        simp [h0]
      have hset2 : ∫ t in x..y, deriv v t * φ t = ∫ t, deriv v t * φ t := by
        rw [intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hmem => ht (hsupp hmem)
        simp [h0]
      rw [hset1, hset2, hglobal]
    have hrep := (interval_sobolev_continuous_representative hxy le_rfl hu_memLp hg_memLp hweak).2
      v hv.continuous.continuousOn EventuallyEq.rfl
    exact hrep y (right_mem_Icc.mpr hxy.le) x (left_mem_Icc.mpr hxy.le)
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (hle_case a b hab).symm
  · simp
  · rw [intervalIntegral.integral_symm, ← hle_case b a hba]; ring

private lemma cell_1d_deriv_eq_of_ge_mean_nonneg {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V 1) (_hV_nn : ∀ y, 0 ≤ V y)
    {p : ℝ} (_hp : (∫ y in (0 : ℝ)..1, V y) ≤ p)
    {K : NNReal} {v : ℝ → ℝ}
    (hv_lip : LipschitzWith K v) (hv_per : Function.Periodic v 1)
    (hv_sol : IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q =>
        |p + q 0| - V (y 0) - (p - ∫ x in (0 : ℝ)..1, V x))
      (fun y : EuclideanSpace ℝ (Fin 1) => v (y 0))) :
    ContDiff ℝ 1 v ∧ ∀ y : ℝ, deriv v y = V y - ∫ x in (0 : ℝ)..1, V x := by
  let meanV := ∫ x in (0 : ℝ)..1, V x
  have hae_diff : ∀ᵐ y ∂volume, DifferentiableAt ℝ v y := hv_lip.ae_differentiableAt
  have hae_pde : ∀ᵐ y ∂volume, |p + deriv v y| = p - meanV + V y := by
    filter_upwards [hae_diff] with y hy
    let x : E1 := y • e0
    have hx0 : x 0 = y := by simp [x, e0]
    have hd : HasDerivAt v (deriv v (x 0)) (x 0) := by rw [hx0]; exact hy.hasDerivAt
    have ⟨hdiff, hgrad⟩ := hasDerivAt_lift1D hd
    have heq := staticViscositySolution_eq_zero_of_differentiableAt hv_sol trivial hdiff
    dsimp only [lift1D] at hgrad heq
    rw [hgrad, hx0] at heq
    dsimp [meanV]
    linarith
  have hderiv_loc : LocallyIntegrable (deriv v) volume := by
    refine (hv_lip.locallyIntegrable_lineDeriv (1 : ℝ)).congr ?_
    filter_upwards [hae_diff] with t ht
    exact lineDeriv_one_eq_deriv_of_diff ht
  have hderiv_int_Ioc : IntegrableOn (deriv v) (Set.Ioc 0 1) volume :=
    (hderiv_loc.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hderiv_int : IntervalIntegrable (deriv v) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hderiv_int_Ioc
  have hint_deriv : ∫ y in (0 : ℝ)..1, deriv v y = 0 := by
    rw [lipschitz_integral_deriv_eq_sub hv_lip 0 1]
    have h01 : v 1 = v 0 := by simpa using hv_per 0
    linarith
  have hint_abs : ∫ y in (0 : ℝ)..1, |p + deriv v y| = p := by
    have hcongr : ∫ y in (0 : ℝ)..1, |p + deriv v y| = ∫ y in (0 : ℝ)..1, (p - meanV + V y) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_pde] with y hy _
      exact hy
    rw [hcongr,
      intervalIntegral.integral_add intervalIntegrable_const (hV_cont.intervalIntegrable 0 1)]
    simp [meanV]
  have hint_lin : ∫ y in (0 : ℝ)..1, (p + deriv v y) = p := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hderiv_int, hint_deriv]
    simp
  have hdiff_int : IntegrableOn (fun y => |p + deriv v y| - (p + deriv v y))
      (Set.Ioc 0 1) volume := by
    have h1 : IntegrableOn (fun y => p + deriv v y) (Set.Ioc 0 1) volume :=
      (integrableOn_const (hs := by simp)).add hderiv_int_Ioc
    exact h1.norm.sub h1
  have hdiff_zero : ∫ y in Set.Ioc (0 : ℝ) 1, (|p + deriv v y| - (p + deriv v y)) = 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : IntervalIntegrable (fun y => p + deriv v y) volume 0 1 :=
      intervalIntegrable_const.add hderiv_int
    rw [intervalIntegral.integral_sub h1.abs h1, hint_abs, hint_lin, sub_self]
  have hae_nonneg_Ioc : ∀ᵐ y ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 ≤ p + deriv v y := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun y => sub_nonneg.mpr (le_abs_self _)) hdiff_int).mp hdiff_zero
    filter_upwards [h0] with y hy
    simp only [Pi.zero_apply] at hy
    have heq : |p + deriv v y| = p + deriv v y := by linarith
    have := abs_nonneg (p + deriv v y)
    linarith
  have hae_eq_Ioc : ∀ᵐ y ∂volume.restrict (Set.Ioc (0 : ℝ) 1), deriv v y = V y - meanV := by
    filter_upwards [ae_restrict_of_ae hae_pde, hae_nonneg_Ioc] with y hy hnn
    rw [abs_of_nonneg hnn] at hy
    linarith
  have hae_eq_all : ∀ᵐ y ∂volume, deriv v y = V y - meanV := by
    have hper_deriv : ∀ k : ℤ, ∀ y : ℝ, deriv v (y + k) = deriv v y := fun k y => by
      have hfun : (fun z => v (z + k)) = v := funext fun z => by
        simpa [mul_one] using hv_per.int_mul k z
      have hcomp : deriv (fun z => v (z + k)) y = deriv v (y + k) :=
        deriv_comp_add_const v (k : ℝ) y
      rw [← hcomp, hfun]
    have hcover :
        (Set.univ : Set ℝ) = ⋃ k : ℤ, (fun y : ℝ => y + (k : ℝ)) '' Set.Ioc (0 : ℝ) 1 := by
      ext y; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
      let k : ℤ := ⌈y⌉ - 1
      refine ⟨k, y - k, ⟨?_, ?_⟩, by ring⟩
      · have : (y : ℝ) ≤ (⌈y⌉ : ℝ) := Int.le_ceil y
        have : (⌈y⌉ : ℝ) - 1 < y := by
          have := Int.ceil_lt_add_one y; linarith
        dsimp [k]; push_cast; linarith
      · have : (y : ℝ) ≤ (⌈y⌉ : ℝ) := Int.le_ceil y
        dsimp [k]; push_cast; linarith
    rw [← Measure.restrict_univ (μ := volume), hcover, ae_restrict_iUnion_iff]
    intro k
    have h1 : ∀ᵐ y ∂volume, y ∈ Set.Ioc (0 : ℝ) 1 → deriv v y = V y - meanV :=
      (ae_restrict_iff' measurableSet_Ioc).mp hae_eq_Ioc
    have h2 : ∀ᵐ y ∂volume, y - (k : ℝ) ∈ Set.Ioc (0 : ℝ) 1 →
        deriv v (y - (k : ℝ)) = V (y - (k : ℝ)) - meanV := by
      have hmp' : MeasurePreserving (fun y : ℝ => y - (k : ℝ)) volume volume := by
        simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-(k : ℝ))
      exact hmp'.quasiMeasurePreserving.ae h1
    have himg_eq : (fun y : ℝ => y + (k : ℝ)) '' Set.Ioc (0 : ℝ) 1 =
        Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy1, hy2⟩; exact ⟨y - k, ⟨by linarith, by linarith⟩, by ring⟩
    rw [himg_eq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h2] with y hy hmem
    have hz : y - (k : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hyk : y = (y - (k : ℝ)) + (k : ℝ) := by ring
    rw [hyk, hper_deriv k (y - (k : ℝ)),
      show V (y - (k : ℝ) + k) = V (y - (k : ℝ)) by simpa [mul_one] using hV_per.int_mul k (y - k)]
    exact hy hz
  have hv_eq : ∀ y : ℝ, v y = v 0 + ∫ x in (0 : ℝ)..y, (V x - meanV) := fun y => by
    have hftc := lipschitz_integral_deriv_eq_sub hv_lip 0 y
    have hcongr : ∫ x in (0 : ℝ)..y, deriv v x = ∫ x in (0 : ℝ)..y, (V x - meanV) :=
      intervalIntegral.integral_congr_ae (by filter_upwards [hae_eq_all] with x hx _; exact hx)
    linarith
  have hv_hd : ∀ y : ℝ, HasDerivAt v (V y - meanV) y := fun y => by
    have hVc : Continuous (fun x => V x - meanV) := hV_cont.sub continuous_const
    have hprim : HasDerivAt (fun z => v 0 + ∫ x in (0 : ℝ)..z, (V x - meanV)) (V y - meanV) y := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hVc.intervalIntegrable 0 y)
        (hVc.stronglyMeasurableAtFilter volume (𝓝 y))
        hVc.continuousAt
      exact h1.const_add (v 0)
    exact hprim.congr_of_eventuallyEq (Eventually.of_forall hv_eq)
  have hv_cd : ContDiff ℝ 1 v := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hv_hd y).differentiableAt, ?_⟩
    have : deriv v = fun y => V y - meanV := funext fun y => (hv_hd y).deriv
    rw [this]
    exact hV_cont.sub continuous_const
  exact ⟨hv_cd, fun y => (hv_hd y).deriv⟩

/-- **Proposition 4.44, uniqueness part (derivative characterization)** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-periodic.tex`, lines 2875–2918):
for continuous `1`-periodic `V ≥ 0` with mean `⟨V⟩ = ∫_0^1 V` and `|p| ≥ ⟨V⟩`, every Lipschitz
`1`-periodic viscosity solution `v` of `|p + v'| - V = |p| - ⟨V⟩` is `C¹` on `ℝ` with
`v'(y) = ±(V(y) - ⟨V⟩)` everywhere (with the sign of `p`). -/
theorem cell_1d_deriv_eq_of_ge_mean {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y)
    {p : ℝ} (hp : (∫ y in (0 : ℝ)..1, V y) ≤ |p|)
    {K : NNReal} {v : ℝ → ℝ}
    (hv_lip : LipschitzWith K v) (hv_per : Function.Periodic v 1)
    (hv_sol : IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q =>
        |p + q 0| - V (y 0) - (|p| - ∫ x in (0 : ℝ)..1, V x))
      (fun y : EuclideanSpace ℝ (Fin 1) => v (y 0))) :
    ContDiff ℝ 1 v ∧
      ∀ y : ℝ, deriv v y =
        if 0 ≤ p then V y - ∫ x in (0 : ℝ)..1, V x else -(V y - ∫ x in (0 : ℝ)..1, V x) := by
  by_cases hp0 : 0 ≤ p
  · rw [abs_of_nonneg hp0] at hp hv_sol
    have ⟨hcd, hd⟩ := cell_1d_deriv_eq_of_ge_mean_nonneg hV_cont hV_per hV_nn hp
      hv_lip hv_per hv_sol
    exact ⟨hcd, fun y => by simp only [hp0, ↓reduceIte]; exact hd y⟩
  · have hp_neg : p < 0 := not_le.mp hp0
    rw [abs_of_neg hp_neg] at hp hv_sol
    let w : ℝ → ℝ := fun y => v (-y)
    let Vrev : ℝ → ℝ := fun y => V (-y)
    have hVrev_cont : Continuous Vrev := hV_cont.comp continuous_neg
    have hVrev_per : Function.Periodic Vrev 1 := fun y => by
      dsimp [Vrev]
      have h1 : -(y + 1) + 1 = -y := by ring
      have hp1 := hV_per (-(y + 1))
      rw [h1] at hp1
      exact hp1.symm
    have hVrev_nn : ∀ y, 0 ≤ Vrev y := fun y => hV_nn (-y)
    have hmean_eq : ∫ x in (0 : ℝ)..1, Vrev x = ∫ x in (0 : ℝ)..1, V x := by
      have h1 : ∫ x in (0 : ℝ)..1, V (-x) = ∫ x in (-1 : ℝ)..0, V x := by
        simp
      have h2 : ∫ x in (-1 : ℝ)..0, V x = ∫ x in (0 : ℝ)..1, V x := by
        have htr := intervalIntegral.integral_comp_add_right V (1 : ℝ) (a := (-1 : ℝ)) (b := 0)
        have hper_eq : (fun x => V (x + 1)) = V := funext hV_per
        rw [hper_eq] at htr
        simpa using htr
      exact h1.trans h2
    have hw_lip : LipschitzWith K w := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [w, Real.dist_eq, abs_sub_comm] using hv_lip.dist_le_mul (-x) (-y)
    have hw_per : Function.Periodic w 1 := fun y => by
      dsimp [w]
      have h1 : -(y + 1) + 1 = -y := by ring
      have hp1 := hv_per (-(y + 1))
      rw [h1] at hp1
      exact hp1.symm
    have hneg0 : Tendsto (Neg.neg : E1 → E1) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : E1)
    have hw_sol : IsStaticViscositySolution Set.univ
        (fun (y : E1) _ q => |-p + q 0| - Vrev (y 0) - (-p - ∫ x in (0 : ℝ)..1, Vrev x))
        (fun y : E1 => w (y 0)) := by
      have hsup : ∀ x q, q ∈ AnalysisBase.Convex.frechetSuperdiff (fun y : E1 => w (y 0)) x →
          -q ∈ AnalysisBase.Convex.frechetSuperdiff (fun y : E1 => v (y 0)) (-x) := by
        intro x q hq
        rw [AnalysisBase.Convex.mem_frechetSuperdiff] at hq ⊢
        intro ε hε
        filter_upwards [hneg0.eventually (hq ε hε)] with z hz
        have h3 : inner ℝ q (-z) = inner ℝ (-q) z := by rw [inner_neg_right, inner_neg_left]
        have h4 : ‖-z‖ = ‖z‖ := norm_neg z
        dsimp only [w] at hz
        simp only [PiLp.add_apply, PiLp.neg_apply, neg_add, neg_neg, h3, h4] at hz ⊢
        exact hz
      have hsub : ∀ x q, q ∈ AnalysisBase.Convex.frechetSubdiff (fun y : E1 => w (y 0)) x →
          -q ∈ AnalysisBase.Convex.frechetSubdiff (fun y : E1 => v (y 0)) (-x) := by
        intro x q hq
        rw [AnalysisBase.Convex.mem_frechetSubdiff] at hq ⊢
        intro ε hε
        filter_upwards [hneg0.eventually (hq ε hε)] with z hz
        have h3 : inner ℝ q (-z) = inner ℝ (-q) z := by rw [inner_neg_right, inner_neg_left]
        have h4 : ‖-z‖ = ‖z‖ := norm_neg z
        dsimp only [w] at hz
        simp only [PiLp.add_apply, PiLp.neg_apply, neg_add, neg_neg, h3, h4] at hz ⊢
        exact hz
      rw [isStaticViscositySolution_iff_of_isOpen isOpen_univ]
      refine ⟨fun x _ q hq => ?_, fun x _ q hq => ?_⟩
      · have h := hv_sol.1.le_zero trivial (hsup x q hq)
        have habs : |-p + q 0| = |p + (-q) 0| := by
          simp only [PiLp.neg_apply]
          rw [show -p + q 0 = -(p + -q 0) by ring, abs_neg]
        dsimp only at h ⊢
        rw [hmean_eq, habs]
        simpa [Vrev] using h
      · have h := hv_sol.2.nonneg trivial (hsub x q hq)
        have habs : |-p + q 0| = |p + (-q) 0| := by
          simp only [PiLp.neg_apply]
          rw [show -p + q 0 = -(p + -q 0) by ring, abs_neg]
        dsimp only at h ⊢
        rw [hmean_eq, habs]
        simpa [Vrev] using h
    have ⟨hw_cd, hw_deriv⟩ := cell_1d_deriv_eq_of_ge_mean_nonneg hVrev_cont hVrev_per hVrev_nn
      (by rwa [hmean_eq]) hw_lip hw_per hw_sol
    have hv_eq_w : v = fun y => w (-y) := funext fun y => by simp [w]
    have hv_cd : ContDiff ℝ 1 v := by
      rw [hv_eq_w]; exact hw_cd.comp contDiff_neg
    refine ⟨hv_cd, fun y => ?_⟩
    simp only [hp0, ↓reduceIte]
    have hd : HasDerivAt v (-deriv w (-y)) y := by
      have h1 := ((hw_cd.differentiable one_ne_zero (-y)).hasDerivAt).comp y (hasDerivAt_neg y)
      have h2 : HasDerivAt (fun z => w (-z)) (-deriv w (-y)) y := by
        simpa [Function.comp_def] using h1
      rwa [← hv_eq_w] at h2
    rw [hd.deriv, hw_deriv (-y), hmean_eq]
    simp [Vrev]

/-- **Proposition 4.44, uniqueness up to additive constants** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter-periodic.tex`, lines 2875–2918):
for continuous `1`-periodic `V ≥ 0` and `|p| ≥ ∫_0^1 V`, any two Lipschitz `1`-periodic viscosity
solutions of `|p + v'| - V = |p| - ∫_0^1 V` differ by a constant. -/
theorem cell_1d_unique_up_to_const_of_ge_mean {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y)
    {p : ℝ} (hp : (∫ y in (0 : ℝ)..1, V y) ≤ |p|)
    {K₁ K₂ : NNReal} {v₁ v₂ : ℝ → ℝ}
    (hv₁_lip : LipschitzWith K₁ v₁) (hv₁_per : Function.Periodic v₁ 1)
    (hv₁_sol : IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q =>
        |p + q 0| - V (y 0) - (|p| - ∫ x in (0 : ℝ)..1, V x))
      (fun y : EuclideanSpace ℝ (Fin 1) => v₁ (y 0)))
    (hv₂_lip : LipschitzWith K₂ v₂) (hv₂_per : Function.Periodic v₂ 1)
    (hv₂_sol : IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q =>
        |p + q 0| - V (y 0) - (|p| - ∫ x in (0 : ℝ)..1, V x))
      (fun y : EuclideanSpace ℝ (Fin 1) => v₂ (y 0))) :
    ∃ c : ℝ, ∀ y : ℝ, v₁ y - v₂ y = c := by
  have ⟨hcd₁, hd₁⟩ := cell_1d_deriv_eq_of_ge_mean hV_cont hV_per hV_nn hp hv₁_lip hv₁_per hv₁_sol
  have ⟨hcd₂, hd₂⟩ := cell_1d_deriv_eq_of_ge_mean hV_cont hV_per hV_nn hp hv₂_lip hv₂_per hv₂_sol
  have hdiff : ∀ y : ℝ, HasDerivAt (fun z => v₁ z - v₂ z) 0 y := fun y => by
    have h := (hcd₁.differentiable one_ne_zero y).hasDerivAt.sub
      (hcd₂.differentiable one_ne_zero y).hasDerivAt
    rw [hd₁ y, hd₂ y, sub_self] at h
    exact h
  refine ⟨v₁ 0 - v₂ 0, fun y => ?_⟩
  exact is_const_of_deriv_eq_zero (fun z => (hdiff z).differentiableAt)
    (fun z => (hdiff z).deriv) y 0

/-- **Proposition 4.44, explicit primitive solution** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter-periodic.tex`, lines 2875–2918):
for continuous `1`-periodic `V ≥ 0` with mean `⟨V⟩ = ∫_0^1 V` and `|p| ≥ ⟨V⟩`, the primitive
`v₀(y) = ∫_0^y ±(V - ⟨V⟩)` (with the sign of `p`) is `C¹`, `1`-periodic, and a classical and
static viscosity solution of `|p + v'| - V = |p| - ⟨V⟩`. -/
theorem cell_1d_primitive_isSolution_of_ge_mean {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y)
    {p : ℝ} (hp : (∫ y in (0 : ℝ)..1, V y) ≤ |p|) :
    let meanV := ∫ x in (0 : ℝ)..1, V x
    let v₀ : ℝ → ℝ := fun y =>
      ∫ x in (0 : ℝ)..y, (if 0 ≤ p then V x - meanV else -(V x - meanV))
    ContDiff ℝ 1 v₀ ∧ Function.Periodic v₀ 1 ∧
      (∀ y : ℝ, |p + deriv v₀ y| - V y = |p| - meanV) ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |p + q 0| - V (y 0) - (|p| - meanV))
        (fun y : EuclideanSpace ℝ (Fin 1) => v₀ (y 0)) := by
  dsimp only
  let meanV := ∫ x in (0 : ℝ)..1, V x
  let g : ℝ → ℝ := fun x => if 0 ≤ p then V x - meanV else -(V x - meanV)
  have hg_cont : Continuous g := by
    by_cases hp0 : 0 ≤ p
    · have : g = fun x => V x - meanV := funext fun x => by simp only [g, hp0, ↓reduceIte]
      rw [this]; exact hV_cont.sub continuous_const
    · have : g = fun x => -(V x - meanV) := funext fun x => by simp only [g, hp0, ↓reduceIte]
      rw [this]; exact (hV_cont.sub continuous_const).neg
  have hg_per : Function.Periodic g 1 := fun x => by
    dsimp [g]; split_ifs <;> simp [hV_per x]
  have hg_hd : ∀ y : ℝ, HasDerivAt (fun z => ∫ x in (0 : ℝ)..z, g x) (g y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 y)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hg_cont.continuousAt
  have hv₀_cd : ContDiff ℝ 1 (fun z => ∫ x in (0 : ℝ)..z, g x) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hg_hd y).differentiableAt, ?_⟩
    have : deriv (fun z => ∫ x in (0 : ℝ)..z, g x) = g := funext fun y => (hg_hd y).deriv
    rw [this]; exact hg_cont
  have hg_int1 : ∫ x in (0 : ℝ)..1, g x = 0 := by
    by_cases hp0 : 0 ≤ p
    · have : g = fun x => V x - meanV := funext fun x => by simp only [g, hp0, ↓reduceIte]
      rw [this, intervalIntegral.integral_sub (hV_cont.intervalIntegrable 0 1)
        intervalIntegrable_const]
      simp [meanV]
    · have : g = fun x => -(V x - meanV) := funext fun x => by simp only [g, hp0, ↓reduceIte]
      rw [this, intervalIntegral.integral_neg,
        intervalIntegral.integral_sub (hV_cont.intervalIntegrable 0 1) intervalIntegrable_const]
      simp [meanV]
  have hv₀_per : Function.Periodic (fun z => ∫ x in (0 : ℝ)..z, g x) 1 := fun y => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 1)
      (hg_cont.intervalIntegrable (μ := volume) 1 (y + 1))
    have htr : ∫ x in (1 : ℝ)..(y + 1), g x = ∫ x in (0 : ℝ)..y, g x := by
      have h1 := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := (0 : ℝ)) (b := y)
      have h2 : (fun x => g (x + 1)) = g := funext hg_per
      rw [h2] at h1
      simpa using h1.symm
    dsimp only
    rw [← hadd, hg_int1, zero_add, htr]
  have hv₀_pde : ∀ y : ℝ, |p + deriv (fun z => ∫ x in (0 : ℝ)..z, g x) y| - V y = |p| - meanV := by
    intro y
    rw [(hg_hd y).deriv]
    dsimp [g]
    by_cases hp0 : 0 ≤ p
    · simp only [hp0, ↓reduceIte]
      rw [abs_of_nonneg hp0] at hp ⊢
      have hnn : 0 ≤ p + (V y - meanV) := by linarith [hV_nn y]
      rw [abs_of_nonneg hnn]; ring
    · have hp_neg : p < 0 := not_le.mp hp0
      simp only [hp0, ↓reduceIte]
      rw [abs_of_neg hp_neg] at hp ⊢
      have hnp : p + -(V y - meanV) ≤ 0 := by linarith [hV_nn y]
      rw [abs_of_nonpos hnp]; ring
  have hv₀_sol := isStaticViscositySolution_lift1D_of_contDiff
    (F := fun y _ q => |p + q| - V y - (|p| - meanV)) hv₀_cd
    (fun y => by rw [hv₀_pde y, sub_self])
  exact ⟨hv₀_cd, hv₀_per, hv₀_pde, hv₀_sol⟩

/-! ### Item 5: Example 5.9 (`chapter-almostperiodic.tex`, lines 308–319) -/

/-- **Example 5.9** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-almostperiodic.tex`, lines 308–319):
for any continuous `H : ℝⁿ → ℝ` and every `q ∈ ℝⁿ`, the linear function `v_q(y) = ⟪q, y⟫` is
`C¹`, a classical and static viscosity solution of `H(Dv) = H(q)` on `ℝⁿ`, and is bounded on `ℝⁿ`
if and only if `q = 0`. -/
theorem example_almostperiodic_linear_correctors {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (_hH : Continuous H)
    (q : EuclideanSpace ℝ (Fin n)) :
    let vq : EuclideanSpace ℝ (Fin n) → ℝ := fun y => inner ℝ q y
    ContDiff ℝ 1 vq ∧
      (∀ y, gradient vq y = q) ∧
      (∀ y, H (gradient vq y) = H q) ∧
      IsStaticViscositySolution Set.univ (fun _ _ p => H p - H q) vq ∧
      (Bornology.IsBounded (Set.range vq) ↔ q = 0) := by
  dsimp only
  have hcd : ContDiff ℝ 1 (fun y => inner ℝ q y) := (innerSL ℝ q).contDiff
  have hgrad : ∀ y, gradient (fun y => inner ℝ q y) y = q := fun y => by
    unfold gradient
    have hfd : HasFDerivAt (fun y => inner ℝ q y) (innerSL ℝ q) y := (innerSL ℝ q).hasFDerivAt
    rw [hfd.fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply q
  have hpde : ∀ y, H (gradient (fun y => inner ℝ q y) y) = H q := fun y => by rw [hgrad y]
  have hsol : IsStaticViscositySolution Set.univ (fun _ _ p => H p - H q)
      (fun y => inner ℝ q y) :=
    isStaticViscositySolution_of_contDiffOn isOpen_univ hcd.contDiffOn fun y _ => by
      rw [hgrad y, sub_self]
  have hbdd : Bornology.IsBounded (Set.range (fun y => inner ℝ q y)) ↔ q = 0 := by
    constructor
    · intro hb
      obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : ℝ)
      by_contra hq0
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      let y : EuclideanSpace ℝ (Fin n) := ((|M| + 1) / ‖q‖ ^ 2) • q
      have hmem : inner ℝ q y ∈ Metric.closedBall (0 : ℝ) M := hM ⟨y, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      have hval : inner ℝ q y = |M| + 1 := by
        dsimp [y]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hq_pos.ne']
      rw [hval, abs_of_pos (by positivity)] at hmem
      linarith [le_abs_self M]
    · rintro rfl
      have : Set.range (fun y : EuclideanSpace ℝ (Fin n) =>
          inner ℝ (0 : EuclideanSpace ℝ (Fin n)) y) ⊆ {(0 : ℝ)} := by
        rintro _ ⟨y, rfl⟩; simp
      exact (Bornology.isBounded_singleton (x := (0 : ℝ))).subset this
  exact ⟨hcd, hgrad, hpde, hsol, hbdd⟩

end PDEBase.HamiltonJacobi
