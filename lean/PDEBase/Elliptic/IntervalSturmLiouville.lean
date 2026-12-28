/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.IntervalWeakDerivative
import AnalysisBase.Sobolev.IntervalCalculus
import PDEBase.Elliptic.IntervalSturmLiouvilleWeak

/-!
# One-Dimensional Sturm–Liouville and Neumann Boundary Value Problems on `(0, 1)`

This module formalizes the one-dimensional Sturm–Liouville Dirichlet problem and the homogeneous
and inhomogeneous Neumann boundary value problems on `I = (0, 1)`, following Haim Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Section 8.4
(printed pp. 223–226):

* `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_weak_solution` (Section 8.4, Example 2,
  printed pp. 223–224): existence, uniqueness, and energy minimization in `H₀¹(0, 1)` for
  `-(p u')' + q u = f`, `u(0) = u(1) = 0`, with `p ∈ C¹`, `p ≥ α > 0`, `q` continuous with `q ≥ 0`,
  and `f ∈ L²(0, 1)`.
* `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_h2_regularity` (Section 8.4, Example 2,
  printed p. 224): `p u' ∈ H¹(0, 1)` and `u ∈ H²(0, 1)` (`u' ∈ C([0, 1])`) for weak solutions.
* `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_classical_regularity` (Section 8.4,
  Example 2, printed p. 224): classical `C²` existence, weak compatibility, and uniqueness for
  continuous `f`.
* `PDEBase.Elliptic.interval_neumann_homogeneous_solution` (Proposition 8.17, printed p. 225):
  weak formulation on `H¹(0, 1)`, energy minimization, `H²(0, 1)` regularity, endpoint conditions
  `u'(0) = u'(1) = 0` on the continuous representative `u'`, and uniqueness for `-u'' + u = f`.
* `PDEBase.Elliptic.interval_neumann_inhomogeneous_solution` (Proposition 8.18, printed p. 226):
  the inhomogeneous Neumann problem `-u'' + u = f`, `u'(0) = α`, `u'(1) = β` for `f ∈ L²(0, 1)`.
* `PDEBase.Elliptic.interval_neumann_classical_regularity` (Propositions 8.17–8.18, printed
  pp. 225–226): classical `C²` existence, weak compatibility, and uniqueness for continuous `f`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace AnalysisBase.Sobolev
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.Elliptic

/-! ### 1. Sturm–Liouville Problem with Dirichlet Boundary Conditions -/

/-- **Sturm–Liouville Dirichlet Weak Solution** (Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Section 8.4, Example 2, printed pp. 223–224, equations (18)–(19);
`Interval-Sturm-Liouville-Dirichlet-Weak-Solution`).
For `p ∈ C¹` with `p ≥ α > 0` on `[0, 1]`, `q` continuous on `[0, 1]` with `q ≥ 0`, and
`f ∈ L²(0, 1)`, there exists a unique `u ∈ H₀¹(0, 1)` (continuous on `[0, 1]` with `u(0) = u(1) = 0`
and weak derivative `u' ∈ L²(0, 1)`) solving `∫₀¹ p u' v' + ∫₀¹ q u v = ∫₀¹ f v` for all
`v ∈ H₀¹(0, 1)`, and `u` minimizes `½ ∫₀¹ (p v'² + q v²) - ∫₀¹ f v` over `H₀¹(0, 1)`. -/
theorem interval_sturm_liouville_dirichlet_weak_solution {p q f : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
    (hq : ContinuousOn q (Set.Icc 0 1)) (hq_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1))) :
    ∃ u u' : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      MemLp u 2 (volume.restrict (Set.Ioo 0 1)) ∧ MemLp u' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        ((∫ x in (0 : ℝ)..1, p x * u' x * v' x) + (∫ x in (0 : ℝ)..1, q x * u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (p x * u' x ^ 2 + q x * u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (p x * v' x ^ 2 + q x * v x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * v x))) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∀ w w' : ℝ → ℝ,
          ContinuousOn w (Set.Icc 0 1) → w 0 = 0 → w 1 = 0 →
          MemLp w 2 (volume.restrict (Set.Ioo 0 1)) → MemLp w' 2 (volume.restrict (Set.Ioo 0 1)) →
          (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
            ∫ x in (0 : ℝ)..1, w x * deriv φ x = -∫ x in (0 : ℝ)..1, w' x * φ x) →
          (∫ x in (0 : ℝ)..1, p x * v' x * w' x) + (∫ x in (0 : ℝ)..1, q x * v x * w x) =
            ∫ x in (0 : ℝ)..1, f x * w x) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ v' =ᵐ[volume.restrict (Set.Ioo 0 1)] u') := by
  exact interval_sturm_liouville_weak_solution_of_continuousOn hα hp.continuous.continuousOn
    hp_coer hq hq_nonneg hf

/-- **Sturm–Liouville `H²` Regularity** (Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations*, Section 8.4, Example 2, printed p. 224;
`Interval-Sturm-Liouville-Dirichlet-H2-Regularity`).
For `p ∈ C¹` with `p ≥ α > 0` on `[0, 1]`, `q` continuous on `[0, 1]`, and `f ∈ L²(0, 1)`, any
weak solution `(u, u')` of `-(p u')' + q u = f` on `(0, 1)` satisfies `p u' ∈ H¹(0, 1)` and
`u ∈ H²(0, 1)`: `u'` agrees a.e. on `(0, 1)` with a continuous function `u₁'` on `[0, 1]` such that
`p u₁'` has weak derivative `flux' ∈ L²(0, 1)` with `-flux' + q u = f` a.e., and `u₁'` has weak
derivative `u'' ∈ L²(0, 1)` with `-(p' u₁' + p u'') + q u = f` a.e. on `(0, 1)`. -/
theorem interval_sturm_liouville_dirichlet_h2_regularity {p q f u u' : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
    (hq : ContinuousOn q (Set.Icc 0 1))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, p x * u' x * v' x) + (∫ x in (0 : ℝ)..1, q x * u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    ∃ u₁' flux' u'' : ℝ → ℝ,
      ContinuousOn u₁' (Set.Icc 0 1) ∧
      u' =ᵐ[volume.restrict (Set.Ioo 0 1)] u₁' ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u₁' x * φ x) ∧
      MemLp (fun x => p x * u₁' x) 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp flux' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, (p x * u₁' x) * deriv φ x = -∫ x in (0 : ℝ)..1, flux' x * φ x) ∧
      ((fun x => -flux' x + q x * u x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) ∧
      MemLp u₁' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u'' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u₁' x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x) ∧
      ((fun x => -(deriv p x * u₁' x + p x * u'' x) + q x * u x) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        f) := by
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) := hp.continuous.continuousOn
  let flux' : ℝ → ℝ := fun x => q x * u x - f x
  have hflux'_lp : MemLp flux' 2 μI := (memLp_two_mul_continuousOn hq hu).sub hf
  have hpu'_lp : MemLp (fun x => p x * u' x) 2 μI := memLp_two_mul_continuousOn hp_cont hu'
  have hpu'_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, (p x * u' x) * deriv φ x = -∫ x in (0 : ℝ)..1, flux' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).1.ne' rfl
    have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).2.ne rfl
    have hφ_lp : MemLp φ 2 μI := memLp_two_of_continuousOn hφ.continuous.continuousOn
    have hdφ_lp : MemLp (deriv φ) 2 μI :=
      memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
    have hsol := hu_sol φ (deriv φ) hφ.continuous.continuousOn hφ0 hφ1 hφ_lp hdφ_lp
      (fun ψ hψ _ hψ_sub => ibp_c1_tsupport_Ioo hφ hψ hψ_sub)
    have hsub := integral_sub_mul_of_memLp_two (memLp_two_mul_continuousOn hq hu) hf hφ_lp
    linarith
  obtain ⟨J, hJ_cont, hJ_ae, _⟩ :=
    (interval_sobolev_continuous_representative zero_lt_one one_le_two hpu'_lp hflux'_lp
      hpu'_weak).1
  have hJ_lp : MemLp J 2 μI := memLp_two_of_continuousOn hJ_cont
  have hJ_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, J x * deriv φ x = -∫ x in (0 : ℝ)..1, flux' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hcongr : (∫ x in (0 : ℝ)..1, J x * deriv φ x) =
        ∫ x in (0 : ℝ)..1, (p x * u' x) * deriv φ x :=
      integral_01_congr_ae (by filter_upwards [hJ_ae] with x hx using by rw [hx])
    rw [hcongr]
    exact hpu'_weak φ hφ hφ_supp hφ_sub
  obtain ⟨p_ext, hp_ext_c1, hp_ext_lb, hp_ext_eq⟩ := exists_c1_pos_extension hα hp hp_coer
  have hp_ext_ne : ∀ x : ℝ, p_ext x ≠ 0 := fun x => by linarith [hp_ext_lb x]
  let inv_p : ℝ → ℝ := fun x => (p_ext x)⁻¹
  have hinv_c1 : ContDiff ℝ 1 inv_p := hp_ext_c1.inv hp_ext_ne
  have hinv_deriv : ∀ x : ℝ, deriv inv_p x = -deriv p_ext x / (p_ext x) ^ 2 := fun x => by
    have hd := (hp_ext_c1.differentiable one_ne_zero x).hasDerivAt.inv (hp_ext_ne x)
    exact hd.deriv
  have hinv_lp : MemLp inv_p 2 μI := memLp_two_of_continuousOn hinv_c1.continuous.continuousOn
  have hdinv_lp : MemLp (deriv inv_p) 2 μI :=
    memLp_two_of_continuousOn (hinv_c1.continuous_deriv le_rfl).continuousOn
  have hinv_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, inv_p x * deriv φ x = -∫ x in (0 : ℝ)..1, deriv inv_p x * φ x :=
    fun φ hφ _ hφ_sub => ibp_c1_tsupport_Ioo hinv_c1 hφ hφ_sub
  obtain ⟨hu₁'_lp, hu''_lp, hu₁'_weak, _⟩ :=
    interval_sobolev_product_rule zero_lt_one one_le_two hJ_lp hflux'_lp hJ_weak
      hinv_lp hdinv_lp hinv_weak
  let u₁' : ℝ → ℝ := fun x => J x * inv_p x
  let u'' : ℝ → ℝ := fun x => flux' x * inv_p x + J x * deriv inv_p x
  have hu₁'_cont : ContinuousOn u₁' (Icc (0 : ℝ) 1) :=
    hJ_cont.mul hinv_c1.continuous.continuousOn
  have hu'_ae : u' =ᵐ[μI] u₁' := by
    filter_upwards [hJ_ae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have hp_eq := (hp_ext_eq x (Ioo_subset_Icc_self hx_mem)).1
    have hpx_ne : p x ≠ 0 := by linarith [hp_coer x (Ioo_subset_Icc_self hx_mem)]
    dsimp [u₁', inv_p]
    rw [hp_eq, ← hx]
    field_simp [hpx_ne]
  have hpu₁'_eq_J : ∀ x ∈ Icc (0 : ℝ) 1, p x * u₁' x = J x := fun x hx => by
    have hp_eq := (hp_ext_eq x hx).1
    have hpx_ne : p x ≠ 0 := by linarith [hp_coer x hx]
    dsimp [u₁', inv_p]
    rw [hp_eq]
    field_simp [hpx_ne]
  have hpu₁'_lp : MemLp (fun x => p x * u₁' x) 2 μI := memLp_two_mul_continuousOn hp_cont hu₁'_lp
  have hpu₁'_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, (p x * u₁' x) * deriv φ x = -∫ x in (0 : ℝ)..1, flux' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hcongr : (∫ x in (0 : ℝ)..1, (p x * u₁' x) * deriv φ x) =
        ∫ x in (0 : ℝ)..1, J x * deriv φ x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        rw [hpu₁'_eq_J x hx]
    rw [hcongr]
    exact hJ_weak φ hφ hφ_supp hφ_sub
  have hu_weak₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u₁' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    rw [hu_weak φ hφ hφ_supp hφ_sub]
    congr 1
    refine integral_01_congr_ae ?_
    filter_upwards [hu'_ae] with x hx using by rw [hx]
  refine ⟨u₁', flux', u'', hu₁'_cont, hu'_ae, hu_weak₁, hpu₁'_lp, hflux'_lp, hpu₁'_weak,
    Eventually.of_forall fun x => by dsimp [flux']; ring,
    hu₁'_lp, hu''_lp, hu₁'_weak, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx_mem
  have hx_icc := Ioo_subset_Icc_self hx_mem
  obtain ⟨hp_eq, hdp_eq⟩ := hp_ext_eq x hx_icc
  have hpx_ne : p x ≠ 0 := by linarith [hp_coer x hx_icc]
  dsimp [u'', u₁', inv_p, flux']
  rw [hinv_deriv x, hp_eq, hdp_eq]
  field_simp [hpx_ne]
  ring

private lemma ibp_flux_c1_h01 {w v v' : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hv_cont : ContinuousOn v (Icc (0 : ℝ) 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (hv : MemLp v 2 μI) (hv' : MemLp v' 2 μI)
    (hv_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) :
    ∫ x in (0 : ℝ)..1, w x * v' x = -∫ x in (0 : ℝ)..1, deriv w x * v x := by
  have hw_lp : MemLp w 2 μI := memLp_two_of_continuousOn hw.continuous.continuousOn
  have hdw_lp : MemLp (deriv w) 2 μI :=
    memLp_two_of_continuousOn (hw.continuous_deriv le_rfl).continuousOn
  have hw_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, w x * deriv φ x = -∫ x in (0 : ℝ)..1, deriv w x * φ x :=
    fun φ hφ _ hφ_sub => ibp_c1_tsupport_Ioo hw hφ hφ_sub
  have hibp := (interval_sobolev_product_rule zero_lt_one one_le_two hw_lp hdw_lp hw_weak
    hv hv' hv_weak).2.2.2 w v hw.continuous.continuousOn Filter.EventuallyEq.rfl
    hv_cont Filter.EventuallyEq.rfl 1 (right_mem_Icc.mpr zero_le_one)
    0 (left_mem_Icc.mpr zero_le_one)
  rw [hv1, hv0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  linarith

/-- **Sturm–Liouville Classical Regularity** (Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Section 8.4, Example 2, printed p. 224;
`Interval-Sturm-Liouville-Dirichlet-Classical-Regularity`).
For `p ∈ C¹` with `p ≥ α > 0` on `[0, 1]`, `q` continuous on `[0, 1]` with `q ≥ 0`, and `f`
continuous on `[0, 1]`, the Sturm–Liouville problem `-(p u')' + q u = f` on `[0, 1]` with
`u(0) = u(1) = 0` admits a unique classical `C²` solution, and it coincides with the weak solution
in `H₀¹(0, 1)`. -/
theorem interval_sturm_liouville_dirichlet_classical_regularity {p q f : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
    (hq : ContinuousOn q (Set.Icc 0 1)) (hq_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ q x)
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ x ∈ Set.Icc 0 1, -deriv (fun y => p y * deriv u y) x + q x * u x = f x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∫ x in (0 : ℝ)..1, p x * deriv u x * v' x) + (∫ x in (0 : ℝ)..1, q x * u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
      (∀ w : ℝ → ℝ,
        ContDiff ℝ 2 w → w 0 = 0 → w 1 = 0 →
        (∀ x ∈ Set.Icc 0 1, -deriv (fun y => p y * deriv w y) x + q x * w x = f x) →
        ∀ x ∈ Set.Icc 0 1, w x = u x) := by
  have hf_lp : MemLp f 2 μI := memLp_two_of_continuousOn hf
  obtain ⟨u₀, u₀', hu₀_cont, hu₀0, hu₀1, hu₀_lp, hu₀'_lp, hu₀_weak, hu₀_sol, hu₀_uniq⟩ :=
    interval_sturm_liouville_dirichlet_weak_solution hα hp hp_coer hq hq_nonneg hf_lp
  let h : ℝ → ℝ := fun x => q (clamp01 x) * u₀ (clamp01 x) - f (clamp01 x)
  have hh_cont : Continuous h :=
    ((hq.mul hu₀_cont).sub hf).comp_continuous continuous_clamp01 clamp01_mem_Icc
  have hh_eq_on : ∀ x ∈ Icc (0 : ℝ) 1, h x = q x * u₀ x - f x := fun x hx => by
    dsimp [h]; rw [clamp01_eq_of_mem hx]
  have hh_int : Integrable h μI :=
    integrable_of_memLp_two (memLp_two_of_continuousOn hh_cont.continuousOn)
  have hpu₀'_int : Integrable (fun x => p x * u₀' x) μI :=
    integrable_of_memLp_two (memLp_two_mul_continuousOn hp.continuous.continuousOn hu₀'_lp)
  have hpu₀'_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, (p x * u₀' x) * deriv φ x = -∫ x in (0 : ℝ)..1, h x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).1.ne' rfl
    have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).2.ne rfl
    have hφ_lp : MemLp φ 2 μI := memLp_two_of_continuousOn hφ.continuous.continuousOn
    have hdφ_lp : MemLp (deriv φ) 2 μI :=
      memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
    have hsol := (hu₀_sol φ (deriv φ) hφ.continuous.continuousOn hφ0 hφ1 hφ_lp hdφ_lp
      (fun ψ hψ _ hψ_sub => ibp_c1_tsupport_Ioo hφ hψ hψ_sub)).1
    have hsub := integral_sub_mul_of_memLp_two (memLp_two_mul_continuousOn hq hu₀_lp) hf_lp hφ_lp
    have hhφ : (∫ x in (0 : ℝ)..1, h x * φ x) =
        ∫ x in (0 : ℝ)..1, (q x * u₀ x - f x) * φ x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        rw [hh_eq_on x hx]
    linarith
  obtain ⟨c, hc_ae⟩ := ae_eq_const_of_weakDeriv hpu₀'_int hh_int hpu₀'_weak
  let J : ℝ → ℝ := fun x => c + primitive0 h x
  have hJ_deriv : ∀ x, HasDerivAt J (h x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hh_cont.continuousAt).const_add c
  have hJ_deriv_eq : deriv J = h := funext fun x => (hJ_deriv x).deriv
  have hJ_c1 : ContDiff ℝ 1 J :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hJ_deriv x).differentiableAt, hJ_deriv_eq ▸ hh_cont⟩
  obtain ⟨p_ext, hp_ext_c1, hp_ext_lb, hp_ext_eq⟩ := exists_c1_pos_extension hα hp hp_coer
  have hp_ext_ne : ∀ x : ℝ, p_ext x ≠ 0 := fun x => by linarith [hp_ext_lb x]
  let g : ℝ → ℝ := fun x => J x / p_ext x
  have hg_c1 : ContDiff ℝ 1 g := hJ_c1.div hp_ext_c1 hp_ext_ne
  let u : ℝ → ℝ := fun x => primitive0 g x
  have hu_deriv : ∀ x, HasDerivAt u (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hg_c1.continuous.intervalIntegrable 0 x)
      (hg_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hg_c1.continuous.continuousAt
  have hu_deriv_eq : deriv u = g := funext fun x => (hu_deriv x).deriv
  have hu_c2 : ContDiff ℝ 2 u :=
    contDiff_succ_iff_deriv.mpr ⟨fun x => (hu_deriv x).differentiableAt, by simp,
      hu_deriv_eq ▸ hg_c1⟩
  have hg_ae : g =ᵐ[μI] u₀' := by
    filter_upwards [hc_ae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have hx_icc := Ioo_subset_Icc_self hx_mem
    have hp_eq := (hp_ext_eq x hx_icc).1
    have hpx_ne : p x ≠ 0 := by linarith [hp_coer x hx_icc]
    change p x * u₀' x - primitive0 h x = c at hx
    have hJ_eq : J x = p x * u₀' x := by dsimp [J]; linarith
    dsimp [g]
    rw [hJ_eq, hp_eq, mul_div_cancel_left₀ _ hpx_ne]
  have hu₀_ftc := ftc_of_weakDeriv hu₀_cont hu₀'_lp hu₀_weak
  have hu_eq_u₀ : ∀ x ∈ Icc (0 : ℝ) 1, u x = u₀ x := fun x hx => by
    rw [hu₀_ftc x hx, hu₀0, zero_add]
    exact primitive0_eq_of_ae_eq hg_ae hx
  have hu0 : u 0 = 0 := primitive0_zero g
  have hu1 : u 1 = 0 := by rw [hu_eq_u₀ 1 (right_mem_Icc.mpr zero_le_one), hu₀1]
  have hode : ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun y => p y * deriv u y) x + q x * u x = f x := by
    intro x hx
    obtain ⟨hp_eq, hdp_eq⟩ := hp_ext_eq x hx
    have hdu_c1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu_c2).2.2
    have hd1 : HasDerivAt (fun y => p y * deriv u y)
        (deriv p x * deriv u x + p x * deriv (deriv u) x) x :=
      (hp.differentiable one_ne_zero x).hasDerivAt.mul
        (hdu_c1.differentiable one_ne_zero x).hasDerivAt
    have hd2 : HasDerivAt (fun y => p_ext y * deriv u y)
        (deriv p_ext x * deriv u x + p_ext x * deriv (deriv u) x) x :=
      (hp_ext_c1.differentiable one_ne_zero x).hasDerivAt.mul
        (hdu_c1.differentiable one_ne_zero x).hasDerivAt
    have h_ext_J : (fun y => p_ext y * deriv u y) = J := by
      ext y
      rw [hu_deriv_eq]
      dsimp [g]
      exact mul_div_cancel₀ _ (hp_ext_ne y)
    have hdJ_eq : deriv p_ext x * deriv u x + p_ext x * deriv (deriv u) x = h x := by
      rw [h_ext_J] at hd2
      exact hd2.unique (hJ_deriv x)
    rw [hd1.deriv, ← hp_eq, ← hdp_eq, hdJ_eq, hh_eq_on x hx, hu_eq_u₀ x hx]
    ring
  refine ⟨u, hu_c2, hu0, hu1, hode, ?_, ?_⟩
  · intro v v' hv_cont hv0 hv1 hv hv' hv_weak
    have hsol := (hu₀_sol v v' hv_cont hv0 hv1 hv hv' hv_weak).1
    have hc1 : (∫ x in (0 : ℝ)..1, p x * deriv u x * v' x) =
        ∫ x in (0 : ℝ)..1, p x * u₀' x * v' x := by
      rw [hu_deriv_eq]
      refine integral_01_congr_ae ?_
      filter_upwards [hg_ae] with x hx using by rw [hx]
    have hc2 : (∫ x in (0 : ℝ)..1, q x * u x * v x) =
        ∫ x in (0 : ℝ)..1, q x * u₀ x * v x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        rw [hu_eq_u₀ x hx]
    linarith
  · intro w hw_c2 hw0 hw1 hw_ode x hx
    have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le one_le_two
    have hdw_c1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw_c2).2.2
    have hflux_w_c1 : ContDiff ℝ 1 (fun y => p y * deriv w y) := hp.mul hdw_c1
    have hw_lp : MemLp w 2 μI := memLp_two_of_continuousOn hw_c1.continuous.continuousOn
    have hdw_lp : MemLp (deriv w) 2 μI := memLp_two_of_continuousOn hdw_c1.continuous.continuousOn
    have hw_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (0 : ℝ) 1 →
        ∫ y in (0 : ℝ)..1, w y * deriv φ y = -∫ y in (0 : ℝ)..1, deriv w y * φ y :=
      fun φ hφ _ hφ_sub => ibp_c1_tsupport_Ioo hw_c1 hφ hφ_sub
    have hw_sol : ∀ v v' : ℝ → ℝ,
        ContinuousOn v (Icc (0 : ℝ) 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 μI → MemLp v' 2 μI →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
          ∫ y in (0 : ℝ)..1, v y * deriv φ y = -∫ y in (0 : ℝ)..1, v' y * φ y) →
        (∫ y in (0 : ℝ)..1, p y * deriv w y * v' y) + (∫ y in (0 : ℝ)..1, q y * w y * v y) =
          ∫ y in (0 : ℝ)..1, f y * v y := by
      intro v v' hv_cont hv0 hv1 hv hv' hv_weak
      have hibp := ibp_flux_c1_h01 hflux_w_c1 hv_cont hv0 hv1 hv hv' hv_weak
      have hdflux_lp : MemLp (deriv (fun y => p y * deriv w y)) 2 μI :=
        memLp_two_of_continuousOn (hflux_w_c1.continuous_deriv le_rfl).continuousOn
      have hq_w_lp : MemLp (fun y => q y * w y) 2 μI := memLp_two_mul_continuousOn hq hw_lp
      have hsum := integral_add_mul_of_memLp_two
        (hdflux_lp.neg) hq_w_lp hv
      simp only [Pi.neg_apply] at hsum
      have hcongr : (∫ y in (0 : ℝ)..1,
          ((-deriv (fun z => p z * deriv w z) y) + q y * w y) * v y) =
          ∫ y in (0 : ℝ)..1, f y * v y :=
        intervalIntegral.integral_congr fun y hy => by
          rw [uIcc_of_le zero_le_one] at hy
          rw [hw_ode y hy]
      have hneg : (∫ y in (0 : ℝ)..1, (-deriv (fun z => p z * deriv w z) y) * v y) =
          -∫ y in (0 : ℝ)..1, deriv (fun z => p z * deriv w z) y * v y := by
        have heq : (fun y => (-deriv (fun z => p z * deriv w z) y) * v y) =
            fun y => -(deriv (fun z => p z * deriv w z) y * v y) := by ext y; ring
        rw [heq, intervalIntegral.integral_neg]
      have hq_assoc : (∫ y in (0 : ℝ)..1, (q y * w y) * v y) =
          ∫ y in (0 : ℝ)..1, q y * w y * v y := rfl
      linarith
    have hw_eq_u₀ := (hu₀_uniq w (deriv w) hw_c1.continuous.continuousOn hw0 hw1 hw_lp hdw_lp
      hw_weak hw_sol).1 x hx
    rw [hw_eq_u₀, hu_eq_u₀ x hx]

/-! ### 2. Homogeneous and Inhomogeneous Neumann Problems (Brezis Propositions 8.17 and 8.18) -/

private lemma weak_eq_of_h2_neumann {v v' v'' f : ℝ → ℝ} {α β : ℝ}
    (hv'_cont : ContinuousOn v' (Icc (0 : ℝ) 1))
    (hv'0 : v' 0 = α) (hv'1 : v' 1 = β)
    (hv : MemLp v 2 μI) (hv' : MemLp v' 2 μI) (hv'' : MemLp v'' 2 μI)
    (hv'_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, v' x * deriv φ x = -∫ x in (0 : ℝ)..1, v'' x * φ x)
    (hode : (fun x => -v'' x + v x) =ᵐ[μI] f)
    {w w' : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc (0 : ℝ) 1))
    (hw : MemLp w 2 μI) (hw' : MemLp w' 2 μI)
    (hw_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, w x * deriv φ x = -∫ x in (0 : ℝ)..1, w' x * φ x) :
    (∫ x in (0 : ℝ)..1, v' x * w' x) + (∫ x in (0 : ℝ)..1, v x * w x) =
      (∫ x in (0 : ℝ)..1, f x * w x) - α * w 0 + β * w 1 := by
  have hibp := (interval_sobolev_product_rule zero_lt_one one_le_two hv' hv'' hv'_weak
    hw hw' hw_weak).2.2.2 v' w hv'_cont Filter.EventuallyEq.rfl hw_cont Filter.EventuallyEq.rfl
    1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
  rw [hv'1, hv'0] at hibp
  have hf_congr : (∫ x in (0 : ℝ)..1, f x * w x) =
      ∫ x in (0 : ℝ)..1, (-v'' x + v x) * w x :=
    integral_01_congr_ae (by filter_upwards [hode] with x hx using by rw [← hx])
  have hsplit := integral_add_mul_of_memLp_two hv''.neg hv hw
  simp only [Pi.neg_apply] at hsplit
  have hneg : (∫ x in (0 : ℝ)..1, (-v'' x) * w x) = -∫ x in (0 : ℝ)..1, v'' x * w x := by
    have heq : (fun x => (-v'' x) * w x) = fun x => -(v'' x * w x) := by ext x; ring
    rw [heq, intervalIntegral.integral_neg]
  linarith

/-- **Proposition 8.17** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.4, Example 3, printed p. 225; `Interval-Neumann-Homogeneous-Solution`).
For every `f ∈ L²(0, 1)`, the homogeneous Neumann problem `-u'' + u = f` on `(0, 1)` with
`u'(0) = u'(1) = 0` admits a unique solution `u ∈ H²(0, 1)` (`u` and `u'` continuous on `[0, 1]`,
`u'(0) = u'(1) = 0`, `u'' ∈ L²(0, 1)`). Moreover, `(u, u')` is the unique weak solution on
`H¹(0, 1)` satisfying `∫₀¹ u' v' + ∫₀¹ u v = ∫₀¹ f v` for all `(v, v') ∈ H¹(0, 1)`, and minimizes
`½ ∫₀¹ (v'² + v²) - ∫₀¹ f v` over `H¹(0, 1)`. -/
theorem interval_neumann_homogeneous_solution {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1))) :
    ∃ u u' u'' : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) ∧ ContinuousOn u' (Set.Icc 0 1) ∧ u' 0 = 0 ∧ u' 1 = 0 ∧
      MemLp u 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u'' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u' x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x) ∧
      ((fun x => -u'' x + u x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) ∧
      (∀ v v' : ℝ → ℝ,
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        ((∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (u' x ^ 2 + u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (v' x ^ 2 + v x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * v x))) ∧
      (∀ v v' v'' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → ContinuousOn v' (Set.Icc 0 1) →
        v' 0 = 0 → v' 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) →
        MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        MemLp v'' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v' x * deriv φ x = -∫ x in (0 : ℝ)..1, v'' x * φ x) →
        ((fun x => -v'' x + v x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ (∀ x ∈ Set.Icc 0 1, v' x = u' x) ∧
          v'' =ᵐ[volume.restrict (Set.Ioo 0 1)] u'') := by
  have hCoercive : IsCoercive (innerSL ℝ : H1Submodule →L[ℝ] H1Submodule →L[ℝ] ℝ) := by
    refine ⟨1, zero_lt_one, fun v => ?_⟩
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_mul_norm]
  let fVec : H2Space := WithLp.toLp 2 (hf.toLp f, 0)
  let rhs : H1Submodule →L[ℝ] ℝ := (innerSL ℝ fVec).comp H1Submodule.subtypeL
  let z₀ : H1Submodule :=
    hCoercive.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H1Submodule).symm rhs)
  have hz₀_eq : ∀ vz : H1Submodule, ⟪z₀, vz⟫ = rhs vz := fun vz => by
    have h1 := hCoercive.continuousLinearEquivOfBilin.apply_symm_apply
      ((InnerProductSpace.toDual ℝ H1Submodule).symm rhs)
    have h2 := congr_arg (fun w : H1Submodule => ⟪w, vz⟫) h1
    rwa [IsCoercive.continuousLinearEquivOfBilin_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_symm_apply] at h2
  obtain ⟨u, hu_cont, hu, hu'_raw, hu_weak_raw, hu_ae⟩ := extract_H1Submodule z₀.2
  let u'_raw : ℝ → ℝ := (WithLp.ofLp (z₀ : H2Space)).2
  change MemLp u'_raw 2 μI at hu'_raw
  have h_weak_raw : ∀ v v' : ℝ → ℝ, MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u'_raw x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x := by
    intro v v' hv hv' hv_weak
    let vz : H1Submodule := ⟨WithLp.toLp 2 (hv.toLp v, hv'.toLp v'),
      mem_H1Submodule_of_weakDeriv hv hv' hv_weak⟩
    have h_app := hz₀_eq vz
    change ⟪(z₀ : H2Space), (vz : H2Space)⟫ = ⟪fVec, (vz : H2Space)⟫ at h_app
    have h_fVec : ⟪fVec, (vz : H2Space)⟫ = ∫ x in (0 : ℝ)..1, f x * v x := by
      rw [WithLp.prod_inner_apply]
      change ⟪hf.toLp f, hv.toLp v⟫ + ⟪(0 : Lp ℝ 2 μI), hv'.toLp v'⟫ = _
      rw [inner_zero_left, add_zero, L2.inner_def,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hv] with x hfx hvx
      simp [RCLike.inner_apply, hfx, hvx, mul_comm]
    rw [inner_H2Space_eq, h_fVec] at h_app
    have h_lhs1 : (∫ x in (0 : ℝ)..1,
        (WithLp.ofLp (z₀ : H2Space)).1 x * (WithLp.ofLp (vz : H2Space)).1 x) =
        ∫ x in (0 : ℝ)..1, u x * v x := integral_01_congr_ae (by
      filter_upwards [hu_ae, MemLp.coeFn_toLp hv] with x hux hvx
      change ((WithLp.ofLp (z₀ : H2Space)).1 : ℝ → ℝ) x * (hv.toLp v : ℝ → ℝ) x = _
      rw [hux, hvx])
    have h_lhs2 : (∫ x in (0 : ℝ)..1,
        (WithLp.ofLp (z₀ : H2Space)).2 x * (WithLp.ofLp (vz : H2Space)).2 x) =
        ∫ x in (0 : ℝ)..1, u'_raw x * v' x := integral_01_congr_ae (by
      filter_upwards [MemLp.coeFn_toLp hv'] with x hv'x
      change u'_raw x * (hv'.toLp v' : ℝ → ℝ) x = _
      rw [hv'x])
    linarith
  let u'' : ℝ → ℝ := fun x => u x - f x
  have hu'' : MemLp u'' 2 μI := hu.sub hf
  have hu'_raw_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u'_raw x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hφ_lp : MemLp φ 2 μI := memLp_two_of_continuousOn hφ.continuous.continuousOn
    have hdφ_lp : MemLp (deriv φ) 2 μI :=
      memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
    have hsol := h_weak_raw φ (deriv φ) hφ_lp hdφ_lp
      (fun ψ hψ _ hψ_sub => ibp_c1_tsupport_Ioo hφ hψ hψ_sub)
    have hsub := integral_sub_mul_of_memLp_two hu hf hφ_lp
    linarith
  obtain ⟨u', hu'_cont, hu'_ae, _⟩ :=
    (interval_sobolev_continuous_representative zero_lt_one one_le_two hu'_raw hu''
      hu'_raw_weak).1
  have hu' : MemLp u' 2 μI := memLp_two_of_continuousOn hu'_cont
  have hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    rw [hu_weak_raw φ hφ hφ_supp hφ_sub]
    congr 1
    exact integral_01_congr_ae (by
      filter_upwards [hu'_ae] with x hx
      change u'_raw x * φ x = _
      rw [hx])
  have hu'_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u' x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hcongr : (∫ x in (0 : ℝ)..1, u' x * deriv φ x) =
        ∫ x in (0 : ℝ)..1, u'_raw x * deriv φ x :=
      integral_01_congr_ae (by filter_upwards [hu'_ae] with x hx using by rw [hx])
    rw [hcongr]
    exact hu'_raw_weak φ hφ hφ_supp hφ_sub
  have h_weak_eq : ∀ v v' : ℝ → ℝ, MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x := by
    intro v v' hv hv' hv_weak
    have hc : (∫ x in (0 : ℝ)..1, u' x * v' x) = ∫ x in (0 : ℝ)..1, u'_raw x * v' x :=
      integral_01_congr_ae (by filter_upwards [hu'_ae] with x hx using by rw [hx])
    rw [hc]
    exact h_weak_raw v v' hv hv' hv_weak
  have h_bdry : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → u' 1 * φ 1 - u' 0 * φ 0 = 0 := fun φ hφ => by
    have hφ_lp : MemLp φ 2 μI := memLp_two_of_continuousOn hφ.continuous.continuousOn
    have hdφ_lp : MemLp (deriv φ) 2 μI :=
      memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
    have hφ_weak : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo (0 : ℝ) 1 →
        ∫ x in (0 : ℝ)..1, φ x * deriv ψ x = -∫ x in (0 : ℝ)..1, deriv φ x * ψ x :=
      fun ψ hψ _ hψ_sub => ibp_c1_tsupport_Ioo hφ hψ hψ_sub
    have hibp := (interval_sobolev_product_rule zero_lt_one one_le_two hu' hu'' hu'_weak
      hφ_lp hdφ_lp hφ_weak).2.2.2 u' φ hu'_cont Filter.EventuallyEq.rfl
      hφ.continuous.continuousOn Filter.EventuallyEq.rfl
      1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
    have hsol := h_weak_eq φ (deriv φ) hφ_lp hdφ_lp hφ_weak
    have hsub := integral_sub_mul_of_memLp_two hu hf hφ_lp
    linarith
  have hu'0 : u' 0 = 0 := by
    have h := h_bdry (fun x => 1 - x) (contDiff_const.sub contDiff_id)
    linarith
  have hu'1 : u' 1 = 0 := by
    have h := h_bdry (fun x => x) contDiff_id
    linarith
  refine ⟨u, u', u'', hu_cont, hu'_cont, hu'0, hu'1, hu, hu', hu'', hu_weak, hu'_weak,
    Eventually.of_forall fun x => by dsimp [u'']; ring, ?_, ?_⟩
  · intro v v' hv hv' hv_weak
    refine ⟨h_weak_eq v v' hv hv' hv_weak, ?_⟩
    have h_eq_diff := h_weak_eq (fun x => v x - u x) (fun x => v' x - u' x)
      (hv.sub hu) (hv'.sub hu') (weakDeriv_sub hv hv' hu hu' hv_weak hu_weak)
    have hu'v' := intervalIntegrable_mul_of_memLp_two hu' hv'
    have hu'u' := intervalIntegrable_sq_of_memLp_two hu'
    have huv := intervalIntegrable_mul_of_memLp_two hu hv
    have huu := intervalIntegrable_sq_of_memLp_two hu
    have hv'v' := intervalIntegrable_sq_of_memLp_two hv'
    have hvv := intervalIntegrable_sq_of_memLp_two hv
    have h_diff_sq : 0 ≤ ∫ x in (0 : ℝ)..1, ((v' x - u' x) ^ 2 + (v x - u x) ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
    have h_alg1 : (∫ x in (0 : ℝ)..1, u' x * (v' x - u' x)) =
        (∫ x in (0 : ℝ)..1, u' x * v' x) - ∫ x in (0 : ℝ)..1, u' x ^ 2 := by
      simpa [sq] using integral_mul_sub_of_memLp_two hu' hv' hu'
    have h_alg2 : (∫ x in (0 : ℝ)..1, u x * (v x - u x)) =
        (∫ x in (0 : ℝ)..1, u x * v x) - ∫ x in (0 : ℝ)..1, u x ^ 2 := by
      simpa [sq] using integral_mul_sub_of_memLp_two hu hv hu
    have h_alg3 := integral_mul_sub_of_memLp_two hf hv hu
    have h_alg4 : (∫ x in (0 : ℝ)..1, ((v' x - u' x) ^ 2 + (v x - u x) ^ 2)) =
        (∫ x in (0 : ℝ)..1, (v' x ^ 2 + v x ^ 2)) + (∫ x in (0 : ℝ)..1, (u' x ^ 2 + u x ^ 2)) -
          2 * ((∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x)) := by
      have hu2 := hu'u'.add huu
      have hv2 := hv'v'.add hvv
      have huv' := hu'v'.add huv
      rw [← intervalIntegral.integral_add hu'v' huv, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hv2 hu2,
        ← intervalIntegral.integral_sub (hv2.add hu2) (huv'.const_mul 2)]
      exact intervalIntegral.integral_congr fun x _ => by ring
    have h_split_u := intervalIntegral.integral_add hu'u' huu
    linarith
  · intro v v' v'' hv_cont hv'_cont hv'0 hv'1 hv hv' hv'' hv_weak hv'_weak hv_ode
    have hd_cont : ContinuousOn (fun x => v x - u x) (Icc (0 : ℝ) 1) := hv_cont.sub hu_cont
    have hd : MemLp (fun x => v x - u x) 2 μI := hv.sub hu
    have hd' : MemLp (fun x => v' x - u' x) 2 μI := hv'.sub hu'
    have hd_weak := weakDeriv_sub hv hv' hu hu' hv_weak hu_weak
    have hv_test := weak_eq_of_h2_neumann hv'_cont hv'0 hv'1 hv hv' hv'' hv'_weak hv_ode
      hd_cont hd hd' hd_weak
    simp only [zero_mul, sub_zero, add_zero] at hv_test
    have hu_test := h_weak_eq (fun x => v x - u x) (fun x => v' x - u' x) hd hd' hd_weak
    have h_sq1 : (∫ x in (0 : ℝ)..1, (v' x - u' x) ^ 2) =
        (∫ x in (0 : ℝ)..1, v' x * (v' x - u' x)) -
          ∫ x in (0 : ℝ)..1, u' x * (v' x - u' x) := by
      simpa [sq] using integral_sub_mul_of_memLp_two hv' hu' hd'
    have h_sq2 : (∫ x in (0 : ℝ)..1, (v x - u x) ^ 2) =
        (∫ x in (0 : ℝ)..1, v x * (v x - u x)) -
          ∫ x in (0 : ℝ)..1, u x * (v x - u x) := by
      simpa [sq] using integral_sub_mul_of_memLp_two hv hu hd
    have h_sq1_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (v' x - u' x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h_sq2_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (v x - u x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h_sq1_zero : ∫ x in (0 : ℝ)..1, (v' x - u' x) ^ 2 = 0 := by linarith
    have h_sq2_zero : ∫ x in (0 : ℝ)..1, (v x - u x) ^ 2 = 0 := by linarith
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] at h_sq1_zero h_sq2_zero
    have hint1 : Integrable (fun x => (v' x - u' x) ^ 2) μI := by
      convert hd'.integrable_mul hd' using 1; ext x; exact sq _
    have hint2 : Integrable (fun x => (v x - u x) ^ 2) μI := by
      convert hd.integrable_mul hd using 1; ext x; exact sq _
    have hv'_ae : v' =ᵐ[μI] u' := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ => sq_nonneg _) hint1).mp h_sq1_zero] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hv_ae : v =ᵐ[μI] u := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ => sq_nonneg _) hint2).mp h_sq2_zero] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hv_eq := eqOn_Icc_of_ae_eq hv_cont hu_cont hv_ae
    have hv'_eq := eqOn_Icc_of_ae_eq hv'_cont hu'_cont hv'_ae
    refine ⟨hv_eq, hv'_eq, ?_⟩
    filter_upwards [hv_ode, hv_ae] with x hxo hxv
    dsimp [u'']
    linarith

/-- **Proposition 8.18** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.4, Example 4, printed p. 226; `Interval-Neumann-Inhomogeneous-Solution`).
For every `α, β ∈ ℝ` and `f ∈ L²(0, 1)`, the inhomogeneous Neumann problem `-u'' + u = f` on
`(0, 1)` with `u'(0) = α` and `u'(1) = β` admits a unique solution `u ∈ H²(0, 1)` (`u` and `u'`
continuous on `[0, 1]`, `u'(0) = α`, `u'(1) = β`, `u'' ∈ L²(0, 1)`). Moreover, `(u, u')` satisfies
the weak Neumann equation `∫₀¹ u' v' + ∫₀¹ u v = ∫₀¹ f v - α v(0) + β v(1)` and minimizes
`½ ∫₀¹ (v'² + v²) - ∫₀¹ f v + α v(0) - β v(1)` over all continuous `(v, v') ∈ H¹(0, 1)`. -/
theorem interval_neumann_inhomogeneous_solution (α β : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1))) :
    ∃ u u' u'' : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) ∧ ContinuousOn u' (Set.Icc 0 1) ∧ u' 0 = α ∧ u' 1 = β ∧
      MemLp u 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u'' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u' x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x) ∧
      ((fun x => -u'' x + u x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        ((∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          (∫ x in (0 : ℝ)..1, f x * v x) - α * v 0 + β * v 1) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (u' x ^ 2 + u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) + α * u 0 - β * u 1 ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (v' x ^ 2 + v x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * v x) + α * v 0 - β * v 1)) ∧
      (∀ v v' v'' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → ContinuousOn v' (Set.Icc 0 1) →
        v' 0 = α → v' 1 = β →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) →
        MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        MemLp v'' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v' x * deriv φ x = -∫ x in (0 : ℝ)..1, v'' x * φ x) →
        ((fun x => -v'' x + v x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ (∀ x ∈ Set.Icc 0 1, v' x = u' x) ∧
          v'' =ᵐ[volume.restrict (Set.Ioo 0 1)] u'') := by
  let w₀ : ℝ → ℝ := fun x => α * x + ((β - α) / 2) * x ^ 2
  let w₀' : ℝ → ℝ := fun x => α + (β - α) * x
  let w₀'' : ℝ → ℝ := fun _ => β - α
  have hw₀_c1 : ContDiff ℝ 1 w₀ :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))
  have hw₀'_c1 : ContDiff ℝ 1 w₀' :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hw₀_deriv : deriv w₀ = w₀' := funext fun x => by
    have hd : HasDerivAt w₀ (α * 1 + ((β - α) / 2) * (2 * x ^ (2 - 1))) x :=
      ((hasDerivAt_id x).const_mul α).add (((hasDerivAt_pow 2 x).const_mul ((β - α) / 2)))
    rw [hd.deriv]
    dsimp [w₀']
    ring
  have hw₀'_deriv : deriv w₀' = w₀'' := funext fun x => by
    have hd : HasDerivAt w₀' (0 + (β - α) * 1) x :=
      (hasDerivAt_const x α).add ((hasDerivAt_id x).const_mul (β - α))
    simpa [w₀''] using hd.deriv
  have hw₀_lp : MemLp w₀ 2 μI := memLp_two_of_continuousOn hw₀_c1.continuous.continuousOn
  have hw₀'_lp : MemLp w₀' 2 μI := memLp_two_of_continuousOn hw₀'_c1.continuous.continuousOn
  have hw₀''_lp : MemLp w₀'' 2 μI := memLp_const (β - α)
  let f_tilde : ℝ → ℝ := fun x => f x + (β - α) - w₀ x
  have hf_tilde : MemLp f_tilde 2 μI := (hf.add hw₀''_lp).sub hw₀_lp
  obtain ⟨ut, ut', ut'', hut_cont, hut'_cont, hut'0, hut'1, hut, hut', hut'',
    hut_weak, hut'_weak, hut_ode, hut_sol, hut_uniq⟩ :=
    interval_neumann_homogeneous_solution hf_tilde
  let u : ℝ → ℝ := fun x => ut x + w₀ x
  let u' : ℝ → ℝ := fun x => ut' x + w₀' x
  let u'' : ℝ → ℝ := fun x => ut'' x + w₀'' x
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := hut_cont.add hw₀_c1.continuous.continuousOn
  have hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1) := hut'_cont.add hw₀'_c1.continuous.continuousOn
  have hu'0 : u' 0 = α := by simp [u', w₀', hut'0]
  have hu'1 : u' 1 = β := by simp [u', w₀', hut'1]
  have hu : MemLp u 2 μI := hut.add hw₀_lp
  have hu' : MemLp u' 2 μI := hut'.add hw₀'_lp
  have hu'' : MemLp u'' 2 μI := hut''.add hw₀''_lp
  have hw₀_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, w₀ x * deriv φ x = -∫ x in (0 : ℝ)..1, w₀' x * φ x := by
    intro φ hφ _ hφ_sub
    simpa [hw₀_deriv] using ibp_c1_tsupport_Ioo hw₀_c1 hφ hφ_sub
  have hw₀'_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, w₀' x * deriv φ x = -∫ x in (0 : ℝ)..1, w₀'' x * φ x := by
    intro φ hφ _ hφ_sub
    simpa [hw₀'_deriv] using ibp_c1_tsupport_Ioo hw₀'_c1 hφ hφ_sub
  have hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hdφ := memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
    have hφ2 := memLp_two_of_continuousOn hφ.continuous.continuousOn
    rw [integral_add_mul_of_memLp_two hut hw₀_lp hdφ,
      integral_add_mul_of_memLp_two hut' hw₀'_lp hφ2,
      hut_weak φ hφ hφ_supp hφ_sub, hw₀_weak φ hφ hφ_supp hφ_sub]
    ring
  have hu'_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u' x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hdφ := memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
    have hφ2 := memLp_two_of_continuousOn hφ.continuous.continuousOn
    rw [integral_add_mul_of_memLp_two hut' hw₀'_lp hdφ,
      integral_add_mul_of_memLp_two hut'' hw₀''_lp hφ2,
      hut'_weak φ hφ hφ_supp hφ_sub, hw₀'_weak φ hφ hφ_supp hφ_sub]
    ring
  have hu_ode : (fun x => -u'' x + u x) =ᵐ[μI] f := by
    filter_upwards [hut_ode] with x hx
    dsimp [u, u'', w₀'', f_tilde] at hx ⊢
    linarith
  have h_weak_eq : ∀ v v' : ℝ → ℝ, ContinuousOn v (Icc (0 : ℝ) 1) →
      MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        (∫ x in (0 : ℝ)..1, f x * v x) - α * v 0 + β * v 1 :=
    fun v v' hv_cont hv hv' hv_weak =>
      weak_eq_of_h2_neumann hu'_cont hu'0 hu'1 hu hu' hu'' hu'_weak hu_ode
        hv_cont hv hv' hv_weak
  refine ⟨u, u', u'', hu_cont, hu'_cont, hu'0, hu'1, hu, hu', hu'', hu_weak, hu'_weak, hu_ode,
    ?_, ?_⟩
  · intro v v' hv_cont hv hv' hv_weak
    refine ⟨h_weak_eq v v' hv_cont hv hv' hv_weak, ?_⟩
    have h_eq_diff := h_weak_eq (fun x => v x - u x) (fun x => v' x - u' x)
      (hv_cont.sub hu_cont) (hv.sub hu) (hv'.sub hu') (weakDeriv_sub hv hv' hu hu' hv_weak hu_weak)
    have hu'v' := intervalIntegrable_mul_of_memLp_two hu' hv'
    have hu'u' := intervalIntegrable_sq_of_memLp_two hu'
    have huv := intervalIntegrable_mul_of_memLp_two hu hv
    have huu := intervalIntegrable_sq_of_memLp_two hu
    have hv'v' := intervalIntegrable_sq_of_memLp_two hv'
    have hvv := intervalIntegrable_sq_of_memLp_two hv
    have h_diff_sq : 0 ≤ ∫ x in (0 : ℝ)..1, ((v' x - u' x) ^ 2 + (v x - u x) ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
    have h_alg1 : (∫ x in (0 : ℝ)..1, u' x * (v' x - u' x)) =
        (∫ x in (0 : ℝ)..1, u' x * v' x) - ∫ x in (0 : ℝ)..1, u' x ^ 2 := by
      simpa [sq] using integral_mul_sub_of_memLp_two hu' hv' hu'
    have h_alg2 : (∫ x in (0 : ℝ)..1, u x * (v x - u x)) =
        (∫ x in (0 : ℝ)..1, u x * v x) - ∫ x in (0 : ℝ)..1, u x ^ 2 := by
      simpa [sq] using integral_mul_sub_of_memLp_two hu hv hu
    have h_alg3 := integral_mul_sub_of_memLp_two hf hv hu
    have h_alg4 : (∫ x in (0 : ℝ)..1, ((v' x - u' x) ^ 2 + (v x - u x) ^ 2)) =
        (∫ x in (0 : ℝ)..1, (v' x ^ 2 + v x ^ 2)) + (∫ x in (0 : ℝ)..1, (u' x ^ 2 + u x ^ 2)) -
          2 * ((∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x)) := by
      have hu2 := hu'u'.add huu
      have hv2 := hv'v'.add hvv
      have huv' := hu'v'.add huv
      rw [← intervalIntegral.integral_add hu'v' huv, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hv2 hu2,
        ← intervalIntegral.integral_sub (hv2.add hu2) (huv'.const_mul 2)]
      exact intervalIntegral.integral_congr fun x _ => by ring
    have h_split_u := intervalIntegral.integral_add hu'u' huu
    linarith
  · intro v v' v'' hv_cont hv'_cont hv'0 hv'1 hv hv' hv'' hv_weak hv'_weak hv_ode
    let vt : ℝ → ℝ := fun x => v x - w₀ x
    let vt' : ℝ → ℝ := fun x => v' x - w₀' x
    let vt'' : ℝ → ℝ := fun x => v'' x - w₀'' x
    have hvt_ode : (fun x => -vt'' x + vt x) =ᵐ[μI] f_tilde := by
      filter_upwards [hv_ode] with x hx
      dsimp [vt, vt'', w₀'', f_tilde]
      linarith
    obtain ⟨hvt_eq, hvt'_eq, hvt''_ae⟩ := hut_uniq vt vt' vt''
      (hv_cont.sub hw₀_c1.continuous.continuousOn) (hv'_cont.sub hw₀'_c1.continuous.continuousOn)
      (by simp [vt', w₀', hv'0]) (by simp [vt', w₀', hv'1])
      (hv.sub hw₀_lp) (hv'.sub hw₀'_lp) (hv''.sub hw₀''_lp)
      (weakDeriv_sub hv hv' hw₀_lp hw₀'_lp hv_weak hw₀_weak)
      (weakDeriv_sub hv' hv'' hw₀'_lp hw₀''_lp hv'_weak hw₀'_weak) hvt_ode
    refine ⟨fun x hx => by linarith [hvt_eq x hx], fun x hx => by linarith [hvt'_eq x hx], ?_⟩
    filter_upwards [hvt''_ae] with x hx
    dsimp [vt'', u''] at hx ⊢
    linarith

/-- **Classical Regularity for the Neumann Problem** (Brezis, *Functional Analysis, Sobolev Spaces
and Partial Differential Equations*, Section 8.4, Propositions 8.17 and 8.18, printed pp. 225–226;
`Interval-Neumann-Classical-Regularity`).
For every `α, β ∈ ℝ` and every `f : ℝ → ℝ` continuous on `[0, 1]`, the Neumann boundary value
problem `-u'' + u = f` on `[0, 1]` with `u'(0) = α` and `u'(1) = β` admits a unique solution of
class `C²`, and `(u, u')` satisfies the weak Neumann equation on `H¹(0, 1)`. -/
theorem interval_neumann_classical_regularity (α β : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧ deriv u 0 = α ∧ deriv u 1 = β ∧
      (∀ x ∈ Set.Icc 0 1, -deriv (deriv u) x + u x = f x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∫ x in (0 : ℝ)..1, deriv u x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          (∫ x in (0 : ℝ)..1, f x * v x) - α * v 0 + β * v 1) ∧
      (∀ w : ℝ → ℝ,
        ContDiff ℝ 2 w → deriv w 0 = α → deriv w 1 = β →
        (∀ x ∈ Set.Icc 0 1, -deriv (deriv w) x + w x = f x) →
        ∀ x ∈ Set.Icc 0 1, w x = u x) := by
  have hf_lp : MemLp f 2 μI := memLp_two_of_continuousOn hf
  obtain ⟨u₀, u₀', u₀'', hu₀_cont, hu₀'_cont, hu₀'0, hu₀'1, hu₀_lp, hu₀'_lp, hu₀''_lp,
    hu₀_weak, hu₀'_weak, hu₀_ode, hu₀_sol, hu₀_uniq⟩ :=
    interval_neumann_inhomogeneous_solution α β hf_lp
  let h : ℝ → ℝ := fun x => u₀ (clamp01 x) - f (clamp01 x)
  have hh_cont : Continuous h :=
    (hu₀_cont.sub hf).comp_continuous continuous_clamp01 clamp01_mem_Icc
  have hh_eq_on : ∀ x ∈ Icc (0 : ℝ) 1, h x = u₀ x - f x := fun x hx => by
    dsimp [h]; rw [clamp01_eq_of_mem hx]
  have hh_ae : u₀'' =ᵐ[μI] h := by
    filter_upwards [hu₀_ode, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [hh_eq_on x (Ioo_subset_Icc_self hx_mem)]
    linarith
  let g : ℝ → ℝ := fun x => α + primitive0 h x
  have hg_deriv : ∀ x, HasDerivAt g (h x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hh_cont.continuousAt).const_add α
  have hg_deriv_eq : deriv g = h := funext fun x => (hg_deriv x).deriv
  have hg_c1 : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hg_deriv x).differentiableAt, hg_deriv_eq ▸ hh_cont⟩
  let u : ℝ → ℝ := fun x => u₀ 0 + primitive0 g x
  have hu_deriv : ∀ x, HasDerivAt u (g x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hg_c1.continuous.intervalIntegrable 0 x)
      (hg_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
      hg_c1.continuous.continuousAt).const_add (u₀ 0)
  have hu_deriv_eq : deriv u = g := funext fun x => (hu_deriv x).deriv
  have hu_c2 : ContDiff ℝ 2 u :=
    contDiff_succ_iff_deriv.mpr ⟨fun x => (hu_deriv x).differentiableAt, by simp,
      hu_deriv_eq ▸ hg_c1⟩
  have hu₀'_ftc := ftc_of_weakDeriv hu₀'_cont hu₀''_lp hu₀'_weak
  have hg_eq_u₀' : ∀ x ∈ Icc (0 : ℝ) 1, g x = u₀' x := fun x hx => by
    rw [hu₀'_ftc x hx, hu₀'0]
    dsimp [g]
    exact congr_arg (α + ·) (primitive0_eq_of_ae_eq hh_ae.symm hx)
  have hg_ae_u₀' : g =ᵐ[μI] u₀' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hg_eq_u₀' x (Ioo_subset_Icc_self hx)
  have hu₀_ftc := ftc_of_weakDeriv hu₀_cont hu₀'_lp hu₀_weak
  have hu_eq_u₀ : ∀ x ∈ Icc (0 : ℝ) 1, u x = u₀ x := fun x hx => by
    rw [hu₀_ftc x hx]
    dsimp [u]
    exact congr_arg (u₀ 0 + ·) (primitive0_eq_of_ae_eq hg_ae_u₀' hx)
  have hdu0 : deriv u 0 = α := by
    rw [hu_deriv_eq, hg_eq_u₀' 0 (left_mem_Icc.mpr zero_le_one), hu₀'0]
  have hdu1 : deriv u 1 = β := by
    rw [hu_deriv_eq, hg_eq_u₀' 1 (right_mem_Icc.mpr zero_le_one), hu₀'1]
  refine ⟨u, hu_c2, hdu0, hdu1, fun x hx => by
    rw [hu_deriv_eq, hg_deriv_eq, hh_eq_on x hx, hu_eq_u₀ x hx]; ring, ?_, ?_⟩
  · intro v v' hv_cont hv hv' hv_weak
    have hsol := (hu₀_sol v v' hv_cont hv hv' hv_weak).1
    have hc1 : (∫ x in (0 : ℝ)..1, deriv u x * v' x) = ∫ x in (0 : ℝ)..1, u₀' x * v' x := by
      rw [hu_deriv_eq]
      exact integral_01_congr_ae (by filter_upwards [hg_ae_u₀'] with x hx using by rw [hx])
    have hc2 : (∫ x in (0 : ℝ)..1, u x * v x) = ∫ x in (0 : ℝ)..1, u₀ x * v x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        rw [hu_eq_u₀ x hx]
    linarith
  · intro w hw_c2 hdw0 hdw1 hw_ode x hx
    have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le one_le_two
    have hdw_c1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw_c2).2.2
    have hddw_cont : Continuous (deriv (deriv w)) := hdw_c1.continuous_deriv le_rfl
    have hw_eq := (hu₀_uniq w (deriv w) (deriv (deriv w))
      hw_c1.continuous.continuousOn hdw_c1.continuous.continuousOn hdw0 hdw1
      (memLp_two_of_continuousOn hw_c1.continuous.continuousOn)
      (memLp_two_of_continuousOn hdw_c1.continuous.continuousOn)
      (memLp_two_of_continuousOn hddw_cont.continuousOn)
      (fun φ hφ _ hφ_sub => ibp_c1_tsupport_Ioo hw_c1 hφ hφ_sub)
      (fun φ hφ _ hφ_sub => ibp_c1_tsupport_Ioo hdw_c1 hφ hφ_sub)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          exact hw_ode y (Ioo_subset_Icc_self hy))).1 x hx
    rw [hw_eq, hu_eq_u₀ x hx]

end PDEBase.Elliptic
