/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.IntervalSturmLiouvilleWeak

/-!
# One-Dimensional Dirichlet Problem and Maximum Principle on `(0, 1)`

This file formalizes the one-dimensional elliptic boundary value problem `-u'' + u = f` on the unit
interval `I = (0, 1)` with Dirichlet boundary conditions, following Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations* (2011), Sections 8.4 and 8.5:
* `PDEBase.Elliptic.interval_dirichlet_weak_solution` (Proposition 8.15, p. 221): existence,
  uniqueness, and energy minimization for weak solutions in `H₀¹(0, 1)`.
* `PDEBase.Elliptic.interval_dirichlet_classical_regularity` (Proposition 8.16, p. 222): existence
  and uniqueness of classical `C²([0, 1])` solutions when `f` is continuous on `[0, 1]`.
* `PDEBase.Elliptic.interval_dirichlet_maximum_principle` (Theorem 8.19, p. 229): weak maximum
  principle on `[0, 1]` via Stampacchia truncation.
* `PDEBase.Elliptic.interval_dirichlet_comparison` (Corollary 8.20, p. 230): comparison and `L^∞`
  bounds.
-/
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PDEBase.Elliptic
private lemma ae_hasDerivAt_primitive0 {g : ℝ → ℝ} (hg : Integrable g μI) :
    ∀ᵐ x ∂μI, HasDerivAt (primitive0 g) (g x) x := by
  have hg_iv : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg
  filter_upwards [ae_restrict_of_ae hg_iv.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
  have hx_uIcc : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx_mem
  exact hx hx_uIcc 0 left_mem_uIcc
private lemma eqOn_Icc_of_ae_eq_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hae : f =ᵐ[volume.restrict (Ioo a b)] g) : ∀ x ∈ Icc a b, f x = g x := by
  intro x hx; by_contra hne; have hpos : 0 < |f x - g x| := abs_sub_pos.mpr hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.continuousWithinAt_iff.mp ((hf.sub hg) x hx) _ hpos
  let c := max a (x - r / 2); let d := min b (x + r / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have h_pos_meas : 0 < volume (Ioo c d) := by simp [Real.volume_Ioo, hcd]
  have h_null : volume (Ioo c d) = 0 := by
    refine measure_mono_null (fun y hy => ?_) ((ae_restrict_iff' measurableSet_Ioo).mp hae)
    have hy_Ioo : y ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
    have hy_dist : dist y x < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_trans (le_max_right a (x - r / 2)) hy.1.le],
             by linarith [le_trans hy.2.le (min_le_right b (x + r / 2))]⟩
    intro h_imp; have h_lt := hr_sub (Ioo_subset_Icc_self hy_Ioo) hy_dist
    rw [Real.dist_eq] at h_lt; change |(f y - g y) - (f x - g x)| < |f x - g x| at h_lt
    rw [h_imp hy_Ioo, sub_self, zero_sub, abs_neg] at h_lt; exact lt_irrefl _ h_lt
  exact h_pos_meas.ne' h_null
private lemma eq_zero_on_Icc_of_nonneg_of_integral_nonpos {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nonneg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hg_int : ∫ x in a..b, g x ≤ 0) : ∀ x ∈ Icc a b, g x = 0 := by
  have h_zero : ∫ x in Ioo a b, g x = 0 := by
    have h_eq : ∫ x in a..b, g x = 0 :=
      le_antisymm hg_int (intervalIntegral.integral_nonneg hab.le hg_nonneg)
    rwa [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at h_eq
  have hg_int_Ioo : IntegrableOn g (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hg_cont.intervalIntegrable_of_Icc hab.le)
  have h_ae_nonneg : 0 ≤ᵐ[volume.restrict (Ioo a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using
      hg_nonneg x (Ioo_subset_Icc_self hx)
  exact eqOn_Icc_of_ae_eq_interval hab hg_cont continuousOn_const
    ((integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg hg_int_Ioo).mp h_zero)
private lemma eq_add_primitive0_of_weakDeriv {u g : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1)) (hg : Integrable g μI)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, g x * φ x) :
    (∀ x ∈ Icc (0 : ℝ) 1, u x = u 0 + primitive0 g x) ∧
      AbsolutelyContinuousOnInterval u 0 1 ∧ (∀ᵐ x ∂μI, deriv u x = g x) := by
  have hu_int : Integrable u μI := integrable_of_memLp_two (memLp_two_of_continuousOn hu_cont)
  obtain ⟨c, hc_ae⟩ := ae_eq_const_of_weakDeriv hu_int hg hweak
  have h_eq_Icc : ∀ x ∈ Icc (0 : ℝ) 1, u x - primitive0 g x = c :=
    eqOn_Icc_of_ae_eq (hu_cont.sub (continuousOn_primitive0 hg))
      continuousOn_const hc_ae
  have hc0 : c = u 0 := by
    have h0 := h_eq_Icc 0 (left_mem_Icc.mpr zero_le_one)
    rw [primitive0_zero, sub_zero] at h0; exact h0.symm
  have h_u_eq : ∀ x ∈ Icc (0 : ℝ) 1, u x = u 0 + primitive0 g x := fun x hx => by
    linarith [h_eq_Icc x hx, hc0]
  have hu_ac : AbsolutelyContinuousOnInterval u 0 1 := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => u 0) 0 1 :=
      (LipschitzWith.const (u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hconst.add (absolutelyContinuousOnInterval_primitive0 hg)).congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx; exact (h_u_eq x hx).symm
  have hu_deriv : ∀ᵐ x ∂μI, deriv u x = g x := by
    filter_upwards [ae_hasDerivAt_primitive0 hg, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have h_nhds : u =ᶠ[𝓝 x] fun y => u 0 + primitive0 g y := by
      filter_upwards [Icc_mem_nhds hx_mem.1 hx_mem.2] with y hy using h_u_eq y hy
    exact (h_nhds.hasDerivAt_iff.mpr (hx.const_add (u 0))).deriv
  exact ⟨h_u_eq, hu_ac, hu_deriv⟩
/-- **Proposition 8.15** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.4, printed p. 221; `Interval-Dirichlet-Weak-Solution`).
For every `f ∈ L²(0, 1)`, there exists a unique continuous function `u` on `[0, 1]` with weak
derivative `u' ∈ L²(0, 1)` and `u(0) = u(1) = 0` satisfying the weak Dirichlet equation
`∫₀¹ u'v' + ∫₀¹ uv = ∫₀¹ fv` for all such `v, v'`; moreover, `u` minimizes the Dirichlet energy
`½ ∫₀¹ (v'² + v²) - ∫₀¹ fv`. -/
theorem interval_dirichlet_weak_solution {f : ℝ → ℝ}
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
        ((∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (u' x ^ 2 + u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (v' x ^ 2 + v x ^ 2)) -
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
          (∫ x in (0 : ℝ)..1, v' x * w' x) + (∫ x in (0 : ℝ)..1, v x * w x) =
            ∫ x in (0 : ℝ)..1, f x * w x) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ v' =ᵐ[volume.restrict (Set.Ioo 0 1)] u') := by
  simpa only [one_mul] using
    interval_sturm_liouville_weak_solution_of_continuousOn (p := fun _ => 1) (q := fun _ => 1)
      (α := 1) zero_lt_one continuousOn_const (fun _ _ => le_rfl) continuousOn_const
      (fun _ _ => zero_le_one) hf
private lemma ibp_c2_h01 {w v v' : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hv_cont : ContinuousOn v (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv' : MemLp v' 2 μI)
    (hv_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) :
    ∫ x in (0 : ℝ)..1, deriv w x * v' x = -∫ x in (0 : ℝ)..1, deriv (deriv w) x * v x := by
  obtain ⟨_, hv_ac, hv_deriv⟩ :=
    eq_add_primitive0_of_weakDeriv hv_cont (integrable_of_memLp_two hv') hv_weak
  have hdw_c1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw).2.2
  have hibp :=
    hdw_c1.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hv_ac
  rw [hv0, hv1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have h_lhs : (∫ x in (0 : ℝ)..1, deriv w x * deriv v x) =
      ∫ x in (0 : ℝ)..1, deriv w x * v' x := by
    refine integral_01_congr_ae ?_
    filter_upwards [hv_deriv] with x hx using by rw [hx]
  rwa [h_lhs] at hibp

/-- **Proposition 8.16** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.4, printed p. 222; `Interval-Dirichlet-Classical-Regularity`).
For every `α, β ∈ ℝ` and every `f : ℝ → ℝ` continuous on `[0, 1]`, the boundary value problem
`-u'' + u = f` on `[0, 1]` with `u(0) = α` and `u(1) = β` admits a unique solution of class `C²`,
and it is the weak solution. -/
theorem interval_dirichlet_classical_regularity (α β : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧ u 0 = α ∧ u 1 = β ∧ (∀ x ∈ Set.Icc 0 1, -deriv (deriv u) x + u x = f x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∫ x in (0 : ℝ)..1, deriv u x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
      (∀ w : ℝ → ℝ,
        ContDiff ℝ 2 w → w 0 = α → w 1 = β → (∀ x ∈ Set.Icc 0 1, -deriv (deriv w) x + w x = f x) →
        ∀ x ∈ Set.Icc 0 1, w x = u x) := by
  let u₀ : ℝ → ℝ := fun x => (1 - x) * α + x * β
  have hu₀_smooth : ContDiff ℝ 2 u₀ :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hu₀_deriv : ∀ x, deriv u₀ x = β - α := fun x => by
    have hd : HasDerivAt u₀ ((0 - 1) * α + 1 * β) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const α).add
        ((hasDerivAt_id x).mul_const β)
    simpa [sub_eq_add_neg, add_comm] using hd.deriv
  let f_tilde : ℝ → ℝ := fun x => f x - u₀ x
  have hf_tilde_lp : MemLp f_tilde 2 μI :=
    memLp_two_of_continuousOn (hf.sub hu₀_smooth.continuous.continuousOn)
  obtain ⟨ut, ut', hut_cont, hut0, hut1, hut, hut', hut_weak, hut_sol, hut_uniq⟩ :=
    interval_dirichlet_weak_solution hf_tilde_lp
  let u₁ : ℝ → ℝ := fun x => ut x + u₀ x; let g₁ : ℝ → ℝ := fun x => ut' x + (β - α)
  have hu₁_cont : ContinuousOn u₁ (Icc 0 1) := hut_cont.add hu₀_smooth.continuous.continuousOn
  have hg₁_lp : MemLp g₁ 2 μI := hut'.add (memLp_const (β - α))
  have hg₁_int : Integrable g₁ μI := integrable_of_memLp_two hg₁_lp
  have hu₁0 : u₁ 0 = α := by simp [u₁, u₀, hut0]
  have hu₁1 : u₁ 1 = β := by simp [u₁, u₀, hut1]
  have hu₁_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u₁ x * deriv φ x = -∫ x in (0 : ℝ)..1, g₁ x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hu₀_ibp : ∫ x in (0 : ℝ)..1, u₀ x * deriv φ x = -∫ x in (0 : ℝ)..1, (β - α) * φ x := by
      simpa [hu₀_deriv] using ibp_c1_tsupport_Ioo (hu₀_smooth.of_le one_le_two) hφ hφ_sub
    have hu₀_lp := memLp_two_of_continuousOn hu₀_smooth.continuous.continuousOn
    have hdφ_lp := memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
    have hφ_lp := memLp_two_of_continuousOn hφ.continuous.continuousOn
    rw [integral_add_mul_of_memLp_two hut hu₀_lp hdφ_lp,
      integral_add_mul_of_memLp_two hut' (memLp_const (β - α)) hφ_lp,
      hut_weak φ hφ hφ_supp hφ_sub, hu₀_ibp]
    ring
  have h_u₁_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Icc 0 1) → v 0 = 0 → v 1 = 0 → MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, g₁ x * v' x) + (∫ x in (0 : ℝ)..1, u₁ x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x := by
    intro v v' hv_cont hv0 hv1 hv hv' hv_weak
    have hut_v := (hut_sol v v' hv_cont hv0 hv1 hv hv' hv_weak).1
    obtain ⟨hv_eq, _, _⟩ := eq_add_primitive0_of_weakDeriv hv_cont
      (integrable_of_memLp_two hv') hv_weak
    have hv'_int0 : ∫ x in (0 : ℝ)..1, v' x = 0 := by
      have h1 := hv_eq 1 (right_mem_Icc.mpr zero_le_one)
      rw [hv0, hv1, zero_add] at h1; exact h1.symm
    have h_const_v' : ∫ x in (0 : ℝ)..1, (β - α) * v' x = 0 := by
      rw [intervalIntegral.integral_const_mul, hv'_int0, mul_zero]
    have hg₁_split := integral_add_mul_of_memLp_two hut' (memLp_const (β - α)) hv'
    have hu₀_lp := memLp_two_of_continuousOn hu₀_smooth.continuous.continuousOn
    have hu₁_split := integral_add_mul_of_memLp_two hut hu₀_lp hv
    have hf_split := integral_sub_mul_of_memLp_two (memLp_two_of_continuousOn hf) hu₀_lp hv
    linarith
  let h : ℝ → ℝ := fun x => u₁ (clamp01 x) - f (clamp01 x)
  have hh_cont : Continuous h :=
    (hu₁_cont.sub hf).comp_continuous continuous_clamp01 clamp01_mem_Icc
  have hh_eq_on : ∀ x ∈ Icc (0 : ℝ) 1, h x = u₁ x - f x := fun x hx => by
    dsimp [h]; rw [clamp01_eq_of_mem hx]
  have hh_int : Integrable h μI :=
    integrable_of_memLp_two (memLp_two_of_continuousOn hh_cont.continuousOn)
  have hg₁_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, g₁ x * deriv φ x = -∫ x in (0 : ℝ)..1, h x * φ x := by
    intro φ hφ hφ_supp hφ_sub
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).1.ne' rfl
    have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).2.ne rfl
    have hφ_lp : MemLp φ 2 μI := memLp_two_of_continuousOn hφ.continuous.continuousOn
    have hdφ_lp := memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
    have h_sol_φ := h_u₁_sol φ (deriv φ) hφ.continuous.continuousOn hφ0 hφ1 hφ_lp hdφ_lp
      (fun ψ hψ _ hψ_sub => ibp_c1_tsupport_Ioo hφ hψ hψ_sub)
    have hh_sub := integral_sub_mul_of_memLp_two (memLp_two_of_continuousOn hu₁_cont)
      (memLp_two_of_continuousOn hf) hφ_lp
    have hhφ : (∫ x in (0 : ℝ)..1, h x * φ x) = (∫ x in (0 : ℝ)..1, (u₁ x - f x) * φ x) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx; rw [hh_eq_on x hx]
    linarith
  obtain ⟨c, hc_ae⟩ := ae_eq_const_of_weakDeriv hg₁_int hh_int hg₁_weak
  let w : ℝ → ℝ := fun x => c + primitive0 h x; let u : ℝ → ℝ := fun x => α + primitive0 w x
  have hw_deriv : ∀ x, HasDerivAt w (h x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hh_cont.continuousAt).const_add c
  have hw_deriv_eq : deriv w = h := funext fun x => (hw_deriv x).deriv
  have hw_c1 : ContDiff ℝ 1 w :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hw_deriv x).differentiableAt, hw_deriv_eq ▸ hh_cont⟩
  have hu_deriv : ∀ x, HasDerivAt u (w x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hw_c1.continuous.intervalIntegrable 0 x)
      (hw_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
      hw_c1.continuous.continuousAt).const_add α
  have hu_deriv_eq : deriv u = w := funext fun x => (hu_deriv x).deriv
  have hu_c2 : ContDiff ℝ 2 u := contDiff_succ_iff_deriv.mpr
    ⟨fun x => (hu_deriv x).differentiableAt, by simp, hu_deriv_eq ▸ hw_c1⟩
  have hw_ae_g₁ : w =ᵐ[μI] g₁ := by
    filter_upwards [hc_ae] with x hx
    change g₁ x - primitive0 h x = c at hx; dsimp [w]; linarith
  obtain ⟨hu₁_eq_prim, _, _⟩ := eq_add_primitive0_of_weakDeriv hu₁_cont hg₁_int hu₁_weak
  have hu_eq_u₁ : ∀ x ∈ Icc (0 : ℝ) 1, u x = u₁ x := fun x hx => by
    rw [hu₁_eq_prim x hx, hu₁0]; dsimp [u]
    exact congr_arg (α + ·) (primitive0_eq_of_ae_eq hw_ae_g₁ hx)
  have hu0 : u 0 = α := by rw [hu_eq_u₁ 0 (left_mem_Icc.mpr zero_le_one), hu₁0]
  have hu1 : u 1 = β := by rw [hu_eq_u₁ 1 (right_mem_Icc.mpr zero_le_one), hu₁1]
  refine ⟨u, hu_c2, hu0, hu1, fun x hx => by
    rw [hu_deriv_eq, hw_deriv_eq, hh_eq_on x hx, hu_eq_u₁ x hx]; ring, ?_, ?_⟩
  · intro v v' hv_cont hv0 hv1 hv hv' hv_weak
    have h_sol := h_u₁_sol v v' hv_cont hv0 hv1 hv hv' hv_weak
    have h_congr1 : (∫ x in (0 : ℝ)..1, deriv u x * v' x) = ∫ x in (0 : ℝ)..1, g₁ x * v' x := by
      rw [hu_deriv_eq]; refine integral_01_congr_ae ?_
      filter_upwards [hw_ae_g₁] with x hx using by rw [hx]
    have h_congr2 : (∫ x in (0 : ℝ)..1, u x * v x) = ∫ x in (0 : ℝ)..1, u₁ x * v x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx; rw [hu_eq_u₁ x hx]
    linarith
  · intro w₂ hw₂_c2 hw₂0 hw₂1 hw₂_ode x hx
    let d : ℝ → ℝ := fun y => w₂ y - u₀ y; have hd_c2 : ContDiff ℝ 2 d := hw₂_c2.sub hu₀_smooth
    have hd_c1 : ContDiff ℝ 1 d := hd_c2.of_le one_le_two
    have hd0 : d 0 = 0 := by simp [d, u₀, hw₂0]
    have hd1 : d 1 = 0 := by simp [d, u₀, hw₂1]
    have hd_lp : MemLp d 2 μI := memLp_two_of_continuousOn hd_c1.continuous.continuousOn
    have hdd_lp := memLp_two_of_continuousOn (hd_c1.continuous_deriv le_rfl).continuousOn
    have hd_sol : ∀ v v' : ℝ → ℝ,
        ContinuousOn v (Icc 0 1) → v 0 = 0 → v 1 = 0 → MemLp v 2 μI → MemLp v' 2 μI →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
          ∫ y in (0 : ℝ)..1, v y * deriv φ y = -∫ y in (0 : ℝ)..1, v' y * φ y) →
        (∫ y in (0 : ℝ)..1, deriv d y * v' y) + (∫ y in (0 : ℝ)..1, d y * v y) =
          ∫ y in (0 : ℝ)..1, f_tilde y * v y := by
      intro v v' hv_cont hv0 hv1 hv hv' hv_weak
      have hibp := ibp_c2_h01 hd_c2 hv_cont hv0 hv1 hv' hv_weak
      have hdd_eq : ∀ y, deriv (deriv d) y = deriv (deriv w₂) y := fun y => by
        have h1 : deriv d = fun z => deriv w₂ z - (β - α) := funext fun z =>
          ((hw₂_c2.differentiable two_ne_zero z).hasDerivAt.sub
            (hu₀_deriv z ▸ (hu₀_smooth.differentiable two_ne_zero z).hasDerivAt)).deriv
        rw [h1, deriv_sub_const]
      have hc1 : ContDiff ℝ 1 (deriv d) := (contDiff_succ_iff_deriv.mp hd_c2).2.2
      have hdd_neg_lp : MemLp (fun y => -deriv (deriv d) y) 2 μI :=
        memLp_two_of_continuousOn (hc1.continuous_deriv le_rfl).neg.continuousOn
      have h_int_ddv := intervalIntegrable_mul_of_memLp_two hdd_neg_lp hv
      have h_int_dv := intervalIntegrable_mul_of_memLp_two hd_lp hv
      rw [hibp, ← intervalIntegral.integral_neg]
      have h_neg : (fun y => -(deriv (deriv d) y * v y)) =
          fun y => -deriv (deriv d) y * v y := by ext y; ring
      rw [h_neg, ← intervalIntegral.integral_add h_int_ddv h_int_dv]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le zero_le_one] at hy
      have hode : -deriv (deriv w₂) y = f y - w₂ y := by linarith [hw₂_ode y hy]
      dsimp [d, f_tilde]; rw [hdd_eq y, hode]; ring
    have hd_eq_ut := (hut_uniq d (deriv d) hd_c1.continuous.continuousOn hd0 hd1
      hd_lp hdd_lp (fun φ hφ _ hφ_sub => ibp_c1_tsupport_Ioo hd_c1 hφ hφ_sub) hd_sol).1 x hx
    have hu_x := hu_eq_u₁ x hx; dsimp [d, u₁] at hd_eq_ut hu_x; linarith
private noncomputable def truncDeriv (s : ℝ) : ℝ := max 0 (min s 1)
private noncomputable def truncG (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, truncDeriv s
private lemma continuous_truncDeriv : Continuous truncDeriv :=
  continuous_const.max (continuous_id.min continuous_const)
private lemma truncDeriv_nonneg (s : ℝ) : 0 ≤ truncDeriv s := le_max_left 0 (min s 1)
private lemma truncDeriv_le_one (s : ℝ) : truncDeriv s ≤ 1 := max_le zero_le_one (min_le_right s 1)
private lemma truncDeriv_of_nonpos {s : ℝ} (hs : s ≤ 0) : truncDeriv s = 0 :=
  max_eq_left (le_trans (min_le_left s 1) hs)
private lemma hasDerivAt_truncG (t : ℝ) : HasDerivAt truncG (truncDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_truncDeriv.intervalIntegrable 0 t)
    (continuous_truncDeriv.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_truncDeriv.continuousAt
private lemma hasDerivAt_truncG_shift (K t : ℝ) :
    HasDerivAt (fun s => truncG (s - K)) (truncDeriv (t - K)) t := by
  have h1 : HasDerivAt (fun s => s - K) 1 t := (hasDerivAt_id t).sub_const K
  have h2 := (hasDerivAt_truncG (t - K)).comp t h1; rwa [mul_one] at h2
private lemma lipschitzWith_truncG_shift (K : ℝ) :
    LipschitzWith 1 (fun t => truncG (t - K)) := by
  refine lipschitzWith_of_nnnorm_deriv_le
    (fun t => (hasDerivAt_truncG_shift K t).differentiableAt) fun t => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, (hasDerivAt_truncG_shift K t).deriv, Real.norm_eq_abs,
    abs_of_nonneg (truncDeriv_nonneg (t - K)), NNReal.coe_one]
  exact truncDeriv_le_one (t - K)
private lemma truncG_of_nonpos {t : ℝ} (ht : t ≤ 0) : truncG t = 0 := by
  refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_ge ht] at hs; exact truncDeriv_of_nonpos hs.2
private lemma truncG_nonneg (t : ℝ) : 0 ≤ truncG t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [truncG_of_nonpos ht]
  · exact intervalIntegral.integral_nonneg ht.le fun s _ => truncDeriv_nonneg s
private lemma truncG_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < truncG t := by
  by_contra hle; push Not at hle
  have hzero := eq_zero_on_Icc_of_nonneg_of_integral_nonpos ht
    continuous_truncDeriv.continuousOn (fun s _ => truncDeriv_nonneg s) hle
  let s₀ := min t 1; have hs₀_mem : s₀ ∈ Icc 0 t := ⟨le_min ht.le zero_le_one, min_le_left t 1⟩
  have hs₀_pos : 0 < s₀ := lt_min ht zero_lt_one
  have hs₀_val : truncDeriv s₀ = s₀ := by
    dsimp [truncDeriv, s₀]
    rw [min_eq_left (min_le_right t 1), max_eq_right (le_min ht.le zero_le_one)]
  linarith [hzero s₀ hs₀_mem]
private lemma mul_truncG_nonneg (t : ℝ) : 0 ≤ t * truncG t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [truncG_of_nonpos ht, mul_zero]
  · exact mul_nonneg ht.le (truncG_nonneg t)
private lemma nonpos_of_mul_truncG_eq_zero {t : ℝ} (h : t * truncG t = 0) : t ≤ 0 := by
  by_contra hgt; push Not at hgt; linarith [mul_pos hgt (truncG_pos_of_pos hgt)]
private lemma weak_solution_le_max {u u' f : ℝ → ℝ} {α β M : ℝ}
    (hu_cont : ContinuousOn u (Icc 0 1)) (hu0 : u 0 = α) (hu1 : u 1 = β)
    (hu : MemLp u 2 μI) (hu' : MemLp u' 2 μI) (hf : MemLp f 2 μI)
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Icc 0 1) → v 0 = 0 → v 1 = 0 → MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x)
    (hf_le : ∀ᵐ x ∂μI, f x ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x ≤ max α (max β M) := by
  let K : ℝ := max α (max β M); have hαK : α ≤ K := le_max_left _ _
  have hβK : β ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMK : M ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  let v : ℝ → ℝ := fun x => truncG (u x - K)
  let v' : ℝ → ℝ := fun x => truncDeriv (u x - K) * u' x
  have hv_cont : ContinuousOn v (Icc 0 1) :=
    (lipschitzWith_truncG_shift K).continuous.comp_continuousOn hu_cont
  have hv0 : v 0 = 0 := truncG_of_nonpos (by linarith [hu0, hαK])
  have hv1 : v 1 = 0 := truncG_of_nonpos (by linarith [hu1, hβK])
  have hv : MemLp v 2 μI := memLp_two_of_continuousOn hv_cont
  have hv' : MemLp v' 2 μI := by
    have hc_cont : ContinuousOn (fun x => truncDeriv (u x - K)) (Icc 0 1) :=
      continuous_truncDeriv.comp_continuousOn (hu_cont.sub continuousOn_const)
    have hc_lp := memLp_two_of_continuousOn hc_cont
    refine MemLp.mono' hu'.norm (hc_lp.aestronglyMeasurable.mul hu'.aestronglyMeasurable) ?_
    filter_upwards with x; dsimp [v']; rw [abs_mul, abs_of_nonneg (truncDeriv_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (truncDeriv_le_one _)
  obtain ⟨_, hu_ac, hu_deriv_ae⟩ :=
    eq_add_primitive0_of_weakDeriv hu_cont (integrable_of_memLp_two hu') hu_weak
  have hv_ac : AbsolutelyContinuousOnInterval v 0 1 :=
    (lipschitzWith_truncG_shift K).comp_absolutelyContinuousOnInterval hu_ac
  have hv_deriv_ae : ∀ᵐ x ∂μI, deriv v x = v' x := by
    have hu_diff_ae : ∀ᵐ x ∂μI, DifferentiableAt ℝ u x := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hu_ac.ae_differentiableAt] with x hx hx_mem
      apply hx; rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx_mem
    filter_upwards [hu_diff_ae, hu_deriv_ae] with x hx_diff hx_deriv
    have h_comp := (hasDerivAt_truncG_shift K (u x)).comp x hx_diff.hasDerivAt
    change HasDerivAt v (truncDeriv (u x - K) * deriv u x) x at h_comp
    rw [h_comp.deriv, hx_deriv]
  have hv_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x := by
    intro φ hφ _ _
    have hibp := hv_ac.integral_mul_deriv_eq_deriv_mul
      hφ.contDiffOn.absolutelyContinuousOnInterval
    rw [hv0, hv1, zero_mul, zero_mul, sub_self, zero_sub] at hibp; rw [hibp, neg_inj]
    refine integral_01_congr_ae ?_
    filter_upwards [hv_deriv_ae] with x hx using by rw [hx]
  have hsol := hu_sol v v' hv_cont hv0 hv1 hv hv' hv_weak
  have h_uKv := integral_sub_mul_of_memLp_two hu (memLp_const K) hv
  have h_fKv := integral_sub_mul_of_memLp_two hf (memLp_const K) hv
  have h_u'v'_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, u' x * v' x := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x _ => ?_; dsimp [v']
    have : u' x * (truncDeriv (u x - K) * u' x) = truncDeriv (u x - K) * (u' x) ^ 2 := by ring
    rw [this]; exact mul_nonneg (truncDeriv_nonneg _) (sq_nonneg _)
  have h_fKv_nonpos : ∫ x in (0 : ℝ)..1, (f x - K) * v x ≤ 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hf_le] with x hx
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (truncG_nonneg _)
  have h_uKv_nonpos : ∫ x in (0 : ℝ)..1, (u x - K) * v x ≤ 0 := by linarith
  have h_cont_prod : ContinuousOn (fun x => (u x - K) * v x) (Icc 0 1) :=
    (hu_cont.sub continuousOn_const).mul hv_cont
  have h_zero := eq_zero_on_Icc_of_nonneg_of_integral_nonpos zero_lt_one h_cont_prod
    (fun x _ => mul_truncG_nonneg (u x - K)) h_uKv_nonpos
  intro x hx; have hx0 : (u x - K) * truncG (u x - K) = 0 := h_zero x hx
  linarith [nonpos_of_mul_truncG_eq_zero hx0]

/-- **Theorem 8.19** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.5, printed p. 229; `Interval-Dirichlet-Maximum-Principle`).
Let `u ∈ H¹(0, 1)` be a weak solution of `-u'' + u = f` on `(0, 1)` with boundary values
`u 0 = α` and `u 1 = β`, where `f ∈ L²(0, 1)`.
1. If `f ≤ M` a.e. on `(0, 1)`, then `u x ≤ max α (max β M)` for all `x ∈ [0, 1]`.
2. If `m ≤ f` a.e. on `(0, 1)`, then `min α (min β m) ≤ u x` for all `x ∈ [0, 1]`. -/
theorem interval_dirichlet_maximum_principle {u u' f : ℝ → ℝ} {α β : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1)) (hu0 : u 0 = α) (hu1 : u 1 = β)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    (∀ M : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), f x ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ max α (max β M)) ∧
    (∀ m : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), m ≤ f x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, min α (min β m) ≤ u x) := by
  refine ⟨fun M hfM => weak_solution_le_max hu_cont hu0 hu1 hu hu' hf hu_weak hu_sol hfM, ?_⟩
  intro m hfm x hx
  have h_neg_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ y in (0 : ℝ)..1, (-u y) * deriv φ y = -∫ y in (0 : ℝ)..1, (-u' y) * φ y :=
    fun φ hφ hs hsub => by simp only [neg_mul, intervalIntegral.integral_neg, hu_weak φ hφ hs hsub]
  have h_neg_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Icc 0 1) → v 0 = 0 → v 1 = 0 → MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
        ∫ y in (0 : ℝ)..1, v y * deriv φ y = -∫ y in (0 : ℝ)..1, v' y * φ y) →
      (∫ y in (0 : ℝ)..1, (-u' y) * v' y) + (∫ y in (0 : ℝ)..1, (-u y) * v y) =
        ∫ y in (0 : ℝ)..1, (-f y) * v y := fun v v' hvc hv0 hv1 hv hv' hvw => by
    simp only [neg_mul, intervalIntegral.integral_neg]
    linarith [hu_sol v v' hvc hv0 hv1 hv hv' hvw]
  have hfm_neg : ∀ᵐ y ∂μI, -f y ≤ -m := by filter_upwards [hfm] with y hy using by linarith
  have hbound := weak_solution_le_max (α := -α) (β := -β) (M := -m)
    hu_cont.neg (by simp [hu0]) (by simp [hu1])
    hu.neg hu'.neg hf.neg h_neg_weak h_neg_sol hfm_neg x hx
  change -u x ≤ max (-α) (max (-β) (-m)) at hbound; rw [max_neg_neg, max_neg_neg] at hbound
  linarith

/-- **Corollary 8.20** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.5, printed p. 230; `Interval-Dirichlet-Comparison`).
Let `u ∈ H¹(0, 1)` be a weak solution of `-u'' + u = f` on `(0, 1)` with boundary values
`u 0 = α` and `u 1 = β`, where `f ∈ L²(0, 1)`.
1. If `α ≥ 0`, `β ≥ 0` and `f ≥ 0` a.e. on `(0, 1)`, then `u ≥ 0` on `[0, 1]`.
2. If `α = 0`, `β = 0` and `|f| ≤ M` a.e. on `(0, 1)`, then `|u x| ≤ M` for all `x ∈ [0, 1]`.
3. If `f = 0` a.e. on `(0, 1)`, then `|u x| ≤ max |α| |β|` for all `x ∈ [0, 1]`. -/
theorem interval_dirichlet_comparison {u u' f : ℝ → ℝ} {α β : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1)) (hu0 : u 0 = α) (hu1 : u 1 = β)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    (0 ≤ α → 0 ≤ β → (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), 0 ≤ f x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x) ∧
    (∀ M : ℝ, α = 0 → β = 0 → (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ M) ∧
    ((∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), f x = 0) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ max |α| |β|) := by
  obtain ⟨hmax, hmin⟩ :=
    interval_dirichlet_maximum_principle hu_cont hu0 hu1 hu hu' hf hu_weak hu_sol
  refine ⟨fun hα hβ hf0 x hx => le_trans (le_min hα (le_min hβ le_rfl)) (hmin 0 hf0 x hx), ?_, ?_⟩
  · intro M hα hβ hfM x hx
    have hM_nonneg : 0 ≤ M := by
      by_contra hlt
      have h_empty : {y | |f y| ≤ M} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
        change |f y| ≤ M at hy; linarith [abs_nonneg (f y)]
      have h_ae : μI {y | |f y| ≤ M}ᶜ = 0 := hfM
      rw [h_empty, Set.compl_empty, Measure.restrict_apply_univ, Real.volume_Ioo] at h_ae
      norm_num at h_ae
    have hf_upper : ∀ᵐ y ∂μI, f y ≤ M := by filter_upwards [hfM] with y hy using (abs_le.mp hy).2
    have hf_lower : ∀ᵐ y ∂μI, -M ≤ f y := by filter_upwards [hfM] with y hy using (abs_le.mp hy).1
    have hu_upper := hmax M hf_upper x hx; have hu_lower := hmin (-M) hf_lower x hx
    rw [hα, hβ, max_eq_right hM_nonneg, max_eq_right hM_nonneg] at hu_upper
    rw [hα, hβ, min_eq_right (neg_nonpos.mpr hM_nonneg),
      min_eq_right (neg_nonpos.mpr hM_nonneg)] at hu_lower
    exact abs_le.mpr ⟨hu_lower, hu_upper⟩
  · intro hf0 x hx
    let K := max |α| |β|; have hK_nonneg : 0 ≤ K := le_trans (abs_nonneg α) (le_max_left _ _)
    have hf_upper : ∀ᵐ y ∂μI, f y ≤ 0 := by filter_upwards [hf0] with y hy using hy.le
    have hf_lower : ∀ᵐ y ∂μI, 0 ≤ f y := by filter_upwards [hf0] with y hy using hy.symm.le
    have hu_upper := hmax 0 hf_upper x hx; have hu_lower := hmin 0 hf_lower x hx
    have hα_le : α ≤ K := le_trans (le_abs_self α) (le_max_left _ _)
    have hβ_le : β ≤ K := le_trans (le_abs_self β) (le_max_right _ _)
    have hα_ge : -K ≤ α := by linarith [neg_abs_le α, le_max_left |α| |β|]
    have hβ_ge : -K ≤ β := by linarith [neg_abs_le β, le_max_right |α| |β|]
    exact abs_le.mpr ⟨le_trans (le_min hα_ge (le_min hβ_ge (neg_nonpos.mpr hK_nonneg))) hu_lower,
      le_trans hu_upper (max_le hα_le (max_le hβ_le hK_nonneg))⟩

end PDEBase.Elliptic
end
