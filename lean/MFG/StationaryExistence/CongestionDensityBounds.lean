/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Domains.BoxIntegrationByParts
import PDEBase.SecondOrderTest
import AnalysisBase.Domains.TorusCellCalculus

/-!
# Density Bounds for Stationary Mean-Field Games with Congestion

This file formalizes Chapter 7, §7.2 (printed pp. 73–75) of Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (2016), for classical `C²` spatially periodic
solutions on the flat torus `𝕋ᵈ`:

- `MFG.StationaryExistence.congestion_u_linfty_bound`: Lemma 7.2, equation (7.3) (pp. 73–74),
  `‖u‖_{L^∞} ≤ ‖V‖_{L^∞}` via the second-order test at a global extremum.
- `MFG.StationaryExistence.congestion_m_unit_mass`: Lemma 7.2 (pp. 73–74), `∫ m = 1`.
- `MFG.StationaryExistence.stationary_fokker_planck_nonneg`: Lemma 7.2 (p. 74), nonnegativity of
  `m` via stationary adjoint duality (as in Proposition 4.3).
- `MFG.StationaryExistence.congestion_density_integral_identity`: Proposition 7.3, equation (7.4)
  (p. 74), the integral identity for `r > α`.
- `MFG.StationaryExistence.congestion_inv_density_bound`: Proposition 7.3 (pp. 74–75), uniform
  upper bound `1 / m ≤ C` depending only on `‖V‖_{L^∞}` and `α`.
-/

namespace MFG.StationaryExistence

open MeasureTheory Set Topology
open AnalysisBase.Sobolev.CylinderGreen (integral_partialDeriv_eq_zero_c1 periodic_cell_integration_by_parts_c1)
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell integral_one_euclideanCell contDiff_one_partialDeriv)

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private torus-calculus and measure helpers -/

private lemma shift_to_cell {d : ℕ} {f : E d → ℝ}
    (hf_per : AnalysisBase.Domains.IsPeriodic f) (x : E d) :
    ∃ y ∈ AnalysisBase.Domains.euclideanCell d, f y = f x := by
  let k : Fin d → ℤ := fun i => ⌈x i⌉ - 1
  let y : E d := x - WithLp.toLp 2 (fun i : Fin d => (k i : ℝ))
  have hy_mem : y ∈ AnalysisBase.Domains.euclideanCell d := by
    intro i
    change (x - WithLp.toLp 2 (fun j : Fin d => (k j : ℝ))) i ∈ Ioc (0 : ℝ) 1
    have hceil_le : x i ≤ (⌈x i⌉ : ℝ) := Int.le_ceil (x i)
    have hceil_lt : (⌈x i⌉ : ℝ) - 1 < x i := by
      have := Int.ceil_lt_add_one (x i)
      linarith
    simp only [PiLp.sub_apply, k, Int.cast_sub, Int.cast_one]
    exact ⟨by linarith, by linarith⟩
  have hy_eq : f y = f x := by
    have hper := hf_per k y
    have hadd : y + WithLp.toLp 2 (fun i : Fin d => (k i : ℝ)) = x := by
      dsimp only [y]; abel
    rw [hadd] at hper
    exact hper.symm
  exact ⟨y, hy_mem, hy_eq⟩

private lemma exists_global_max_periodic {d : ℕ} {f : E d → ℝ}
    (hf_cont : Continuous f) (hf_per : AnalysisBase.Domains.IsPeriodic f) :
    ∃ x₀ : E d, ∀ x, f x ≤ f x₀ := by
  let K : Set (E d) := {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
  have hne : K.Nonempty := ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x₀, _, hmax⟩ := (isCompact_closedCell d).exists_isMaxOn hne hf_cont.continuousOn
  refine ⟨x₀, fun x => ?_⟩
  obtain ⟨y, hy_cell, hy_eq⟩ := shift_to_cell hf_per x
  rw [← hy_eq]
  exact hmax (fun i => Ioc_subset_Icc_self (hy_cell i))

private lemma exists_global_min_periodic {d : ℕ} {f : E d → ℝ}
    (hf_cont : Continuous f) (hf_per : AnalysisBase.Domains.IsPeriodic f) :
    ∃ x₀ : E d, ∀ x, f x₀ ≤ f x := by
  obtain ⟨x₀, hmax⟩ := exists_global_max_periodic hf_cont.neg
    (fun k x => by simp [hf_per k x])
  refine ⟨x₀, fun x => ?_⟩
  have hx : -f x ≤ -f x₀ := hmax x
  linarith

private lemma partialDeriv_inv_rpow {d : ℕ} {m : E d → ℝ} {c p : ℝ}
    (hm : Differentiable ℝ m) (hm_pos : ∀ x, 0 < m x) (hc : c ≠ 0) (i : Fin d) (x : E d) :
    AnalysisBase.Domains.partialDeriv i (fun y => 1 / (c * m y ^ p)) x =
      (-p / c) * m x ^ (-p - 1) * AnalysisBase.Domains.partialDeriv i m x := by
  have hfun : (fun y => 1 / (c * m y ^ p)) = fun y => (1 / c) * m y ^ (-p) := by
    ext y
    rw [Real.rpow_neg (hm_pos y).le]
    field_simp [hc]
  rw [hfun]
  unfold AnalysisBase.Domains.partialDeriv
  have hd : HasDerivAt (fun z : ℝ => (1 / c) * z ^ (-p))
      ((1 / c) * ((-p) * m x ^ (-p - 1))) (m x) :=
    (Real.hasDerivAt_rpow_const (Or.inl (hm_pos x).ne')).const_mul (1 / c)
  have hc' := hd.comp_hasFDerivAt x (hm x).hasFDerivAt
  have hf' : fderiv ℝ (fun y => (1 / c) * m y ^ (-p)) x =
      ((1 / c) * ((-p) * m x ^ (-p - 1))) • fderiv ℝ m x := hc'.fderiv
  rw [hf', smul_apply, smul_eq_mul]
  ring

private lemma exists_pos_measure_open_subset_cell {d : ℕ} {f : E d → ℝ} {c : ℝ}
    (hf_cont : Continuous f) (hf_per : AnalysisBase.Domains.IsPeriodic f)
    {x₀ : E d} (hx₀ : c < f x₀) :
    ∃ U : Set (E d), IsOpen U ∧ U ⊆ AnalysisBase.Domains.euclideanCell d ∧
      0 < volume.real U ∧ ∀ x ∈ U, c < f x := by
  obtain ⟨y₀, hy₀_cell, hy₀_eq⟩ := shift_to_cell hf_per x₀
  have hy₀_gt : c < f y₀ := hy₀_eq.symm ▸ hx₀
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := y₀)) (f y₀ - c) (sub_pos.mpr hy₀_gt)
  let r₀ : ℝ := δ / ((d : ℝ) + 1)
  have hr₀_pos : 0 < r₀ := div_pos hδ_pos (by positivity)
  let U : Set (E d) := {y : E d | ∀ i : Fin d, y i ∈ Ioo (max 0 (y₀ i - r₀)) (y₀ i)}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin d,
        (fun y : E d => y i) ⁻¹' Ioo (max 0 (y₀ i - r₀)) (y₀ i) := by
      ext y; simp only [U, mem_iInter, mem_preimage]; rfl
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hU_sub : U ⊆ AnalysisBase.Domains.euclideanCell d := by
    intro y hy i
    have hi := hy i
    have hy0_le : y₀ i ≤ 1 := (hy₀_cell i).2
    have h0_le : 0 ≤ max 0 (y₀ i - r₀) := le_max_left _ _
    exact ⟨lt_of_le_of_lt h0_le hi.1, hi.2.le.trans hy0_le⟩
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun i : Fin d => (max 0 (y₀ i - r₀) + y₀ i) / 2), fun i => ?_⟩
    have hy0_pos : 0 < y₀ i := (hy₀_cell i).1
    have hlt : max 0 (y₀ i - r₀) < y₀ i := max_lt hy0_pos (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_fin : volume U < ⊤ := by
    have hsubK : U ⊆ {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} :=
      fun y hy i => Ioc_subset_Icc_self (hU_sub hy i)
    exact lt_of_le_of_lt (measure_mono hsubK) (isCompact_closedCell d).measure_lt_top
  have hU_real_pos : 0 < volume.real U := ENNReal.toReal_pos hU_pos.ne' hU_fin.ne
  refine ⟨U, hU_open, hU_sub, hU_real_pos, fun y hy => ?_⟩
  have hdist : dist y y₀ < δ := by
    rw [EuclideanSpace.dist_eq]
    have hsq : ∑ i : Fin d, dist (y i) (y₀ i) ^ 2 ≤ (d : ℝ) * r₀ ^ 2 := by
      calc ∑ i : Fin d, dist (y i) (y₀ i) ^ 2
          ≤ ∑ _i : Fin d, r₀ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := hy i
            have habs : |y i - y₀ i| ≤ r₀ := by
              rw [abs_le]
              exact ⟨by linarith [le_max_right 0 (y₀ i - r₀), hi.1], by linarith [hi.2]⟩
            rw [Real.dist_eq]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (d : ℝ) * r₀ ^ 2 := by simp
    have hlt_sq : (d : ℝ) * r₀ ^ 2 < δ ^ 2 := by
      dsimp only [r₀]
      rw [div_pow]
      have hd1 : 0 < ((d : ℝ) + 1) ^ 2 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hd1]
      have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hδ_pos]
    calc √(∑ i : Fin d, dist (y i) (y₀ i) ^ 2)
        < √(δ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (lt_of_le_of_lt hsq hlt_sq)
      _ = δ := Real.sqrt_sq hδ_pos.le
  have hf_dist := hball hdist
  rw [Real.dist_eq, abs_lt] at hf_dist
  linarith

/-! ### Lemma 7.2 (printed pp. 73–74) -/

/-- **GPV §7.2, Lemma 7.2, equation (7.3)** (printed pp. 73–74):
For a `C²` spatially periodic solution `u` of `u - Δu + |Du|² / (2 m^α) + V = 0` with
`|V| ≤ MV`, we have `|u x| ≤ MV` for all `x`. -/
theorem congestion_u_linfty_bound {d : ℕ} {α MV : ℝ}
    {u m V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_per : AnalysisBase.Domains.IsPeriodic u)
    (hV_bdd : ∀ x, |V x| ≤ MV)
    (hHJ : ∀ x,
      u x - (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x) +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / (2 * m x ^ α) + V x = 0) :
    ∀ x, |u x| ≤ MV := by
  obtain ⟨x_max, hmax⟩ := exists_global_max_periodic hu.continuous hu_per
  obtain ⟨x_min, hmin⟩ := exists_global_min_periodic hu.continuous hu_per
  have hu_max : u x_max ≤ MV := by
    have hloc : IsLocalMax u x_max := Filter.Eventually.of_forall hmax
    have hdu : ∀ i : Fin d, AnalysisBase.Domains.partialDeriv i u x_max = 0 := fun i =>
      PDEBase.partialDeriv_eq_zero_of_isLocalMax hloc i
    have hlap : (∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x_max) ≤ 0 :=
      PDEBase.sum_partialDeriv_partialDeriv_nonpos_of_isLocalMax hu hloc
    have heq := hHJ x_max
    simp_rw [hdu] at heq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_div, add_zero] at heq
    have hV := (abs_le.mp (hV_bdd x_max)).1
    linarith
  have hu_min : -MV ≤ u x_min := by
    have hloc : IsLocalMin u x_min := Filter.Eventually.of_forall hmin
    have hdu : ∀ i : Fin d, AnalysisBase.Domains.partialDeriv i u x_min = 0 := fun i => by
      have hmax' : IsLocalMax (fun y => -u y) x_min := hloc.neg
      have h0 := PDEBase.partialDeriv_eq_zero_of_isLocalMax hmax' i
      unfold AnalysisBase.Domains.partialDeriv at h0 ⊢
      rw [fderiv_fun_neg] at h0
      simp only [neg_apply, neg_eq_zero] at h0
      exact h0
    have hlap : 0 ≤ ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x_min :=
      PDEBase.sum_partialDeriv_partialDeriv_nonneg_of_isLocalMin hu hloc
    have heq := hHJ x_min
    simp_rw [hdu] at heq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_div, add_zero] at heq
    have hV := (abs_le.mp (hV_bdd x_min)).2
    linarith
  intro x
  rw [abs_le]
  exact ⟨hu_min.trans (hmin x), (hmax x).trans hu_max⟩

/-- **GPV §7.2, Lemma 7.2 (unit mass)** (printed pp. 73–74):
For `C²` spatially periodic `(u, m)` with `m > 0` solving `m - Δm - div(m^(1 - α) Du) = 1`,
we have `∫_{euclideanCell d} m x dx = 1`. -/
theorem congestion_m_unit_mass {d : ℕ} {α : ℝ}
    {u m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_per : AnalysisBase.Domains.IsPeriodic u)
    (hm : ContDiff ℝ 2 m) (hm_per : AnalysisBase.Domains.IsPeriodic m)
    (hm_pos : ∀ x, 0 < m x)
    (hFP : ∀ x,
      m x - (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x) = 1) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, m x) = 1 := by
  have hm_pow_cd : ContDiff ℝ 1 (fun y => m y ^ (1 - α)) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (Real.contDiffAt_rpow_const_of_ne (hm_pos y).ne').comp y
        (hm.of_le (by norm_num)).contDiffAt
  have hlap_i : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) = 0 :=
    fun i => integral_partialDeriv_eq_zero_c1
      (contDiff_one_partialDeriv hm i) (AnalysisBase.Domains.IsPeriodic.partialDeriv hm_per i) i
  have hdiv_i : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i
          (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x) = 0 := by
    intro i
    have hcd : ContDiff ℝ 1 (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) :=
      hm_pow_cd.mul (contDiff_one_partialDeriv hu i)
    have hper : AnalysisBase.Domains.IsPeriodic
        (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) := fun k y => by
      dsimp only
      rw [hm_per k y, AnalysisBase.Domains.IsPeriodic.partialDeriv hu_per i k y]
    exact integral_partialDeriv_eq_zero_c1 hcd hper i
  have hint_m : IntegrableOn m (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell hm.continuous
  have hint_lap_i : ∀ i : Fin d, IntegrableOn
      (fun x => AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((contDiff_one_partialDeriv hm i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hint_div_i : ∀ i : Fin d, IntegrableOn
      (fun x => AnalysisBase.Domains.partialDeriv i
        (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((hm_pow_cd.mul (contDiff_one_partialDeriv hu i)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)
  have hint_lap : IntegrableOn
      (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_lap_i i
  have hint_div : IntegrableOn
      (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
        (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_div_i i
  have hint_ml : IntegrableOn
      (fun x => m x - ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x)
      (AnalysisBase.Domains.euclideanCell d) := hint_m.sub hint_lap
  have hlap0 : (∫ x in AnalysisBase.Domains.euclideanCell d,
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ => hint_lap_i i]
    exact Finset.sum_eq_zero fun i _ => hlap_i i
  have hdiv0 : (∫ x in AnalysisBase.Domains.euclideanCell d,
      ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
        (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ => hint_div_i i]
    exact Finset.sum_eq_zero fun i _ => hdiv_i i
  have h1 : (∫ x in AnalysisBase.Domains.euclideanCell d,
      (m x - (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x))) = 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hFP)]
    exact integral_one_euclideanCell d
  rw [integral_sub hint_ml hint_div, integral_sub hint_m hint_lap, hlap0, hdiv0] at h1
  linarith

/-- **GPV §7.2, Lemma 7.2 (nonnegativity via stationary adjoint duality)** (printed p. 74):
If `m` is a `C²` periodic solution of `m - Δm - div(b m) = 1` and the stationary adjoint equation
`v - Δv + b · Dv = φ` admits `C²` periodic solutions for continuous periodic `φ ≥ 0`, then
`0 ≤ m x` for all `x`. -/
theorem stationary_fokker_planck_nonneg {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hm_per : AnalysisBase.Domains.IsPeriodic m)
    (hb : ContDiff ℝ 1 b) (hb_per : AnalysisBase.Domains.IsPeriodic b)
    (hFP : ∀ x,
      m x - (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 1)
    (hadj : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous φ → AnalysisBase.Domains.IsPeriodic φ → (∀ x, 0 ≤ φ x) →
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 2 v ∧ AnalysisBase.Domains.IsPeriodic v ∧
        ∀ x,
          v x - (∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i v) x) +
            (∑ i : Fin d, b x i * AnalysisBase.Domains.partialDeriv i v x) = φ x) :
    ∀ x, 0 ≤ m x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  let φ : E d → ℝ := fun x => max 0 (-m x)
  have hφ_cont : Continuous φ := continuous_const.max hm.continuous.neg
  have hφ_per : AnalysisBase.Domains.IsPeriodic φ := fun k x => by
    dsimp only [φ]; rw [hm_per k x]
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun _ => le_max_left _ _
  obtain ⟨v, hv, hv_per, hv_eq⟩ := hadj φ hφ_cont hφ_per hφ_nonneg
  -- Maximum principle for v: v ≥ 0 everywhere
  have hv_nonneg : ∀ x, 0 ≤ v x := by
    obtain ⟨x_min, hmin⟩ := exists_global_min_periodic hv.continuous hv_per
    have hloc : IsLocalMin v x_min := Filter.Eventually.of_forall hmin
    have hdv : ∀ i : Fin d, AnalysisBase.Domains.partialDeriv i v x_min = 0 := fun i => by
      have h0 := PDEBase.partialDeriv_eq_zero_of_isLocalMax hloc.neg i
      unfold AnalysisBase.Domains.partialDeriv at h0 ⊢
      rw [fderiv_fun_neg] at h0
      simp only [neg_apply, neg_eq_zero] at h0
      exact h0
    have hlap := PDEBase.sum_partialDeriv_partialDeriv_nonneg_of_isLocalMin hv hloc
    have heq := hv_eq x_min
    simp_rw [hdv, mul_zero, Finset.sum_const_zero, add_zero] at heq
    have hv0 : 0 ≤ v x_min := by linarith [hφ_nonneg x_min]
    exact fun x => hv0.trans (hmin x)
  -- Integration by parts: ∫ m * φ = ∫ v ≥ 0
  have hlap_ibp : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * v x) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        m x * AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i v) x := by
    intro i
    have h1 := periodic_cell_integration_by_parts_c1
      (contDiff_one_partialDeriv hm i) (hv.of_le (by norm_num))
      (AnalysisBase.Domains.IsPeriodic.partialDeriv hm_per i) hv_per i
    have h2 := periodic_cell_integration_by_parts_c1
      (hm.of_le (by norm_num)) (contDiff_one_partialDeriv hv i)
      hm_per (AnalysisBase.Domains.IsPeriodic.partialDeriv hv_per i) i
    linarith
  have hdiv_ibp : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x * v x) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        m x * (b x i * AnalysisBase.Domains.partialDeriv i v x)) := by
    intro i
    have hbm_cd : ContDiff ℝ 1 (fun y => b y i * m y) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb).mul (hm.of_le (by norm_num))
    have hbm_per : AnalysisBase.Domains.IsPeriodic (fun y => b y i * m y) := fun k y => by
      dsimp only; rw [hb_per k y, hm_per k y]
    have h1 := periodic_cell_integration_by_parts_c1
      hbm_cd (hv.of_le (by norm_num)) hbm_per hv_per i
    rw [h1]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  have hdual :
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x * φ x) =
      ∫ x in AnalysisBase.Domains.euclideanCell d, v x := by
    have hpt1 : ∀ x, m x * φ x =
        m x * v x -
        (∑ i : Fin d,
          m x * AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i v) x) +
        (∑ i : Fin d, m x * (b x i * AnalysisBase.Domains.partialDeriv i v x)) := fun x => by
      rw [← hv_eq x, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hpt2 : ∀ x, v x =
        m x * v x -
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * v x) -
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x * v x) := fun x => by
      have := congr_arg (· * v x) (hFP x)
      rw [one_mul, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul] at this
      exact this.symm
    have hint_mv : IntegrableOn (fun x => m x * v x) (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell (hm.continuous.mul hv.continuous)
    have hint_mlv_i : ∀ i : Fin d, IntegrableOn
        (fun x => m x *
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i v) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        (hm.continuous.mul
          (((contDiff_one_partialDeriv hv i).continuous_fderiv one_ne_zero).clm_apply
            continuous_const))
    have hint_mbv_i : ∀ i : Fin d, IntegrableOn
        (fun x => m x * (b x i * AnalysisBase.Domains.partialDeriv i v x))
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        (hm.continuous.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hb.continuous).mul
            (contDiff_one_partialDeriv hv i).continuous))
    have hint_lmv_i : ∀ i : Fin d, IntegrableOn
        (fun x =>
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * v x)
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((((contDiff_one_partialDeriv hm i).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).mul hv.continuous)
    have hint_bmv_i : ∀ i : Fin d, IntegrableOn
        (fun x => AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x * v x)
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        (((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb).mul
          (hm.of_le (by norm_num))).continuous_fderiv one_ne_zero |>.clm_apply
          continuous_const).mul hv.continuous)
    have hint_mlv : IntegrableOn
        (fun x => ∑ i : Fin d,
          m x * AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i v) x)
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_mlv_i i
    have hint_mbv : IntegrableOn
        (fun x => ∑ i : Fin d, m x * (b x i * AnalysisBase.Domains.partialDeriv i v x))
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_mbv_i i
    have hint_lmv : IntegrableOn
        (fun x => ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * v x)
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_lmv_i i
    have hint_bmv : IntegrableOn
        (fun x => ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x * v x)
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_bmv_i i
    have hint_mv_mlv : IntegrableOn
        (fun x => m x * v x - ∑ i : Fin d,
          m x * AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i v) x)
        (AnalysisBase.Domains.euclideanCell d) := hint_mv.sub hint_mlv
    have hint_mv_lmv : IntegrableOn
        (fun x => m x * v x - ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * v x)
        (AnalysisBase.Domains.euclideanCell d) := hint_mv.sub hint_lmv
    have hI1 : (∫ x in AnalysisBase.Domains.euclideanCell d, m x * φ x) =
        (∫ x in AnalysisBase.Domains.euclideanCell d, m x * v x) -
        (∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
          m x * AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i v) x) +
        (∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
          m x * (b x i * AnalysisBase.Domains.partialDeriv i v x)) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt1),
        integral_add hint_mv_mlv hint_mbv, integral_sub hint_mv hint_mlv,
        integral_finsetSum Finset.univ fun i _ => hint_mlv_i i,
        integral_finsetSum Finset.univ fun i _ => hint_mbv_i i]
    have hI2 : (∫ x in AnalysisBase.Domains.euclideanCell d, v x) =
        (∫ x in AnalysisBase.Domains.euclideanCell d, m x * v x) -
        (∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * v x) -
        (∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
          AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x * v x) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt2),
        integral_sub hint_mv_lmv hint_bmv, integral_sub hint_mv hint_lmv,
        integral_finsetSum Finset.univ fun i _ => hint_lmv_i i,
        integral_finsetSum Finset.univ fun i _ => hint_bmv_i i]
    rw [hI1, hI2]
    simp_rw [hlap_ibp, hdiv_ibp, Finset.sum_neg_distrib]
    ring
  have hge0 : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, m x * φ x := by
    rw [hdual]
    exact integral_nonneg hv_nonneg
  -- Contradiction: -(m * φ) ≥ 0 and -(m x₀ * φ x₀) = (m x₀)² > 0, so ∫ -(m * φ) > 0
  let g : E d → ℝ := fun x => -(m x * φ x)
  have hg_cont : Continuous g := (hm.continuous.mul hφ_cont).neg
  have hg_per : AnalysisBase.Domains.IsPeriodic g := fun k x => by
    dsimp only [g]; rw [hm_per k x, hφ_per k x]
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by
    dsimp only [g, φ]
    rcases le_total 0 (-m x) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; simp
  have hg_x0 : 0 < g x₀ := by
    dsimp only [g, φ]
    rw [max_eq_right (by linarith)]
    nlinarith
  obtain ⟨U, hU_open, hU_sub, hU_pos, hU_gt⟩ :=
    exists_pos_measure_open_subset_cell hg_cont hg_per (x₀ := x₀) (c := g x₀ / 2) (by linarith)
  have hint_g : IntegrableOn g (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell hg_cont
  have hpos_int : 0 < ∫ x in AnalysisBase.Domains.euclideanCell d, g x := by
    have h1 : (g x₀ / 2) * volume.real U ≤ ∫ x in U, g x := by
      have hU_fin : volume U < ⊤ := by
        have hsubK : U ⊆ {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} :=
          fun y hy i => Ioc_subset_Icc_self (hU_sub hy i)
        exact lt_of_le_of_lt (measure_mono hsubK) (isCompact_closedCell d).measure_lt_top
      have hc_int : IntegrableOn (fun _ : E d => g x₀ / 2) U :=
        integrableOn_const hU_fin.ne
      have hle := setIntegral_mono_on hc_int (hint_g.mono_set hU_sub) hU_open.measurableSet
        fun x hx => (hU_gt x hx).le
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
      exact hle
    have h2 : (∫ x in U, g x) ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, g x :=
      setIntegral_mono_set hint_g (Filter.Eventually.of_forall hg_nonneg)
        (Filter.Eventually.of_forall hU_sub)
    have h3 : 0 < (g x₀ / 2) * volume.real U := mul_pos (by linarith) hU_pos
    linarith
  have hneg_eq : (∫ x in AnalysisBase.Domains.euclideanCell d, g x) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d, m x * φ x) := integral_neg _
  linarith

/-! ### Proposition 7.3 (printed pp. 74–75) -/

/-- **GPV §7.2, Proposition 7.3, equation (7.4)** (printed p. 74):
For `0 < α < 1`, `r > α`, and a `C²` spatially periodic positive solution `(u, m)` of (7.2)
with continuous `V`, the integral identity (7.4) holds over `euclideanCell d`. -/
theorem congestion_density_integral_identity {d : ℕ} {α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : α < r)
    {u m V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_per : AnalysisBase.Domains.IsPeriodic u)
    (hm : ContDiff ℝ 2 m) (hm_per : AnalysisBase.Domains.IsPeriodic m)
    (hm_pos : ∀ x, 0 < m x) (hV_cont : Continuous V)
    (hHJ : ∀ x,
      u x - (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x) +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / (2 * m x ^ α) + V x = 0)
    (hFP : ∀ x,
      m x - (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x) = 1) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, 1 / ((r + 1 - α) * m x ^ (r + 1 - α))) +
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) /
          (2 * r * m x ^ (r + α))) +
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i m x) ^ 2) /
          (m x ^ (r + 2 - α))) =
    ∫ x in AnalysisBase.Domains.euclideanCell d,
      (-V x / (r * m x ^ r) - u x / (r * m x ^ r) + 1 / ((r + 1 - α) * m x ^ (r - α))) := by
  have hr0 : 0 < r := lt_trans hα0 hr
  have hr1α : 0 < r + 1 - α := by linarith
  let w₁ : E d → ℝ := fun x => 1 / (r * m x ^ r)
  let w₂ : E d → ℝ := fun x => 1 / ((r + 1 - α) * m x ^ (r + 1 - α))
  have hw₁_cd : ContDiff ℝ 1 w₁ :=
    contDiff_iff_contDiffAt.mpr fun x =>
      contDiffAt_const.div
        (contDiffAt_const.mul
          ((Real.contDiffAt_rpow_const_of_ne (hm_pos x).ne').comp x
            (hm.of_le (by norm_num)).contDiffAt))
        (mul_ne_zero hr0.ne' (Real.rpow_pos_of_pos (hm_pos x) r).ne')
  have hw₂_cd : ContDiff ℝ 1 w₂ :=
    contDiff_iff_contDiffAt.mpr fun x =>
      contDiffAt_const.div
        (contDiffAt_const.mul
          ((Real.contDiffAt_rpow_const_of_ne (hm_pos x).ne').comp x
            (hm.of_le (by norm_num)).contDiffAt))
        (mul_ne_zero hr1α.ne' (Real.rpow_pos_of_pos (hm_pos x) _).ne')
  have hw₁_per : AnalysisBase.Domains.IsPeriodic w₁ := fun k x => by
    dsimp only [w₁]; rw [hm_per k x]
  have hw₂_per : AnalysisBase.Domains.IsPeriodic w₂ := fun k x => by
    dsimp only [w₂]; rw [hm_per k x]
  have hm_pow_cd : ContDiff ℝ 1 (fun y => m y ^ (1 - α)) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (Real.contDiffAt_rpow_const_of_ne (hm_pos y).ne').comp y
        (hm.of_le (by norm_num)).contDiffAt
  -- Integration by parts for the three second-order terms
  have hibp_u : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x * w₁ x) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i u x * AnalysisBase.Domains.partialDeriv i m x /
          m x ^ (r + 1) := by
    intro i
    rw [periodic_cell_integration_by_parts_c1
      (contDiff_one_partialDeriv hu i) hw₁_cd (AnalysisBase.Domains.IsPeriodic.partialDeriv hu_per i) hw₁_per i,
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hdw := partialDeriv_inv_rpow (p := r) (hm.differentiable (by norm_num)) hm_pos hr0.ne' i x
    dsimp only [w₁]
    rw [hdw]
    have hpow : m x ^ (-r - 1) = (m x ^ (r + 1))⁻¹ := by
      rw [← Real.rpow_neg (hm_pos x).le]; congr 1; ring
    rw [hpow]
    field_simp [hr0.ne', (Real.rpow_pos_of_pos (hm_pos x) (r + 1)).ne']
  have hibp_div : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i
          (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x * w₂ x) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i u x * AnalysisBase.Domains.partialDeriv i m x /
          m x ^ (r + 1) := by
    intro i
    have hcd : ContDiff ℝ 1 (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) :=
      hm_pow_cd.mul (contDiff_one_partialDeriv hu i)
    have hper : AnalysisBase.Domains.IsPeriodic
        (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) := fun k y => by
      dsimp only; rw [hm_per k y, AnalysisBase.Domains.IsPeriodic.partialDeriv hu_per i k y]
    rw [periodic_cell_integration_by_parts_c1 hcd hw₂_cd hper hw₂_per i, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hdw := partialDeriv_inv_rpow (p := r + 1 - α)
      (hm.differentiable (by norm_num)) hm_pos hr1α.ne' i x
    dsimp only [w₂]
    rw [hdw]
    have hpow : m x ^ (1 - α) * m x ^ (-(r + 1 - α) - 1) = (m x ^ (r + 1))⁻¹ := by
      rw [← Real.rpow_add (hm_pos x), ← Real.rpow_neg (hm_pos x).le]
      congr 1; ring
    have h1 : -(m x ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u x *
        (-(r + 1 - α) / (r + 1 - α) * m x ^ (-(r + 1 - α) - 1) *
          AnalysisBase.Domains.partialDeriv i m x)) =
        ((r + 1 - α) / (r + 1 - α)) *
          (m x ^ (1 - α) * m x ^ (-(r + 1 - α) - 1)) *
          (AnalysisBase.Domains.partialDeriv i u x * AnalysisBase.Domains.partialDeriv i m x) := by
      ring
    rw [h1, div_self hr1α.ne', one_mul, hpow, div_eq_inv_mul]
  have hibp_m : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * w₂ x) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        (AnalysisBase.Domains.partialDeriv i m x) ^ 2 / m x ^ (r + 2 - α) := by
    intro i
    rw [periodic_cell_integration_by_parts_c1
      (contDiff_one_partialDeriv hm i) hw₂_cd (AnalysisBase.Domains.IsPeriodic.partialDeriv hm_per i) hw₂_per i,
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hdw := partialDeriv_inv_rpow (p := r + 1 - α)
      (hm.differentiable (by norm_num)) hm_pos hr1α.ne' i x
    dsimp only [w₂]
    rw [hdw]
    have hpow : m x ^ (-(r + 1 - α) - 1) = (m x ^ (r + 2 - α))⁻¹ := by
      rw [← Real.rpow_neg (hm_pos x).le]; congr 1; ring
    rw [hpow]
    field_simp [hr1α.ne', (Real.rpow_pos_of_pos (hm_pos x) (r + 2 - α)).ne']
  -- Combine equation 1 * w₁ - equation 2 * w₂ = -w₂
  have hcomb : ∀ x : E d,
      w₂ x +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / (2 * r * m x ^ (r + α)) +
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * w₂ x) =
      (-V x / (r * m x ^ r) - u x / (r * m x ^ r) + 1 / ((r + 1 - α) * m x ^ (r - α))) +
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x * w₁ x) -
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x * w₂ x) := by
    intro x
    have h1 := congr_arg (· * w₁ x) (hHJ x)
    have h2 := congr_arg (· * w₂ x) (hFP x)
    have hm_r : m x ^ r ≠ 0 := (Real.rpow_pos_of_pos (hm_pos x) r).ne'
    have hm_α : m x ^ α ≠ 0 := (Real.rpow_pos_of_pos (hm_pos x) α).ne'
    have hgrad_u :
        ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / (2 * m x ^ α)) * w₁ x =
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) /
          (2 * r * m x ^ (r + α)) := by
      dsimp only [w₁]
      rw [Real.rpow_add (hm_pos x)]
      field_simp [hr0.ne', hm_r, hm_α]
    have hm_term : m x * w₂ x = 1 / ((r + 1 - α) * m x ^ (r - α)) := by
      dsimp only [w₂]
      have hpow : m x ^ (r + 1 - α) = m x * m x ^ (r - α) := by
        calc m x ^ (r + 1 - α) = m x ^ (1 + (r - α)) := by congr 1; ring
          _ = m x ^ (1 : ℝ) * m x ^ (r - α) := Real.rpow_add (hm_pos x) _ _
          _ = m x * m x ^ (r - α) := by rw [Real.rpow_one]
      rw [hpow]
      field_simp [hr1α.ne', (hm_pos x).ne', (Real.rpow_pos_of_pos (hm_pos x) (r - α)).ne']
    have hu_w1 : u x * w₁ x = u x / (r * m x ^ r) := by dsimp only [w₁]; ring
    have hV_w1 : V x * w₁ x = V x / (r * m x ^ r) := by dsimp only [w₁]; ring
    have hnegV : -V x / (r * m x ^ r) = -(V x / (r * m x ^ r)) := neg_div _ _
    rw [zero_mul, add_mul, add_mul, sub_mul, Finset.sum_mul, hgrad_u, hu_w1, hV_w1] at h1
    rw [one_mul, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, hm_term] at h2
    rw [hnegV]
    linarith
  -- Integrate hcomb over euclideanCell d
  have hint_w2 : IntegrableOn w₂ (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell hw₂_cd.continuous
  have hint_gu : IntegrableOn
      (fun x => (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) /
        (2 * r * m x ^ (r + α)))
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((continuous_finsetSum Finset.univ fun i _ =>
        (contDiff_one_partialDeriv hu i).continuous.pow 2).div
        (continuous_const.mul (hm.continuous.rpow_const fun x => Or.inl (hm_pos x).ne'))
        fun x => mul_ne_zero (by positivity) (Real.rpow_pos_of_pos (hm_pos x) _).ne')
  have hint_lm_i : ∀ i : Fin d, IntegrableOn
      (fun x =>
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * w₂ x)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((((contDiff_one_partialDeriv hm i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul hw₂_cd.continuous)
  have hint_gm_i : ∀ i : Fin d, IntegrableOn
      (fun x => (AnalysisBase.Domains.partialDeriv i m x) ^ 2 / m x ^ (r + 2 - α))
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((contDiff_one_partialDeriv hm i).continuous.pow 2).div
        (hm.continuous.rpow_const fun x => Or.inl (hm_pos x).ne')
        fun x => (Real.rpow_pos_of_pos (hm_pos x) _).ne')
  have hint_lu_i : ∀ i : Fin d, IntegrableOn
      (fun x =>
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x * w₁ x)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((((contDiff_one_partialDeriv hu i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul hw₁_cd.continuous)
  have hint_div_i : ∀ i : Fin d, IntegrableOn
      (fun x => AnalysisBase.Domains.partialDeriv i
        (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x * w₂ x)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((((hm_pow_cd.mul (contDiff_one_partialDeriv hu i)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul hw₂_cd.continuous)
  have hint_rhs : IntegrableOn
      (fun x => -V x / (r * m x ^ r) - u x / (r * m x ^ r) +
        1 / ((r + 1 - α) * m x ^ (r - α)))
      (AnalysisBase.Domains.euclideanCell d) := by
    refine AnalysisBase.Domains.integrableOn_euclideanCell ?_
    have h1 : Continuous (fun x => -V x / (r * m x ^ r)) :=
      hV_cont.neg.div
        (continuous_const.mul (hm.continuous.rpow_const fun x => Or.inl (hm_pos x).ne'))
        fun x => mul_ne_zero hr0.ne' (Real.rpow_pos_of_pos (hm_pos x) r).ne'
    have h2 : Continuous (fun x => u x / (r * m x ^ r)) :=
      hu.continuous.div
        (continuous_const.mul (hm.continuous.rpow_const fun x => Or.inl (hm_pos x).ne'))
        fun x => mul_ne_zero hr0.ne' (Real.rpow_pos_of_pos (hm_pos x) r).ne'
    have h3 : Continuous (fun x => 1 / ((r + 1 - α) * m x ^ (r - α))) :=
      continuous_const.div
        (continuous_const.mul (hm.continuous.rpow_const fun x => Or.inl (hm_pos x).ne'))
        fun x => mul_ne_zero hr1α.ne' (Real.rpow_pos_of_pos (hm_pos x) _).ne'
    exact (h1.sub h2).add h3
  have hint_lm : IntegrableOn
      (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * w₂ x)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_lm_i i
  have hint_lu : IntegrableOn
      (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x * w₁ x)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_lu_i i
  have hint_div : IntegrableOn
      (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
        (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x * w₂ x)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_div_i i
  have hint_w2_gu : IntegrableOn
      (fun x => w₂ x +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / (2 * r * m x ^ (r + α)))
      (AnalysisBase.Domains.euclideanCell d) := hint_w2.add hint_gu
  have hint_rhs_lu : IntegrableOn
      (fun x => (-V x / (r * m x ^ r) - u x / (r * m x ^ r) +
        1 / ((r + 1 - α) * m x ^ (r - α))) +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x * w₁ x)
      (AnalysisBase.Domains.euclideanCell d) := hint_rhs.add hint_lu
  have hI := integral_congr_ae (μ := volume.restrict (AnalysisBase.Domains.euclideanCell d))
    (Filter.Eventually.of_forall hcomb)
  rw [integral_add hint_w2_gu hint_lm, integral_add hint_w2 hint_gu,
    integral_sub hint_rhs_lu hint_div, integral_add hint_rhs hint_lu,
    integral_finsetSum Finset.univ fun i _ => hint_lm_i i,
    integral_finsetSum Finset.univ fun i _ => hint_lu_i i,
    integral_finsetSum Finset.univ fun i _ => hint_div_i i] at hI
  simp_rw [hibp_m, hibp_u, hibp_div] at hI
  have hgm_sum :
      (∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
        (AnalysisBase.Domains.partialDeriv i m x) ^ 2 / m x ^ (r + 2 - α)) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i m x) ^ 2) / m x ^ (r + 2 - α) := by
    rw [← integral_finsetSum Finset.univ fun i _ => hint_gm_i i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Finset.sum_div]
  rw [hgm_sum] at hI
  linarith

private lemma congestion_young_pointwise {α MV r m_val u_val V_val : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hMV : 0 ≤ MV) (hr1 : 1 ≤ r)
    (hm_pos : 0 < m_val) (hV : |V_val| ≤ MV) (hu : |u_val| ≤ MV) :
    (r + 1 - α) *
        (-V_val / (r * m_val ^ r) - u_val / (r * m_val ^ r) +
          1 / ((r + 1 - α) * m_val ^ (r - α))) ≤
      (1 / 2) * (1 / m_val) ^ (r + 1 - α) +
        ((16 * MV + 4) ^ (1 / (1 - α)) + 4) ^ (r + 1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  have hr0 : 0 < r := by linarith
  have hp : 0 < r + 1 - α := by linarith
  set C₀ : ℝ := (16 * MV + 4) ^ (1 / (1 - α)) + 4
  have hC₀_pos : 0 < C₀ := by
    have : 0 < (16 * MV + 4) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  set z : ℝ := 1 / m_val
  have hz : 0 < z := one_div_pos.mpr hm_pos
  have hzp : ∀ q : ℝ, z ^ q = 1 / m_val ^ q := fun q => by
    dsimp only [z]
    rw [one_div, Real.inv_rpow hm_pos.le, one_div]
  have hV_le : -V_val ≤ MV := by linarith [(abs_le.mp hV).1]
  have hu_le : -u_val ≤ MV := by linarith [(abs_le.mp hu).1]
  have hratio : (r + 1 - α) / r ≤ 2 := by rw [div_le_iff₀ hr0]; linarith
  have hterm1_le : (r + 1 - α) * (-V_val / (r * m_val ^ r) - u_val / (r * m_val ^ r)) ≤
      4 * MV * z ^ r := by
    have h1 : -V_val / (r * m_val ^ r) - u_val / (r * m_val ^ r) =
        (-V_val - u_val) / (r * m_val ^ r) := by ring
    rw [h1, hzp r]
    have h2 : (-V_val - u_val) ≤ 2 * MV := by linarith
    have h3 : (r + 1 - α) * ((-V_val - u_val) / (r * m_val ^ r)) ≤
        (r + 1 - α) * ((2 * MV) / (r * m_val ^ r)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h2 (mul_nonneg hr0.le (Real.rpow_pos_of_pos hm_pos r).le))
        hp.le
    have h4 : (r + 1 - α) * ((2 * MV) / (r * m_val ^ r)) =
        ((r + 1 - α) / r) * (2 * MV * (1 / m_val ^ r)) := by
      field_simp [hr0.ne', (Real.rpow_pos_of_pos hm_pos r).ne']
    have h5 : ((r + 1 - α) / r) * (2 * MV * (1 / m_val ^ r)) ≤
        2 * (2 * MV * (1 / m_val ^ r)) :=
      mul_le_mul_of_nonneg_right hratio
        (mul_nonneg (mul_nonneg zero_le_two hMV)
          (div_nonneg zero_le_one (Real.rpow_pos_of_pos hm_pos r).le))
    linarith
  have hterm2_eq : (r + 1 - α) * (1 / ((r + 1 - α) * m_val ^ (r - α))) = z ^ (r - α) := by
    rw [hzp (r - α)]
    field_simp [hp.ne', (Real.rpow_pos_of_pos hm_pos (r - α)).ne']
  have hy1 : 4 * MV * z ^ r ≤
      (1 / 4) * z ^ (r + 1 - α) + ((16 * MV + 4) ^ (1 / (1 - α))) ^ (r + 1 - α) := by
    let w₁ : ℝ := r / (r + 1 - α)
    let w₂ : ℝ := (1 - α) / (r + 1 - α)
    have hw1 : 0 ≤ w₁ := div_nonneg hr0.le hp.le
    have hw2 : 0 < w₂ := div_pos h1α hp
    have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hp.ne']; ring
    have hK_pos : 0 < 16 * MV + 4 := by linarith
    have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2.le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Real.rpow_pos_of_pos hz (r + 1 - α)).le)
      (Real.rpow_pos_of_pos hK_pos ((r + 1 - α) / (1 - α))).le hwsum
    have hlhs : ((1 / 4) * z ^ (r + 1 - α)) ^ w₁ *
        ((16 * MV + 4) ^ ((r + 1 - α) / (1 - α))) ^ w₂ =
        (1 / 4) ^ w₁ * (16 * MV + 4) * z ^ r := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hz _).le,
        ← Real.rpow_mul hz.le, ← Real.rpow_mul hK_pos.le]
      have he1 : (r + 1 - α) * w₁ = r := mul_div_cancel₀ r hp.ne'
      have he2 : (r + 1 - α) / (1 - α) * w₂ = 1 := by
        dsimp only [w₂]; field_simp [h1α.ne', hp.ne']
      rw [he1, he2, Real.rpow_one]; ring
    have h4w1 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ w₁ := by
      have hw1_le : w₁ ≤ 1 := by dsimp only [w₁]; exact (div_le_one hp).mpr (by linarith)
      conv_lhs => rw [← Real.rpow_one (1 / 4 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hw1_le
    have hcmp : 4 * MV * z ^ r ≤ (1 / 4) ^ w₁ * (16 * MV + 4) * z ^ r := by
      have h1 : 4 * MV ≤ (1 / 4) ^ w₁ * (16 * MV + 4) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hz r).le
    have hw1_bound : w₁ * ((1 / 4) * z ^ (r + 1 - α)) ≤ (1 / 4) * z ^ (r + 1 - α) := by
      have hw1_le : w₁ ≤ 1 := by dsimp only [w₁]; exact (div_le_one hp).mpr (by linarith)
      have hnn : 0 ≤ (1 / 4) * z ^ (r + 1 - α) :=
        mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hz _).le
      nlinarith
    have hw2_bound : w₂ * (16 * MV + 4) ^ ((r + 1 - α) / (1 - α)) ≤
        ((16 * MV + 4) ^ (1 / (1 - α))) ^ (r + 1 - α) := by
      have hw2_le : w₂ ≤ 1 := by dsimp only [w₂]; exact (div_le_one hp).mpr (by linarith)
      rw [← Real.rpow_mul hK_pos.le, one_div_mul_eq_div]
      have hnn : 0 ≤ (16 * MV + 4) ^ ((r + 1 - α) / (1 - α)) :=
        (Real.rpow_pos_of_pos hK_pos _).le
      nlinarith
    rw [hlhs] at ham
    linarith
  have hy2 : z ^ (r - α) ≤ (1 / 4) * z ^ (r + 1 - α) + (4 : ℝ) ^ (r + 1 - α) := by
    let v₁ : ℝ := (r - α) / (r + 1 - α)
    let v₂ : ℝ := 1 / (r + 1 - α)
    have hv1 : 0 ≤ v₁ := div_nonneg (by linarith) hp.le
    have hv2 : 0 < v₂ := div_pos one_pos hp
    have hvsum : v₁ + v₂ = 1 := by dsimp only [v₁, v₂]; field_simp [hp.ne']; ring
    have ham := Real.geom_mean_le_arith_mean2_weighted hv1 hv2.le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Real.rpow_pos_of_pos hz (r + 1 - α)).le)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (r + 1 - α)).le hvsum
    have hlhs : ((1 / 4) * z ^ (r + 1 - α)) ^ v₁ * ((4 : ℝ) ^ (r + 1 - α)) ^ v₂ =
        (1 / 4) ^ v₁ * 4 * z ^ (r - α) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hz _).le,
        ← Real.rpow_mul hz.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have he1 : (r + 1 - α) * v₁ = r - α := mul_div_cancel₀ (r - α) hp.ne'
      have he2 : (r + 1 - α) * v₂ = 1 := mul_one_div_cancel hp.ne'
      rw [he1, he2, Real.rpow_one]; ring
    have h4v1 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ v₁ := by
      have hv1_le : v₁ ≤ 1 := by dsimp only [v₁]; exact (div_le_one hp).mpr (by linarith)
      conv_lhs => rw [← Real.rpow_one (1 / 4 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hv1_le
    have hcmp : z ^ (r - α) ≤ (1 / 4) ^ v₁ * 4 * z ^ (r - α) := by
      have h1 : 1 ≤ (1 / 4 : ℝ) ^ v₁ * 4 := by linarith
      have := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hz (r - α)).le
      simpa using this
    have hv1_bound : v₁ * ((1 / 4) * z ^ (r + 1 - α)) ≤ (1 / 4) * z ^ (r + 1 - α) := by
      have hv1_le : v₁ ≤ 1 := by dsimp only [v₁]; exact (div_le_one hp).mpr (by linarith)
      have hnn : 0 ≤ (1 / 4) * z ^ (r + 1 - α) :=
        mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hz _).le
      nlinarith
    have hv2_bound : v₂ * (4 : ℝ) ^ (r + 1 - α) ≤ (4 : ℝ) ^ (r + 1 - α) := by
      have hv2_le : v₂ ≤ 1 := by dsimp only [v₂]; exact (div_le_one hp).mpr (by linarith)
      have hnn : 0 ≤ (4 : ℝ) ^ (r + 1 - α) := (Real.rpow_pos_of_pos (by norm_num) _).le
      nlinarith
    rw [hlhs] at ham
    linarith
  have hC_sum : ((16 * MV + 4) ^ (1 / (1 - α))) ^ (r + 1 - α) + (4 : ℝ) ^ (r + 1 - α) ≤
      C₀ ^ (r + 1 - α) := by
    set a : ℝ := (16 * MV + 4) ^ (1 / (1 - α))
    have ha : 0 < a := Real.rpow_pos_of_pos (by linarith) _
    have hC0_eq : a + 4 = C₀ := rfl
    have h1 : a / C₀ ≤ 1 := (div_le_one hC₀_pos).mpr (by linarith)
    have h2 : 4 / C₀ ≤ 1 := (div_le_one hC₀_pos).mpr (by linarith)
    have hp1 : 1 ≤ r + 1 - α := by linarith
    have ha_le : (a / C₀) ^ (r + 1 - α) ≤ a / C₀ := by
      conv_rhs => rw [← Real.rpow_one (a / C₀)]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos ha hC₀_pos) h1 hp1
    have h4_le : (4 / C₀) ^ (r + 1 - α) ≤ 4 / C₀ := by
      conv_rhs => rw [← Real.rpow_one (4 / C₀)]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos (by norm_num) hC₀_pos) h2 hp1
    have hsum : (a / C₀) ^ (r + 1 - α) + (4 / C₀) ^ (r + 1 - α) ≤ 1 := by
      have : a / C₀ + 4 / C₀ = 1 := by
        rw [← add_div, hC0_eq, div_self hC₀_pos.ne']
      linarith
    rw [Real.div_rpow ha.le hC₀_pos.le, Real.div_rpow (by norm_num) hC₀_pos.le,
      ← add_div, div_le_one (Real.rpow_pos_of_pos hC₀_pos _)] at hsum
    exact hsum
  have hsplit : (r + 1 - α) *
      (-V_val / (r * m_val ^ r) - u_val / (r * m_val ^ r) +
        1 / ((r + 1 - α) * m_val ^ (r - α))) =
      (r + 1 - α) * (-V_val / (r * m_val ^ r) - u_val / (r * m_val ^ r)) +
      (r + 1 - α) * (1 / ((r + 1 - α) * m_val ^ (r - α))) := by ring
  rw [hsplit, hterm2_eq]
  linarith

/-- **GPV §7.2, Proposition 7.3** (printed pp. 74–75):
For `0 < α < 1` and `MV ≥ 0`, there exists `C > 0` (depending only on `MV` and `α`) such that
any `C²` spatially periodic positive solution `(u, m)` of (7.2) with `|V| ≤ MV` satisfies
`1 / m x ≤ C` for all `x`. -/
theorem congestion_inv_density_bound {d : ℕ} {α MV : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hMV : 0 ≤ MV) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u m V : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiff ℝ 2 u → AnalysisBase.Domains.IsPeriodic u →
        ContDiff ℝ 2 m → AnalysisBase.Domains.IsPeriodic m →
        (∀ x, 0 < m x) → Continuous V → (∀ x, |V x| ≤ MV) →
        (∀ x,
          u x - (∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x) +
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) /
              (2 * m x ^ α) + V x = 0) →
        (∀ x,
          m x - (∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
              (fun y => m y ^ (1 - α) * AnalysisBase.Domains.partialDeriv i u y) x) = 1) →
        ∀ x, 1 / m x ≤ C := by
  have h1α : 0 < 1 - α := by linarith
  let C₀ : ℝ := (16 * MV + 4) ^ (1 / (1 - α)) + 4
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    have : 0 < (16 * MV + 4) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  refine ⟨C₀, hC₀_pos, fun {u} {m} {V} hu hu_per hm hm_per hm_pos hV_cont hV_bdd hHJ hFP => ?_⟩
  have hu_bdd : ∀ x, |u x| ≤ MV := congestion_u_linfty_bound hu hu_per hV_bdd hHJ
  -- Uniform L^p bound for all r ≥ 1: ∫ (1 / m)^(r + 1 - α) ≤ 2 * C₀^(r + 1 - α)
  have hLp : ∀ r : ℝ, 1 ≤ r →
      (∫ x in AnalysisBase.Domains.euclideanCell d, (1 / m x) ^ (r + 1 - α)) ≤
        2 * C₀ ^ (r + 1 - α) := by
    intro r hr1
    have hrα : α < r := lt_of_lt_of_le hα1 hr1
    have hr0 : 0 < r := by linarith
    have hp : 0 < r + 1 - α := by linarith
    have hid := congestion_density_integral_identity hα0 hα1 hrα hu hu_per hm hm_per hm_pos
      hV_cont hHJ hFP
    have hgu_nn : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) /
          (2 * r * m x ^ (r + α)) :=
      integral_nonneg fun x => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (hm_pos x) _).le)
    have hgm_nn : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i m x) ^ 2) /
          (m x ^ (r + 2 - α)) :=
      integral_nonneg fun x => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Real.rpow_pos_of_pos (hm_pos x) _).le
    have hle1 :
        (∫ x in AnalysisBase.Domains.euclideanCell d, 1 / ((r + 1 - α) * m x ^ (r + 1 - α))) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (-V x / (r * m x ^ r) - u x / (r * m x ^ r) + 1 / ((r + 1 - α) * m x ^ (r - α))) := by
      linarith
    -- Multiply both sides by (r + 1 - α) > 0 and bound pointwise by (1/2) z^p + C₀^p
    have hpt : ∀ x : E d,
        (r + 1 - α) *
          (-V x / (r * m x ^ r) - u x / (r * m x ^ r) + 1 / ((r + 1 - α) * m x ^ (r - α))) ≤
        (1 / 2) * (1 / m x) ^ (r + 1 - α) + C₀ ^ (r + 1 - α) := fun x =>
      congestion_young_pointwise hα0 hα1 hMV hr1 (hm_pos x) (hV_bdd x) (hu_bdd x)
    have hint_lhs : IntegrableOn
        (fun x => (r + 1 - α) *
          (-V x / (r * m x ^ r) - u x / (r * m x ^ r) + 1 / ((r + 1 - α) * m x ^ (r - α))))
        (AnalysisBase.Domains.euclideanCell d) := by
      refine AnalysisBase.Domains.integrableOn_euclideanCell ?_
      have h1 : Continuous (fun x => -V x / (r * m x ^ r)) :=
        hV_cont.neg.div
          (continuous_const.mul (hm.continuous.rpow_const fun x => Or.inl (hm_pos x).ne'))
          fun x => mul_ne_zero hr0.ne' (Real.rpow_pos_of_pos (hm_pos x) r).ne'
      have h2 : Continuous (fun x => u x / (r * m x ^ r)) :=
        hu.continuous.div
          (continuous_const.mul (hm.continuous.rpow_const fun x => Or.inl (hm_pos x).ne'))
          fun x => mul_ne_zero hr0.ne' (Real.rpow_pos_of_pos (hm_pos x) r).ne'
      have h3 : Continuous (fun x => 1 / ((r + 1 - α) * m x ^ (r - α))) :=
        continuous_const.div
          (continuous_const.mul (hm.continuous.rpow_const fun x => Or.inl (hm_pos x).ne'))
          fun x => mul_ne_zero hp.ne' (Real.rpow_pos_of_pos (hm_pos x) _).ne'
      exact continuous_const.mul ((h1.sub h2).add h3)
    have hint_zp : IntegrableOn (fun x => (1 / m x) ^ (r + 1 - α))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((continuous_const.div hm.continuous fun x => (hm_pos x).ne').rpow_const
          fun x => Or.inl (one_div_pos.mpr (hm_pos x)).ne')
    have hint_c : IntegrableOn (fun _ : E d => C₀ ^ (r + 1 - α))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell continuous_const
    have hmul_lhs :
        (r + 1 - α) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, 1 / ((r + 1 - α) * m x ^ (r + 1 - α))) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, (1 / m x) ^ (r + 1 - α) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [one_div (m x), Real.inv_rpow (hm_pos x).le]
      field_simp [hp.ne', (Real.rpow_pos_of_pos (hm_pos x) (r + 1 - α)).ne']
    have hmul_rhs :
        (r + 1 - α) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            (-V x / (r * m x ^ r) - u x / (r * m x ^ r) + 1 / ((r + 1 - α) * m x ^ (r - α)))) ≤
        (1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d, (1 / m x) ^ (r + 1 - α)) +
          C₀ ^ (r + 1 - α) := by
      calc (r + 1 - α) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              (-V x / (r * m x ^ r) - u x / (r * m x ^ r) +
                1 / ((r + 1 - α) * m x ^ (r - α))))
          = ∫ x in AnalysisBase.Domains.euclideanCell d,
              (r + 1 - α) *
                (-V x / (r * m x ^ r) - u x / (r * m x ^ r) +
                  1 / ((r + 1 - α) * m x ^ (r - α))) := (integral_const_mul _ _).symm
        _ ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
              ((1 / 2) * (1 / m x) ^ (r + 1 - α) + C₀ ^ (r + 1 - α)) :=
            integral_mono hint_lhs ((hint_zp.const_mul _).add hint_c) hpt
        _ = (1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d, (1 / m x) ^ (r + 1 - α)) +
              C₀ ^ (r + 1 - α) := by
            rw [integral_add (hint_zp.const_mul _) hint_c, integral_const_mul,
              show (fun _ : E d => C₀ ^ (r + 1 - α)) = fun _ => C₀ ^ (r + 1 - α) * 1 by ext; ring,
              integral_const_mul, integral_one_euclideanCell, mul_one]
    have hle2 := mul_le_mul_of_nonneg_left hle1 hp.le
    rw [hmul_lhs] at hle2
    linarith
  -- Deduce pointwise bound 1 / m x ≤ C₀ by contradiction as r → ∞
  intro x₀
  by_contra hgt
  push Not at hgt
  let g : E d → ℝ := fun x => 1 / m x
  have hg_cont : Continuous g := continuous_const.div hm.continuous fun x => (hm_pos x).ne'
  have hg_per : AnalysisBase.Domains.IsPeriodic g := fun k x => by
    dsimp only [g]; rw [hm_per k x]
  let c : ℝ := (C₀ + g x₀) / 2
  have hc_gt : C₀ < c := by dsimp only [c, g] at hgt ⊢; linarith
  have hc_lt : c < g x₀ := by dsimp only [c, g] at hgt ⊢; linarith
  obtain ⟨U, hU_open, hU_sub, hU_pos, hU_gt⟩ :=
    exists_pos_measure_open_subset_cell hg_cont hg_per hc_lt
  have hU_fin : volume U < ⊤ := by
    have hsubK : U ⊆ {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} :=
      fun y hy i => Ioc_subset_Icc_self (hU_sub hy i)
    exact lt_of_le_of_lt (measure_mono hsubK) (isCompact_closedCell d).measure_lt_top
  -- For every n ≥ 1, (c / C₀)^(n + 1) ≤ 2 / volume.real U, contradicting c / C₀ > 1
  have hratio_gt1 : 1 < c / C₀ := (one_lt_div hC₀_pos).mpr hc_gt
  have hpow_bdd : ∀ n : ℕ, 1 ≤ n → (c / C₀) ^ (n + 1) ≤ 2 / volume.real U := by
    intro n hn
    let r : ℝ := (n : ℝ) + α
    have hr1 : 1 ≤ r := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      dsimp only [r]; linarith
    have hexp : r + 1 - α = ((n + 1 : ℕ) : ℝ) := by
      dsimp only [r]; push_cast; ring
    have hL := hLp r hr1
    rw [hexp] at hL
    have hint_gp : IntegrableOn (fun x => g x ^ ((n + 1 : ℕ) : ℝ))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        (hg_cont.rpow_const fun x => Or.inl (one_div_pos.mpr (hm_pos x)).ne')
    have hc_pos : 0 < c := lt_trans hC₀_pos hc_gt
    have hc_int : IntegrableOn (fun _ : E d => c ^ ((n + 1 : ℕ) : ℝ)) U :=
      integrableOn_const hU_fin.ne
    have h1 : c ^ ((n + 1 : ℕ) : ℝ) * volume.real U ≤
        ∫ x in U, g x ^ ((n + 1 : ℕ) : ℝ) := by
      have hle := setIntegral_mono_on hc_int (hint_gp.mono_set hU_sub) hU_open.measurableSet
        fun x hx => Real.rpow_le_rpow hc_pos.le (hU_gt x hx).le (by positivity)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
      exact hle
    have h2 : (∫ x in U, g x ^ ((n + 1 : ℕ) : ℝ)) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d, g x ^ ((n + 1 : ℕ) : ℝ) :=
      setIntegral_mono_set hint_gp
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (one_div_pos.mpr (hm_pos x)).le _)
        (Filter.Eventually.of_forall hU_sub)
    have h3 : c ^ (n + 1) * volume.real U ≤ 2 * C₀ ^ (n + 1) := by
      have h12 : c ^ ((n + 1 : ℕ) : ℝ) * volume.real U ≤ 2 * C₀ ^ ((n + 1 : ℕ) : ℝ) :=
        h1.trans (h2.trans hL)
      simpa only [Real.rpow_natCast] using h12
    rw [div_pow, div_le_div_iff₀ (pow_pos hC₀_pos _) hU_pos]
    linarith
  have htend : Filter.Tendsto (fun n : ℕ => (c / C₀) ^ (n + 1)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hratio_gt1).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨n, hn1, hngt⟩ :=
    ((Filter.eventually_ge_atTop 1).and (htend.eventually_gt_atTop (2 / volume.real U))).exists
  linarith [hpow_bdd n hn1]

end MFG.StationaryExistence
