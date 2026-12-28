/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusWeakDerivative

/-!
# Stationary first-order energy and ergodic-constant estimates

This file proves the classical first-order a priori estimates for stationary mean-field game
systems on the flat torus from D. Gomes, E. Pimentel, and V. Voskanyan, *Regularity Theory for
Mean-Field Game Systems* (`GPV`), Section 6.1, printed p. 62:

* `MFG.StationaryExistence.ergodicConstant_le_sSup`: Proposition 6.1 (printed p. 62), upper bound
  on the ergodic constant `Hbar ≤ sSup (Set.range V)`.
* `MFG.StationaryExistence.stationary_first_order_energy_bound`: Proposition 6.3 (printed p. 62),
  the Lasry–Lions first-order weighted Dirichlet and coupling energy estimate.
* `MFG.StationaryExistence.abs_ergodicConstant_le`: Corollary 6.4 (printed p. 62), two-sided
  bound on `|Hbar|`.

Smooth torus functions are represented via `AnalysisBase.Domains.SmoothPeriodic`, derivatives via
`AnalysisBase.Domains.partialDeriv`, and cell integrals over `AnalysisBase.Domains.euclideanCell`.
-/

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped BigOperators ContDiff Topology

noncomputable section

namespace MFG.StationaryExistence

/-! ### Private calculus and torus-cell helpers -/

private theorem smooth_partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (partialDeriv i f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem integral_cell_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in euclideanCell d, (f x + g x)) =
      (∫ x in euclideanCell d, f x) + (∫ x in euclideanCell d, g x) :=
  integral_add (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg)

private theorem integral_cell_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in euclideanCell d, (f x - g x)) =
      (∫ x in euclideanCell d, f x) - (∫ x in euclideanCell d, g x) :=
  integral_sub (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg)

private theorem integral_cell_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in euclideanCell d, ∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in euclideanCell d, f i x :=
  integral_finsetSum s fun i hi => integrableOn_euclideanCell (hf i hi)

private theorem torusSection_mem_closedCube {d : ℕ} (y : UnitAddTorus (Fin d)) :
    torusSection d y ∈
      (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
  have hmem := torusSection_mem_cell d y
  exact ⟨WithLp.ofLp (torusSection d y), fun i _ => ⟨(hmem i).1.le, (hmem i).2⟩, rfl⟩

private theorem isCompact_closedCube (d : ℕ) :
    IsCompact ((WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
  (isCompact_univ_pi fun _ : Fin d => isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous

private theorem bddAbove_range_smoothPeriodic {d : ℕ} (φ : SmoothPeriodic d) :
    BddAbove (Set.range φ) := by
  obtain ⟨C, hC⟩ := (isCompact_closedCube d).bddAbove_image φ.smooth.continuous.continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← φ.toTorus_lift x]
  exact hC ⟨torusSection d (torusQuotient d x), torusSection_mem_closedCube _, rfl⟩

private theorem exists_global_min_smoothPeriodic {d : ℕ} (u : SmoothPeriodic d) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), ∀ x, u x₀ ≤ u x := by
  have hne :
      ((WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨0, 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨x₀, _, hmin⟩ :=
    (isCompact_closedCube d).exists_isMinOn hne u.smooth.continuous.continuousOn
  refine ⟨x₀, fun x => ?_⟩
  rw [← u.toTorus_lift x]
  exact hmin (torusSection_mem_closedCube _)

private theorem partialDeriv_eq_zero_of_global_min {d : ℕ} (u : SmoothPeriodic d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hmin : ∀ x, u x₀ ≤ u x) (i : Fin d) :
    partialDeriv i u x₀ = 0 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hu1 : ContDiff ℝ 1 u := u.smooth.of_le (by simp)
  have hd0 : HasDerivAt (fun s : ℝ => u (x₀ + s • e)) (partialDeriv i u x₀) 0 := by
    simpa [partialDeriv, e] using hasDerivAt_line hu1 x₀ e 0
  have hloc : IsLocalMin (fun s : ℝ => u (x₀ + s • e)) 0 :=
    Eventually.of_forall fun s => by simpa using hmin (x₀ + s • e)
  exact hloc.hasDerivAt_eq_zero hd0

private theorem second_partialDeriv_nonneg_of_global_min {d : ℕ} (u : SmoothPeriodic d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hmin : ∀ x, u x₀ ≤ u x) (i : Fin d) :
    0 ≤ partialDeriv i (partialDeriv i u) x₀ := by
  by_contra hneg
  replace hneg : partialDeriv i (partialDeriv i u) x₀ < 0 := lt_of_not_ge hneg
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let g : ℝ → ℝ := fun s => u (x₀ + s • e)
  let g' : ℝ → ℝ := fun s => partialDeriv i u (x₀ + s • e)
  let g'' : ℝ → ℝ := fun s => partialDeriv i (partialDeriv i u) (x₀ + s • e)
  have hu1 : ContDiff ℝ 1 u := u.smooth.of_le (by simp)
  have hdu_smooth : ContDiff ℝ ∞ (partialDeriv i u) := smooth_partialDeriv u.smooth i
  have hdu1 : ContDiff ℝ 1 (partialDeriv i u) := hdu_smooth.of_le (by simp)
  have hd1 : ∀ s, HasDerivAt g (g' s) s := fun s => hasDerivAt_line hu1 x₀ e s
  have hd2 : ∀ s, HasDerivAt g' (g'' s) s := fun s => hasDerivAt_line hdu1 x₀ e s
  have hg'0 : g' 0 = 0 := by
    simpa [g', e] using partialDeriv_eq_zero_of_global_min u hmin i
  have hg''_cont : Continuous g'' :=
    (smooth_partialDeriv hdu_smooth i).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hg''0 : g'' 0 < 0 := by simpa [g'', e] using hneg
  obtain ⟨δ, hδ, hlt⟩ :=
    Metric.eventually_nhds_iff.mp (hg''_cont.continuousAt.eventually (gt_mem_nhds hg''0))
  have hg'_neg : ∀ s ∈ Set.Ioo 0 δ, g' s < 0 := by
    intro s hs
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g' hs.1
      (fun t _ => (hd2 t).continuousAt.continuousWithinAt)
      (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt)
    rw [(hd2 c).deriv, hg'0, sub_zero, sub_zero] at hslope
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      exact hc.2.trans hs.2
    have hdiv : g' s / s < 0 := hslope ▸ hlt hc_dist
    exact ((div_neg_iff.mp hdiv).resolve_left (by rintro ⟨_, hs0⟩; linarith [hs.1])).1
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hhalf_pos
    (fun t _ => (hd1 t).continuousAt.continuousWithinAt)
    (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt)
  rw [(hd1 c).deriv, sub_zero] at hslope
  have hc_mem : c ∈ Set.Ioo 0 δ := ⟨hc.1, hc.2.trans (half_lt_self hδ)⟩
  have hdiv : (g (δ / 2) - g 0) / (δ / 2) < 0 := hslope ▸ hg'_neg c hc_mem
  have hg_lt : g (δ / 2) - g 0 < 0 :=
    ((div_neg_iff.mp hdiv).resolve_left (by rintro ⟨_, hd0⟩; linarith)).1
  have hg_ge : g 0 ≤ g (δ / 2) := by simpa [g] using hmin (x₀ + (δ / 2) • e)
  linarith

private theorem integral_const_euclideanCell (d : ℕ) (c : ℝ) :
    (∫ _ in euclideanCell d, c) = c := by
  have : IsProbabilityMeasure (torusMeasure d) := by
    unfold torusMeasure
    infer_instance
  rw [← integral_lift d (fun _ => c), integral_const]
  simp

private theorem partialDeriv_sub_const {d : ℕ} (m : SmoothPeriodic d) (c : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => m y - c) x = partialDeriv i m x := by
  unfold partialDeriv
  rw [fderiv_fun_sub (m.smooth.differentiable (by decide) x) (differentiableAt_const c)]
  simp

private theorem integral_laplacian_eq_zero {d : ℕ} (u : SmoothPeriodic d) :
    (∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i (partialDeriv i u) x) = 0 := by
  rw [integral_cell_finsetSum Finset.univ fun i _ =>
    (smooth_partialDeriv (smooth_partialDeriv u.smooth i) i).continuous]
  exact Finset.sum_eq_zero fun i _ =>
    integral_partialDeriv_eq_zero (smooth_partialDeriv u.smooth i) (u.periodic.partialDeriv i) i

private theorem integral_laplacian_pair_cancel {d : ℕ} (u m : SmoothPeriodic d) :
    (∫ x in euclideanCell d,
      ((∑ i : Fin d, partialDeriv i (partialDeriv i u) x) * (m x - 1) -
        (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) * u x)) = 0 := by
  have h1 : ∀ i : Fin d,
      (∫ x in euclideanCell d, partialDeriv i (partialDeriv i u) x * (m x - 1)) =
        -(∫ x in euclideanCell d, partialDeriv i u x * partialDeriv i m x) := by
    intro i
    have hm1_smooth : ContDiff ℝ ∞ (fun y => m y - 1) := m.smooth.sub contDiff_const
    have hm1_per : IsPeriodic (fun y => m y - 1) := fun k x => by simp [m.periodic k x]
    have hibp := periodic_cell_integration_by_parts
      (smooth_partialDeriv u.smooth i) hm1_smooth (u.periodic.partialDeriv i) hm1_per i
    simpa [partialDeriv_sub_const] using hibp
  have h2 : ∀ i : Fin d,
      (∫ x in euclideanCell d, partialDeriv i (partialDeriv i m) x * u x) =
        -(∫ x in euclideanCell d, partialDeriv i u x * partialDeriv i m x) := by
    intro i
    have hibp := periodic_cell_integration_by_parts
      (smooth_partialDeriv m.smooth i) u.smooth (m.periodic.partialDeriv i) u.periodic i
    simpa [mul_comm] using hibp
  have hsum : ∀ x,
      (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) * (m x - 1) -
        (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) * u x =
      ∑ i : Fin d, (partialDeriv i (partialDeriv i u) x * (m x - 1) -
        partialDeriv i (partialDeriv i m) x * u x) := fun x => by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  simp_rw [hsum]
  rw [integral_cell_finsetSum Finset.univ (f := fun i x =>
      partialDeriv i (partialDeriv i u) x * (m x - 1) -
        partialDeriv i (partialDeriv i m) x * u x) fun i _ =>
    ((smooth_partialDeriv (smooth_partialDeriv u.smooth i) i).continuous.mul
      (m.smooth.continuous.sub continuous_const)).sub
    ((smooth_partialDeriv (smooth_partialDeriv m.smooth i) i).continuous.mul u.smooth.continuous)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_cell_sub
    (f := fun x => partialDeriv i (partialDeriv i u) x * (m x - 1))
    (g := fun x => partialDeriv i (partialDeriv i m) x * u x)
    ((smooth_partialDeriv (smooth_partialDeriv u.smooth i) i).continuous.mul
      (m.smooth.continuous.sub continuous_const))
    ((smooth_partialDeriv (smooth_partialDeriv m.smooth i) i).continuous.mul u.smooth.continuous),
    h1 i, h2 i, sub_self]

private theorem integral_divergence_drift_cancel {d : ℕ} (u m : SmoothPeriodic d) :
    (∫ x in euclideanCell d,
      ((∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) * u x +
        m x * (∑ i : Fin d, (partialDeriv i u x) ^ 2))) = 0 := by
  have h1 : ∀ i : Fin d,
      (∫ x in euclideanCell d, partialDeriv i (fun y => m y * partialDeriv i u y) x * u x) =
        -(∫ x in euclideanCell d, m x * (partialDeriv i u x) ^ 2) := by
    intro i
    have hflux_smooth : ContDiff ℝ ∞ (fun y => m y * partialDeriv i u y) :=
      m.smooth.mul (smooth_partialDeriv u.smooth i)
    have hflux_per : IsPeriodic (fun y => m y * partialDeriv i u y) := fun k x => by
      dsimp only
      rw [m.periodic k x, (u.periodic.partialDeriv i) k x]
    have hibp := periodic_cell_integration_by_parts
      hflux_smooth u.smooth hflux_per u.periodic i
    simpa [sq, mul_assoc] using hibp
  have hsum : ∀ x,
      (∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) * u x +
        m x * (∑ i : Fin d, (partialDeriv i u x) ^ 2) =
      ∑ i : Fin d, (partialDeriv i (fun y => m y * partialDeriv i u y) x * u x +
        m x * (partialDeriv i u x) ^ 2) := fun x => by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hsum]
  rw [integral_cell_finsetSum Finset.univ (f := fun i x =>
      partialDeriv i (fun y => m y * partialDeriv i u y) x * u x +
        m x * (partialDeriv i u x) ^ 2) fun i _ => by
    have hf : ContDiff ℝ ∞ (fun y => m y * partialDeriv i u y) :=
      m.smooth.mul (smooth_partialDeriv u.smooth i)
    exact ((smooth_partialDeriv hf i).continuous.mul u.smooth.continuous).add
      (m.smooth.continuous.mul ((u.continuous_partialDeriv i).pow 2))]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hf : ContDiff ℝ ∞ (fun y => m y * partialDeriv i u y) :=
    m.smooth.mul (smooth_partialDeriv u.smooth i)
  rw [integral_cell_add
    (f := fun x => partialDeriv i (fun y => m y * partialDeriv i u y) x * u x)
    (g := fun x => m x * (partialDeriv i u x) ^ 2)
    ((smooth_partialDeriv hf i).continuous.mul u.smooth.continuous)
    (m.smooth.continuous.mul ((u.continuous_partialDeriv i).pow 2)),
    h1 i, neg_add_cancel]

/-- **GPV Equation (6.6) (printed p. 62): Stationary Lasry–Lions multiplier identity.**
Testing the Hamilton–Jacobi equation with `m - 1` and the Fokker–Planck equation with `-u`
and integrating by parts over `euclideanCell d` cancels `-ε Δu`, `-ε Δm`, and `Hbar`. -/
private theorem stationary_first_order_identity {d : ℕ} {ε Hbar : ℝ}
    (V u m : SmoothPeriodic d) (F : ℝ → ℝ)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hm_pos : ∀ x, 0 < m x)
    (hm_mass : (∫ x in euclideanCell d, m x) = 1)
    (hHJ : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x =
        F (m x) + Hbar)
    (hFP : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) = 0) :
    (∫ x in euclideanCell d,
      ((1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) +
        m x * F (m x))) =
      ∫ x in euclideanCell d, (V x * (m x - 1) + F (m x)) := by
  have hFm_cont : Continuous (fun x => F (m x)) :=
    hF_cont.comp_continuous m.smooth.continuous fun x => hm_pos x
  have hdu2_cont : Continuous (fun x => ∑ i : Fin d, (partialDeriv i u x) ^ 2) :=
    continuous_finsetSum _ fun i _ => (u.continuous_partialDeriv i).pow 2
  have hLHS_cont : Continuous
      (fun x => (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) +
        m x * F (m x)) :=
    ((continuous_const.mul hdu2_cont).mul (continuous_const.add m.smooth.continuous)).add
      (m.smooth.continuous.mul hFm_cont)
  have hRHS_cont : Continuous (fun x => V x * (m x - 1) + F (m x)) :=
    (V.smooth.continuous.mul (m.smooth.continuous.sub continuous_const)).add hFm_cont
  have hpt : ∀ x,
      ((1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) + m x * F (m x)) -
        (V x * (m x - 1) + F (m x)) =
      -ε * ((∑ i : Fin d, partialDeriv i (partialDeriv i u) x) * (m x - 1) -
          (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) * u x) +
        ((∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) * u x +
          m x * (∑ i : Fin d, (partialDeriv i u x) ^ 2)) -
        Hbar * (m x - 1) := by
    intro x
    linear_combination -(m x - 1) * hHJ x + u x * hFP x
  have hlap_cont : Continuous (fun x =>
      (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) * (m x - 1) -
        (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) * u x) :=
    ((continuous_finsetSum _ fun i _ =>
        (smooth_partialDeriv (smooth_partialDeriv u.smooth i) i).continuous).mul
      (m.smooth.continuous.sub continuous_const)).sub
    ((continuous_finsetSum _ fun i _ =>
        (smooth_partialDeriv (smooth_partialDeriv m.smooth i) i).continuous).mul
      u.smooth.continuous)
  have hdiv_cont : Continuous (fun x =>
      (∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) * u x +
        m x * (∑ i : Fin d, (partialDeriv i u x) ^ 2)) :=
    ((continuous_finsetSum _ fun i _ =>
        (smooth_partialDeriv (m.smooth.mul (smooth_partialDeriv u.smooth i)) i).continuous).mul
      u.smooth.continuous).add (m.smooth.continuous.mul hdu2_cont)
  have hdiff_zero :
      (∫ x in euclideanCell d,
        (((1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) + m x * F (m x)) -
          (V x * (m x - 1) + F (m x)))) = 0 := by
    simp_rw [hpt]
    have hε_lap_cont : Continuous (fun x =>
        -ε * ((∑ i : Fin d, partialDeriv i (partialDeriv i u) x) * (m x - 1) -
          (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) * u x)) :=
      continuous_const.mul hlap_cont
    have hH_cont : Continuous (fun x => Hbar * (m x - 1)) :=
      continuous_const.mul (m.smooth.continuous.sub continuous_const)
    rw [integral_cell_sub (f := fun x =>
          -ε * ((∑ i : Fin d, partialDeriv i (partialDeriv i u) x) * (m x - 1) -
              (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) * u x) +
            ((∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) * u x +
              m x * (∑ i : Fin d, (partialDeriv i u x) ^ 2)))
        (g := fun x => Hbar * (m x - 1)) (hε_lap_cont.add hdiv_cont) hH_cont,
      integral_cell_add hε_lap_cont hdiv_cont,
      integral_const_mul, integral_const_mul,
      integral_laplacian_pair_cancel u m, integral_divergence_drift_cancel u m,
      integral_cell_sub (f := fun x => m x) (g := fun _ => (1 : ℝ))
        m.smooth.continuous continuous_const,
      hm_mass, integral_const_euclideanCell d 1]
    ring
  linarith [integral_cell_sub hLHS_cont hRHS_cont]

private theorem integral_potential_mul_sub_one_le {d : ℕ} {MV : ℝ}
    (V m : SmoothPeriodic d) (hm_pos : ∀ x, 0 < m x)
    (hm_mass : (∫ x in euclideanCell d, m x) = 1)
    (hV_bdd : ∀ x, |V x| ≤ MV) :
    (∫ x in euclideanCell d, V x * (m x - 1)) ≤ 2 * MV := by
  have hMV_nonneg : 0 ≤ MV := (abs_nonneg (V 0)).trans (hV_bdd 0)
  have hpt : ∀ x, V x * (m x - 1) ≤ MV * (m x + 1) := by
    intro x
    have h1 : V x * (m x - 1) ≤ |V x * (m x - 1)| := le_abs_self _
    rw [abs_mul] at h1
    have hm1 : |m x - 1| ≤ m x + 1 := by
      rw [abs_le]
      constructor <;> linarith [hm_pos x]
    have h2 : |V x| * |m x - 1| ≤ MV * (m x + 1) :=
      mul_le_mul (hV_bdd x) hm1 (abs_nonneg _) hMV_nonneg
    exact h1.trans h2
  have hintL : IntegrableOn (fun x => V x * (m x - 1)) (euclideanCell d) :=
    integrableOn_euclideanCell
      (V.smooth.continuous.mul (m.smooth.continuous.sub continuous_const))
  have hintR : IntegrableOn (fun x => MV * (m x + 1)) (euclideanCell d) :=
    integrableOn_euclideanCell
      (continuous_const.mul (m.smooth.continuous.add continuous_const))
  have hle := integral_mono hintL hintR hpt
  rw [integral_const_mul, integral_cell_add m.smooth.continuous continuous_const,
    hm_mass, integral_const_euclideanCell d 1] at hle
  linarith

/-! ### Main results -/

/-- **Proposition 6.1** (Gomes, Pimentel, Voskanyan, *Regularity Theory for Mean-Field Game
Systems*, Section 6.1, printed p. 62): upper bound on the ergodic constant `Hbar`.

For a classical periodic solution of the stationary Hamilton–Jacobi equation with viscosity
`ε ≥ 0`, positive density `m > 0`, and nonnegative coupling `F ≥ 0` on `(0, ∞)`, the ergodic
constant satisfies `Hbar ≤ sSup (Set.range V)`.

*Comparison with the source:* Functions on the torus are represented as smooth `ℤ^d`-periodic
lifts `SmoothPeriodic d`, and `F : (0, ∞) → ℝ` is totalized as `F : ℝ → ℝ` with nonnegativity
assumed for `s > 0`. Because `V` is continuous and `ℤ^d`-periodic on nonempty
`EuclideanSpace ℝ (Fin d)`, `Set.range V` is nonempty and bounded above for every `d : ℕ`, so
`sSup (Set.range V)` is the genuine supremum of `V`. The Fokker–Planck equation and unit-mass
normalization of `(6.1)` are not needed at a global minimum of `u` and are omitted. -/
theorem ergodicConstant_le_sSup {d : ℕ} {ε Hbar : ℝ} (hε : 0 ≤ ε)
    (V u m : SmoothPeriodic d) (F : ℝ → ℝ)
    (hm_pos : ∀ x, 0 < m x)
    (hF_nonneg : ∀ s > 0, 0 ≤ F s)
    (hHJ : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x =
        F (m x) + Hbar) :
    Hbar ≤ sSup (Set.range V) := by
  obtain ⟨x₀, hmin⟩ := exists_global_min_smoothPeriodic u
  have hgrad0 : ∑ i : Fin d, (partialDeriv i u x₀) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [partialDeriv_eq_zero_of_global_min u hmin i, sq, mul_zero]
  have hlap_nonneg : 0 ≤ ∑ i : Fin d, partialDeriv i (partialDeriv i u) x₀ :=
    Finset.sum_nonneg fun i _ => second_partialDeriv_nonneg_of_global_min u hmin i
  have hε_lap : -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x₀) ≤ 0 := by
    nlinarith
  have hFm_nonneg : 0 ≤ F (m x₀) := hF_nonneg (m x₀) (hm_pos x₀)
  have hHbar_le : Hbar ≤ V x₀ := by
    have hx₀ := hHJ x₀
    linarith
  exact hHbar_le.trans (le_csSup (bddAbove_range_smoothPeriodic V) ⟨x₀, rfl⟩)

/-- **Proposition 6.3** (Gomes, Pimentel, Voskanyan, *Regularity Theory for Mean-Field Game
Systems*, Section 6.1, printed p. 62): stationary first-order (Lasry–Lions) energy estimate.

For a classical periodic solution `(u, m, Hbar)` of the stationary mean-field game system `(6.1)`
with `m > 0`, unit mass `∫ m = 1`, uniform bound `|V| ≤ MV`, and coupling growth condition `(6.4)`
with constant `CF`, the weighted Dirichlet energy and coupling integral are bounded by
`CF + 2 * MV`.

*Comparison with the source:* Smoothness of `F` on `(0, ∞)` is relaxed to
`ContinuousOn F (Set.Ioi 0)`, which together with `m > 0` makes every integrand continuous and
genuinely integrable on `euclideanCell d`. The integration-by-parts cancellation between `-ε Δu`
and `-ε Δm` holds for every `ε : ℝ` (in particular for `ε ≥ 0`), and the constant on the right
is made explicit as `CF + 2 * MV`. -/
theorem stationary_first_order_energy_bound {d : ℕ} {ε Hbar CF MV : ℝ}
    (V u m : SmoothPeriodic d) (F : ℝ → ℝ)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hm_pos : ∀ x, 0 < m x)
    (hm_mass : (∫ x in euclideanCell d, m x) = 1)
    (hHJ : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x =
        F (m x) + Hbar)
    (hFP : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) = 0)
    (hV_bdd : ∀ x, |V x| ≤ MV)
    (hF_cond : (∫ x in euclideanCell d, F (m x)) ≤
      CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, m x * F (m x)) :
    (∫ x in euclideanCell d,
      ((1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) +
        (1 / 2 : ℝ) * (m x * F (m x)))) ≤
      CF + 2 * MV := by
  have hFm_cont : Continuous (fun x => F (m x)) :=
    hF_cont.comp_continuous m.smooth.continuous fun x => hm_pos x
  have hdu2_cont : Continuous (fun x => ∑ i : Fin d, (partialDeriv i u x) ^ 2) :=
    continuous_finsetSum _ fun i _ => (u.continuous_partialDeriv i).pow 2
  have hdir_cont : Continuous
      (fun x => (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x)) :=
    (continuous_const.mul hdu2_cont).mul (continuous_const.add m.smooth.continuous)
  have hmFm_cont : Continuous (fun x => m x * F (m x)) :=
    m.smooth.continuous.mul hFm_cont
  have hVm_cont : Continuous (fun x => V x * (m x - 1)) :=
    V.smooth.continuous.mul (m.smooth.continuous.sub continuous_const)
  have hhalf_cont : Continuous (fun x => (1 / 2 : ℝ) * (m x * F (m x))) :=
    continuous_const.mul hmFm_cont
  have hid := stationary_first_order_identity V u m F hF_cont hm_pos hm_mass hHJ hFP
  rw [integral_cell_add hdir_cont hmFm_cont, integral_cell_add hVm_cont hFm_cont] at hid
  rw [integral_cell_add hdir_cont hhalf_cont, integral_const_mul]
  have hV_est := integral_potential_mul_sub_one_le V m hm_pos hm_mass hV_bdd
  linarith

/-- **Corollary 6.4** (Gomes, Pimentel, Voskanyan, *Regularity Theory for Mean-Field Game
Systems*, Section 6.1, printed p. 62): two-sided bound on the ergodic constant `|Hbar|`.

Combining Proposition 6.1, Proposition 6.3, and integration of the Hamilton–Jacobi equation over
`euclideanCell d` bounds `|Hbar|` explicitly by `2 * CF + 3 * MV` whenever `ε ≥ 0` and `F ≥ 0`
on `(0, ∞)`.

*Comparison with the source:* As in Proposition 6.3, `F` is assumed continuous on `(0, ∞)` so all
cell integrals are genuine, and the bound constant is given explicitly as `2 * CF + 3 * MV`
(note that `0 ≤ ∫ F(m) ≤ 2 * CF + 2 * MV` forces `0 ≤ CF + MV` automatically without assuming
`0 ≤ CF`). -/
theorem abs_ergodicConstant_le {d : ℕ} {ε Hbar CF MV : ℝ} (hε : 0 ≤ ε)
    (V u m : SmoothPeriodic d) (F : ℝ → ℝ)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hm_pos : ∀ x, 0 < m x)
    (hm_mass : (∫ x in euclideanCell d, m x) = 1)
    (hF_nonneg : ∀ s > 0, 0 ≤ F s)
    (hHJ : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x =
        F (m x) + Hbar)
    (hFP : ∀ x,
      -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i m) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) = 0)
    (hV_bdd : ∀ x, |V x| ≤ MV)
    (hF_cond : (∫ x in euclideanCell d, F (m x)) ≤
      CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, m x * F (m x)) :
    |Hbar| ≤ 2 * CF + 3 * MV := by
  have hFm_cont : Continuous (fun x => F (m x)) :=
    hF_cont.comp_continuous m.smooth.continuous fun x => hm_pos x
  have hdu2_cont : Continuous (fun x => ∑ i : Fin d, (partialDeriv i u x) ^ 2) :=
    continuous_finsetSum _ fun i _ => (u.continuous_partialDeriv i).pow 2
  have hdir_cont : Continuous
      (fun x => (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x)) :=
    (continuous_const.mul hdu2_cont).mul (continuous_const.add m.smooth.continuous)
  have hmFm_cont : Continuous (fun x => m x * F (m x)) :=
    m.smooth.continuous.mul hFm_cont
  have hhalf_cont : Continuous (fun x => (1 / 2 : ℝ) * (m x * F (m x))) :=
    continuous_const.mul hmFm_cont
  have henergy := stationary_first_order_energy_bound
    V u m F hF_cont hm_pos hm_mass hHJ hFP hV_bdd hF_cond
  rw [integral_cell_add hdir_cont hhalf_cont, integral_const_mul] at henergy
  have hdir_nonneg :
      0 ≤ ∫ x in euclideanCell d,
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) :=
    integral_nonneg fun x => by
      have hsq : 0 ≤ ∑ i : Fin d, (partialDeriv i u x) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hm1 : 0 ≤ 1 + m x := by linarith [hm_pos x]
      positivity
  have hFm_nonneg_int : 0 ≤ ∫ x in euclideanCell d, F (m x) :=
    integral_nonneg fun x => hF_nonneg (m x) (hm_pos x)
  have hFm_upper : (∫ x in euclideanCell d, F (m x)) ≤ 2 * CF + 2 * MV := by
    linarith
  have hHbar_upper : Hbar ≤ MV := by
    refine (ergodicConstant_le_sSup hε V u m F hm_pos hF_nonneg hHJ).trans ?_
    refine csSup_le ⟨V 0, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self (V x)).trans (hV_bdd x)
  have hHJ_int :
      (∫ x in euclideanCell d,
        (-ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
          (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x)) =
      (∫ x in euclideanCell d, (F (m x) + Hbar)) :=
    congrArg (fun g => ∫ x in euclideanCell d, g x) (funext hHJ)
  have hlap_cont : Continuous
      (fun x => -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x)) :=
    continuous_const.mul <| continuous_finsetSum _ fun i _ =>
      (smooth_partialDeriv (smooth_partialDeriv u.smooth i) i).continuous
  have hgrad_cont : Continuous
      (fun x => (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2)) :=
    continuous_const.mul hdu2_cont
  have hlap_grad_cont : Continuous
      (fun x => -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
        (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2)) :=
    hlap_cont.add hgrad_cont
  rw [integral_cell_add (f := fun x =>
        -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
          (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2))
      (g := fun x => V x) hlap_grad_cont V.smooth.continuous,
    integral_cell_add hlap_cont hgrad_cont, integral_const_mul, integral_laplacian_eq_zero u,
    mul_zero, zero_add,
    integral_cell_add (f := fun x => F (m x)) (g := fun _ => Hbar) hFm_cont continuous_const,
    integral_const_euclideanCell d Hbar] at hHJ_int
  have hgrad_nonneg :
      0 ≤ ∫ x in euclideanCell d, (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) :=
    integral_nonneg fun x => by
      have hsq : 0 ≤ ∑ i : Fin d, (partialDeriv i u x) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      positivity
  have hV_lower : -MV ≤ ∫ x in euclideanCell d, V x := by
    have hle := integral_mono (integrableOn_euclideanCell continuous_const)
      (integrableOn_euclideanCell V.smooth.continuous) fun x =>
      neg_le_of_abs_le (hV_bdd x)
    rwa [integral_const_euclideanCell d (-MV)] at hle
  rw [abs_le]
  constructor <;> linarith

end MFG.StationaryExistence

end
