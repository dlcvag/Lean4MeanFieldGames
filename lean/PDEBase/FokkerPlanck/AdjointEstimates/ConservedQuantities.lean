/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Domains.BoxIntegrationByParts
import AnalysisBase.Domains.TorusCellCalculus
import PDEBase.FokkerPlanck.CellSlices
import PDEBase.FokkerPlanck.AdjointEstimates.Representation

/-!
# Spatial derivatives and conserved quantities

Second part of `PDEBase.FokkerPlanck.AdjointEstimates`: Proposition 5.4 (adjoint representation
for spatial derivatives) and Proposition 5.5 (conserved quantities along the inviscid adjoint
flow).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology
open AnalysisBase.Sobolev.CylinderGreen (integral_partialDeriv_eq_zero_c1)
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell)
open PDEBase.FokkerPlanck.CellSlices
  (contDiff_slice_x contDiffOn_slice_t hasDerivWithinAt_slice_t_eq continuousOn_derivWithin_slice_t)

namespace PDEBase.FokkerPlanck

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Proposition 5.4: Adjoint representation for spatial derivatives -/

/-- **Adjoint representation formula for spatial derivatives** (GPV, Chapter 5, §5.1,
Proposition 5.4, printed p. 52).

For smooth spatially periodic solutions `u` of `-u_t + |Du|² / 2 + V = Δu` and `ρ` of the
adjoint Fokker–Planck equation `ρ_t - div(Du · ρ) = Δρ` on `ℝ^d × [0, T]` (`0 < T`), and
every coordinate direction `i : Fin d`,
$$\int_{\mathbb{T}^d} D_{x_i} u(x, 0)\,\rho(x, 0)\,dx
  = -\int_0^T \int_{\mathbb{T}^d} D_{x_i} V(x, t)\,\rho(x, t)\,dx\,dt
    + \int_{\mathbb{T}^d} D_{x_i} u(x, T)\,\rho(x, T)\,dx.$$
In the book, `ρ(·, 0) = δ_{x_0}` evaluates the left-hand side to `D_{x_i} u(x_0, 0)`. -/
theorem adjoint_gradient_representation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (i : Fin d)
    (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 3 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => ρ (x, t)))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hVx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (fun x => V (x, t)))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun y => u (y, t)) x) ^ 2) / 2 +
        V (x, t) =
      ∑ j : Fin d,
        AnalysisBase.Domains.partialDeriv j
          (AnalysisBase.Domains.partialDeriv j (fun y => u (y, t))) x)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j
            (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, t)) y * ρ (y, t)) x =
      ∑ j : Fin d,
        AnalysisBase.Domains.partialDeriv j
          (AnalysisBase.Domains.partialDeriv j (fun y => ρ (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (fun y => u (y, 0)) x * ρ (x, 0)) =
      -(∫ t in Set.Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d,
          AnalysisBase.Domains.partialDeriv i (fun y => V (y, t)) x * ρ (x, t)) +
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (fun y => u (y, T)) x * ρ (x, T) := by
  let v : Euc d × ℝ → ℝ :=
    fun p => AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1
  have hv : ContDiffOn ℝ 1 v (univ ×ˢ Icc 0 T) := contDiffOn_partialDeriv_slice hT hu i
  have hm : ContDiffOn ℝ 1 (fun p => v p * ρ p) (univ ×ˢ Icc 0 T) := hv.mul hρ
  have hftc := integral_sub_eq_integral_derivWithin hT hm ⟨hT.le, le_rfl⟩
  -- Compare slice integrals on `Ioo 0 T` (which equals `Ioc 0 T` a.e.).
  have hslice : ∀ s ∈ Ioo 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        derivWithin (fun τ => v (x, τ) * ρ (x, τ)) (Icc 0 T) s) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (fun y => V (y, s)) x * ρ (x, s) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    have hux_s : ContDiff ℝ 3 (fun x => u (x, s)) := hux s hsT
    have hvx_s : ContDiff ℝ 2 (fun x => v (x, s)) :=
      (hux_s.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
    have hv_per : AnalysisBase.Domains.IsPeriodic (fun x => v (x, s)) :=
      (hu_per s hsT).partialDeriv i
    have hρx_s := hρx s hsT
    -- Differentiate the Hamilton–Jacobi equation in `x_i` at interior time `s ∈ (0, T)`.
    have hv_pde : ∀ x, derivWithin (fun τ => v (x, τ)) (Icc 0 T) s =
        (∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j (fun y => u (y, s)) x *
            AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) x) +
        AnalysisBase.Domains.partialDeriv i (fun y => V (y, s)) x -
        ∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j
            (AnalysisBase.Domains.partialDeriv j (fun y => v (y, s))) x := by
      intro x
      have hcomm_t := derivWithin_partialDeriv_comm hT hu i x hs
      change derivWithin (fun τ => AnalysisBase.Domains.partialDeriv i (fun y => u (y, τ)) x)
        (Icc 0 T) s = _
      rw [hcomm_t]
      -- From `h_hj`, `y ↦ derivWithin (fun τ => u (y, τ)) (Icc 0 T) s` equals
      -- `y ↦ (∑ j, (∂_j u)^2)/2 + V - ∑ j, ∂_j ∂_j u`.
      have heq_fn : (fun y => derivWithin (fun τ => u (y, τ)) (Icc 0 T) s) =
          fun y =>
            (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) / 2 +
            V (y, s) -
            ∑ j : Fin d,
              AnalysisBase.Domains.partialDeriv j
                (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) y := by
        funext y
        linarith [h_hj y s hsT]
      rw [heq_fn]
      -- Compute `partialDeriv i` of each term.
      have hcd_du : ∀ j : Fin d,
          ContDiff ℝ 2 (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) := fun j =>
        (hux_s.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
      have hcd_sq : ContDiff ℝ 1 (fun y =>
          (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) / 2) :=
        (ContDiff.sum fun j _ => ((hcd_du j).of_le (by decide)).pow 2).div_const 2
      have hcd_lap : ContDiff ℝ 1 (fun y => ∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j
            (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) y) :=
        ContDiff.sum fun j _ =>
          ((hcd_du j).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
      have hd1 : DifferentiableAt ℝ (fun y =>
          (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) / 2) x :=
        hcd_sq.differentiable (by decide) x
      have hd2 : DifferentiableAt ℝ (fun y => V (y, s)) x :=
        (hVx s hsT).differentiable (by decide) x
      have hd3 : DifferentiableAt ℝ (fun y => ∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j
            (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) y) x :=
        hcd_lap.differentiable (by decide) x
      have hsplit : AnalysisBase.Domains.partialDeriv i (fun y =>
          (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) / 2 +
            V (y, s) -
            ∑ j : Fin d,
              AnalysisBase.Domains.partialDeriv j
                (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) y) x =
          AnalysisBase.Domains.partialDeriv i (fun y =>
            (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) / 2) x +
          AnalysisBase.Domains.partialDeriv i (fun y => V (y, s)) x -
          AnalysisBase.Domains.partialDeriv i (fun y => ∑ j : Fin d,
            AnalysisBase.Domains.partialDeriv j
              (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) y) x := by
        have hfd_tot :=
          ((hd1.hasFDerivAt.fun_add hd2.hasFDerivAt).fun_sub hd3.hasFDerivAt).fderiv
        change fderiv ℝ _ x (EuclideanSpace.single i 1) = _
        rw [hfd_tot]
        simp [AnalysisBase.Domains.partialDeriv]
      rw [hsplit]
      have hterm_sq : AnalysisBase.Domains.partialDeriv i (fun y =>
          (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) / 2) x =
          ∑ j : Fin d,
            AnalysisBase.Domains.partialDeriv j (fun y => u (y, s)) x *
              AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) x := by
        have hhd : HasFDerivAt (fun y =>
            (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) / 2)
            ((1 / 2 : ℝ) • ∑ j : Fin d,
              (2 * AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) x) •
                fderiv ℝ (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) x) x := by
          have hsum_hd : HasFDerivAt (fun y =>
              ∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2)
              (∑ j : Fin d,
                (2 * AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) x) •
                  fderiv ℝ (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) x) x := by
            refine HasFDerivAt.fun_sum fun j _ => ?_
            have hdj := ((hcd_du j).differentiable (by decide) x).hasFDerivAt
            have hsq := hdj.fun_mul hdj
            have hfun_eq : (fun y =>
                AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y *
                  AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) =
                fun y => (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2 := by
              funext y; ring
            rw [hfun_eq] at hsq
            have hderiv_eq : AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) x •
                  fderiv ℝ (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) x +
                AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) x •
                  fderiv ℝ (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) x =
                (2 * AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) x) •
                  fderiv ℝ (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) x := by
              ext w; simp; ring
            rwa [hderiv_eq] at hsq
          have hdiv := hsum_hd.const_mul (1 / 2 : ℝ)
          have hdiv_eq : (fun y => (1 / 2 : ℝ) *
              ∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) =
              fun y =>
                (∑ j : Fin d,
                  (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y) ^ 2) / 2 := by
            funext y; ring
          rwa [hdiv_eq] at hdiv
        have heval := congrArg (fun A => A (EuclideanSpace.single i 1)) hhd.fderiv
        change fderiv ℝ _ x (EuclideanSpace.single i 1) = _
        rw [heval]
        simp only [FunLike.coe_smul, FunLike.coe_sum,
          Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcomm_ij := partialDeriv_comm (hux_s.of_le (by decide)) i j x
        change (1 / 2 : ℝ) * (2 * AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) x *
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) x) = _
        rw [hcomm_ij]
        dsimp only [v]
        ring
      have hterm_lap : AnalysisBase.Domains.partialDeriv i (fun y => ∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j
            (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) y) x =
          ∑ j : Fin d,
            AnalysisBase.Domains.partialDeriv j
              (AnalysisBase.Domains.partialDeriv j (fun y => v (y, s))) x := by
        have hsum_hd : HasFDerivAt (fun y => ∑ j : Fin d,
            AnalysisBase.Domains.partialDeriv j
              (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) y)
            (∑ j : Fin d, fderiv ℝ (AnalysisBase.Domains.partialDeriv j
              (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)))) x) x :=
          HasFDerivAt.fun_sum fun j _ =>
            (((hcd_du j).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
              (by decide) x |>.hasFDerivAt
        have heval := congrArg (fun A => A (EuclideanSpace.single i 1)) hsum_hd.fderiv
        change fderiv ℝ _ x (EuclideanSpace.single i 1) = _
        rw [heval]
        simp only [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        -- Swap `i` past both `j`s using `partialDeriv_comm`.
        change AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv j
            (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)))) x = _
        rw [partialDeriv_comm (hcd_du j) i j x]
        have hinner : AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) =
            AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) := by
          funext y
          exact partialDeriv_comm (hux_s.of_le (by decide)) i j y
        rw [hinner]
      rw [hterm_sq, hterm_lap]
    -- Now integrate `∂_t (v * ρ) = v_t * ρ + v * ρ_t` over `euclideanCell d` using IBP.
    have hprod_dt : ∀ x, derivWithin (fun τ => v (x, τ) * ρ (x, τ)) (Icc 0 T) s =
        derivWithin (fun τ => v (x, τ)) (Icc 0 T) s * ρ (x, s) +
          v (x, s) * derivWithin (fun τ => ρ (x, τ)) (Icc 0 T) s := fun x =>
      ((hasDerivWithinAt_slice_t_derivWithin hT hv x hsT).mul
        (hasDerivWithinAt_slice_t_derivWithin hT hρ x hsT)).derivWithin (uniqueDiffOn_Icc hT s hsT)
    have hρ_dt : ∀ x, derivWithin (fun τ => ρ (x, τ)) (Icc 0 T) s =
        (∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j
            (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y * ρ (y, s)) x) +
        ∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j
            (AnalysisBase.Domains.partialDeriv j (fun y => ρ (y, s))) x :=
      fun x => by linarith [h_adj x s hsT]
    have hpt : ∀ x, derivWithin (fun τ => v (x, τ) * ρ (x, τ)) (Icc 0 T) s =
        ((∑ j : Fin d,
            AnalysisBase.Domains.partialDeriv j (fun y => u (y, s)) x *
              AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) x) * ρ (x, s) +
          AnalysisBase.Domains.partialDeriv i (fun y => V (y, s)) x * ρ (x, s) -
          (∑ j : Fin d,
            AnalysisBase.Domains.partialDeriv j
              (AnalysisBase.Domains.partialDeriv j (fun y => v (y, s))) x) * ρ (x, s)) +
        (v (x, s) * (∑ j : Fin d,
            AnalysisBase.Domains.partialDeriv j
              (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y * ρ (y, s)) x) +
          v (x, s) * (∑ j : Fin d,
            AnalysisBase.Domains.partialDeriv j
              (AnalysisBase.Domains.partialDeriv j (fun y => ρ (y, s))) x)) := by
      intro x
      rw [hprod_dt x, hv_pde x, hρ_dt x]
      ring
    simp_rw [hpt]
    have hdu_cd : ∀ j : Fin d,
        ContDiff ℝ 1 (AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))) := fun j =>
      (hux_s.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
    have hdv_cont : ∀ j : Fin d,
        Continuous (AnalysisBase.Domains.partialDeriv j (fun y => v (y, s))) := fun j =>
      (hvx_s.continuous_fderiv (by decide)).clm_apply continuous_const
    have hflux_cd : ∀ j : Fin d,
        ContDiff ℝ 1
          (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y * ρ (y, s)) :=
      fun j => (hdu_cd j).mul (hρx_s.of_le (by decide))
    have hflux_per : ∀ j : Fin d,
        AnalysisBase.Domains.IsPeriodic
          (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y * ρ (y, s)) := by
      intro j k y
      have hdup : AnalysisBase.Domains.partialDeriv j (fun z => u (z, s))
          (y + WithLp.toLp 2 (fun l => (k l : ℝ))) =
          AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y :=
        (hu_per s hsT).partialDeriv j k y
      have hρp : ρ (y + WithLp.toLp 2 (fun l => (k l : ℝ)), s) = ρ (y, s) := hρ_per s hsT k y
      dsimp only
      rw [hdup, hρp]
    have hi1 : IntegrableOn (fun x =>
        (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j (fun y => u (y, s)) x *
          AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) x) * ρ (x, s))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((continuous_finsetSum univ fun j _ =>
          (hdu_cd j).continuous.mul (hdv_cont j)).mul hρx_s.continuous)
    have hi2 : IntegrableOn (fun x =>
        AnalysisBase.Domains.partialDeriv i (fun y => V (y, s)) x * ρ (x, s))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((((hVx s hsT).continuous_fderiv (by decide)).clm_apply continuous_const).mul
          hρx_s.continuous)
    have hi3 : IntegrableOn (fun x =>
        (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j
          (AnalysisBase.Domains.partialDeriv j (fun y => v (y, s))) x) * ρ (x, s))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((continuous_finsetSum univ fun j _ =>
          (((hvx_s.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous_fderiv
            (by decide)).clm_apply continuous_const).mul hρx_s.continuous)
    have hi4 : IntegrableOn (fun x =>
        v (x, s) * (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j
          (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y * ρ (y, s)) x))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        (hvx_s.continuous.mul (continuous_finsetSum univ fun j _ =>
          ((hflux_cd j).continuous_fderiv (by decide)).clm_apply continuous_const))
    have hi5 : IntegrableOn (fun x =>
        v (x, s) * (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j
          (AnalysisBase.Domains.partialDeriv j (fun y => ρ (y, s))) x))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        (hvx_s.continuous.mul (continuous_finsetSum univ fun j _ =>
          (((hρx_s.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous_fderiv
            (by decide)).clm_apply continuous_const))
    have hi12 : IntegrableOn (fun x =>
        (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j (fun y => u (y, s)) x *
            AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) x) * ρ (x, s) +
          AnalysisBase.Domains.partialDeriv i (fun y => V (y, s)) x * ρ (x, s))
        (AnalysisBase.Domains.euclideanCell d) := hi1.add hi2
    have hi123 : IntegrableOn (fun x =>
        (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j (fun y => u (y, s)) x *
            AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) x) * ρ (x, s) +
          AnalysisBase.Domains.partialDeriv i (fun y => V (y, s)) x * ρ (x, s) -
          (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j
            (AnalysisBase.Domains.partialDeriv j (fun y => v (y, s))) x) * ρ (x, s))
        (AnalysisBase.Domains.euclideanCell d) := hi12.sub hi3
    have hi45 : IntegrableOn (fun x =>
        v (x, s) * (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j
            (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y * ρ (y, s)) x) +
          v (x, s) * (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j
            (AnalysisBase.Domains.partialDeriv j (fun y => ρ (y, s))) x))
        (AnalysisBase.Domains.euclideanCell d) := hi4.add hi5
    rw [integral_add hi123 hi45, integral_sub hi12 hi3, integral_add hi1 hi2, integral_add hi4 hi5]
    have hlap_eq := periodic_laplacian_ibp hvx_s hρx_s hv_per (hρ_per s hsT)
    have hdiv_ibp : (∫ x in AnalysisBase.Domains.euclideanCell d,
        v (x, s) * (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j
          (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y * ρ (y, s)) x)) =
        -(∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j (fun y => u (y, s)) x *
            AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) x) * ρ (x, s)) := by
      have hlhs_j : ∀ j ∈ (univ : Finset (Fin d)),
          IntegrableOn (fun x => v (x, s) * AnalysisBase.Domains.partialDeriv j
            (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, s)) y * ρ (y, s)) x)
            (AnalysisBase.Domains.euclideanCell d) := fun j _ =>
        AnalysisBase.Domains.integrableOn_euclideanCell
          (hvx_s.continuous.mul
            (((hflux_cd j).continuous_fderiv (by decide)).clm_apply continuous_const))
      have hrhs_j : ∀ j ∈ (univ : Finset (Fin d)),
          IntegrableOn (fun x =>
            (AnalysisBase.Domains.partialDeriv j (fun y => u (y, s)) x *
              AnalysisBase.Domains.partialDeriv j (fun y => v (y, s)) x) * ρ (x, s))
            (AnalysisBase.Domains.euclideanCell d) := fun j _ =>
        AnalysisBase.Domains.integrableOn_euclideanCell
          (((hdu_cd j).continuous.mul (hdv_cont j)).mul hρx_s.continuous)
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [integral_finsetSum univ hlhs_j, integral_finsetSum univ hrhs_j, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hibp := periodic_ibp_contDiff_one (hvx_s.of_le (by decide)) (hflux_cd j)
        hv_per (hflux_per j) j
      rw [hibp]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    rw [hlap_eq, hdiv_ibp]
    ring
  have hae : Ioc (0 : ℝ) T =ᵐ[volume] Ioo 0 T := Ioo_ae_eq_Ioc.symm
  rw [setIntegral_congr_set hae, setIntegral_congr_fun measurableSet_Ioo hslice,
    ← setIntegral_congr_set hae] at hftc
  dsimp only [v] at hftc
  linarith

/-! ### Proposition 5.5: Conserved quantities along the inviscid adjoint flow -/

/-- Chain rule for `y ↦ G (y, grad_x u (y, t))` in direction `e_j`. -/
private theorem partialDeriv_comp_grad {d : ℕ}
    {G : Euc d × Euc d → ℝ} (hG : ContDiff ℝ 1 G)
    {u : Euc d → ℝ} (hu : ContDiff ℝ 2 u) (j : Fin d) (x : Euc d) :
    AnalysisBase.Domains.partialDeriv j
      (fun y => G (y, WithLp.toLp 2 (fun k => AnalysisBase.Domains.partialDeriv k u y))) x =
    fderiv ℝ G (x, WithLp.toLp 2 (fun k => AnalysisBase.Domains.partialDeriv k u x))
      (EuclideanSpace.single j 1, 0) +
    ∑ k : Fin d,
      AnalysisBase.Domains.partialDeriv j (AnalysisBase.Domains.partialDeriv k u) x *
        fderiv ℝ G (x, WithLp.toLp 2 (fun k => AnalysisBase.Domains.partialDeriv k u x))
          (0, EuclideanSpace.single k 1) := by
  let g : Euc d → Euc d :=
    fun y => WithLp.toLp 2 (fun k => AnalysisBase.Domains.partialDeriv k u y)
  have hg_cd : ContDiff ℝ 1 g :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun k => (hu.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const)
  have hg_diff : DifferentiableAt ℝ g x := hg_cd.differentiable (by decide) x
  have hcomp : HasFDerivAt (fun y => G (y, g y))
      ((fderiv ℝ G (x, g x)).comp ((ContinuousLinearMap.id ℝ (Euc d)).prod (fderiv ℝ g x))) x :=
    (hG.differentiable (by decide) (x, g x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk hg_diff.hasFDerivAt)
  have heval : AnalysisBase.Domains.partialDeriv j (fun y => G (y, g y)) x =
      fderiv ℝ G (x, g x) (EuclideanSpace.single j 1, fderiv ℝ g x (EuclideanSpace.single j 1)) :=
    congrArg (fun A => A (EuclideanSpace.single j 1)) hcomp.fderiv
  have hvec : (EuclideanSpace.single j (1 : ℝ), fderiv ℝ g x (EuclideanSpace.single j 1)) =
      (EuclideanSpace.single j 1, 0) +
      ∑ k : Fin d, (fderiv ℝ g x (EuclideanSpace.single j 1) k) •
        ((0 : Euc d), EuclideanSpace.single k (1 : ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.snd_sum, zero_add]
      ext m
      simp [EuclideanSpace.single, Pi.single_apply]
  have hgk : ∀ k : Fin d, fderiv ℝ g x (EuclideanSpace.single j 1) k =
      AnalysisBase.Domains.partialDeriv j (AnalysisBase.Domains.partialDeriv k u) x := by
    intro k
    have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    have hfun : (EuclideanSpace.proj (𝕜 := ℝ) k ∘ g) = AnalysisBase.Domains.partialDeriv k u := by
      funext y; rfl
    rw [hfun] at hproj
    exact (congrArg (fun A => A (EuclideanSpace.single j 1)) hproj).symm
  rw [heval, hvec, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, hgk k]

/-- **Conserved quantities along the inviscid adjoint flow** (GPV, Chapter 5, §5.2,
Proposition 5.5, printed pp. 52–53).

Let `u ∈ C²(ℝ^d × [0, T])` (`0 < T`) be spatially periodic and solve the first-order
Hamilton–Jacobi equation `-u_t + H(x, Du) = 0`, and let `ρ ∈ C¹(ℝ^d × [0, T])` be spatially
periodic and solve the inviscid adjoint equation `ρ_t - div(D_p H(x, Du) ρ) = 0`. If `H ∈ C²`
and `F ∈ C¹` are spatially periodic in `x` and satisfy `{H, F} = 0`, then
$$\frac{d}{dt} \int_{\mathbb{T}^d} F(x, Du(x, t))\,\rho(x, t)\,dx = 0$$
for every `t ∈ (0, T)` (and the integral is constant on `[0, T]`). -/
theorem adjoint_conserved_quantity {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {H F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hH : ContDiff ℝ 2 H)
    (hH_per : ∀ p, AnalysisBase.Domains.IsPeriodic (fun x => H (x, p)))
    (hF : ContDiff ℝ 1 F)
    (hF_per : ∀ p, AnalysisBase.Domains.IsPeriodic (fun x => F (x, p)))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        H (x, WithLp.toLp 2 (fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) =
      0)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (fun y =>
              fderiv ℝ H
                (y, WithLp.toLp 2 (fun j =>
                  AnalysisBase.Domains.partialDeriv j (fun z => u (z, t)) y))
                (0, EuclideanSpace.single i 1) * ρ (y, t)) x = 0)
    (hpoisson : ∀ x p,
      (∑ i : Fin d,
        (fderiv ℝ H (x, p) (EuclideanSpace.single i 1, 0) *
            fderiv ℝ F (x, p) (0, EuclideanSpace.single i 1) -
          fderiv ℝ H (x, p) (0, EuclideanSpace.single i 1) *
            fderiv ℝ F (x, p) (EuclideanSpace.single i 1, 0))) = 0) :
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
          F (x, WithLp.toLp 2 (fun i =>
            AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x)) * ρ (x, s))
        0 t := by
  let gradU : Euc d × ℝ → Euc d :=
    fun p => WithLp.toLp 2 (fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1)
  have hgradU_cd : ContDiffOn ℝ 1 gradU (univ ×ˢ Icc 0 T) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp_contDiffOn ?_
    exact contDiffOn_pi.mpr fun i => contDiffOn_partialDeriv_slice hT hu i
  let m : Euc d × ℝ → ℝ := fun p => F (p.1, gradU p) * ρ p
  have hFcomp_cd : ContDiffOn ℝ 1 (fun p : Euc d × ℝ => F (p.1, gradU p)) (univ ×ˢ Icc 0 T) :=
    hF.comp_contDiffOn (contDiffOn_fst.prodMk hgradU_cd)
  have hm_cd : ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T) := hFcomp_cd.mul hρ
  -- Show that `∫ x, m (x, s)` is constant on `Icc 0 T`.
  have hconst : ∀ t ∈ Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0) := by
    intro t ht
    have hftc := integral_sub_eq_integral_derivWithin hT hm_cd ht
    have hzero : ∀ s ∈ Ioo 0 t,
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          derivWithin (fun τ => m (x, τ)) (Icc 0 T) s) = 0 := by
      intro s hs
      have hsIoo : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hsT : s ∈ Icc 0 T := ⟨hsIoo.1.le, hsIoo.2.le⟩
      have hux_s : ContDiff ℝ 2 (fun x => u (x, s)) := contDiff_slice_x hu hsT
      have hρx_s : ContDiff ℝ 1 (fun x => ρ (x, s)) := contDiff_slice_x hρ hsT
      have hgrad_x_cd : ContDiff ℝ 1 (fun x => gradU (x, s)) := contDiff_slice_x hgradU_cd hsT
      have hgrad_per : AnalysisBase.Domains.IsPeriodic (fun x => gradU (x, s)) := by
        intro k x
        ext i
        exact (hu_per s hsT).partialDeriv i k x
      -- Compute `derivWithin (fun τ => F (x, gradU (x, τ))) (Icc 0 T) s` for each `x`.
      have hF_dt : ∀ x : Euc d, derivWithin (fun τ => F (x, gradU (x, τ))) (Icc 0 T) s =
          ∑ k : Fin d,
            AnalysisBase.Domains.partialDeriv k
              (fun y => H (y, gradU (y, s))) x *
              fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1) := by
        intro x
        have hpath_g : HasDerivAt (fun τ => gradU (x, τ))
            (WithLp.toLp 2 (fun k =>
              derivWithin (fun τ =>
                AnalysisBase.Domains.partialDeriv k (fun y => u (y, τ)) x) (Icc 0 T) s)) s := by
          have hmem : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hsIoo.1 hsIoo.2
          have hcomp_k : ∀ k : Fin d, HasDerivAt
              (fun τ => AnalysisBase.Domains.partialDeriv k (fun y => u (y, τ)) x)
              (derivWithin (fun τ =>
                AnalysisBase.Domains.partialDeriv k (fun y => u (y, τ)) x) (Icc 0 T) s) s :=
            fun k =>
              (hasDerivWithinAt_slice_t_derivWithin hT
                (contDiffOn_partialDeriv_slice hT hu k) x hsT).hasDerivAt hmem
          have hpi : HasDerivAt
              (fun τ => fun k : Fin d =>
                AnalysisBase.Domains.partialDeriv k (fun y => u (y, τ)) x)
              (fun k : Fin d => derivWithin (fun τ =>
                AnalysisBase.Domains.partialDeriv k (fun y => u (y, τ)) x) (Icc 0 T) s) s :=
            hasDerivAt_pi.mpr hcomp_k
          let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
          exact e.hasFDerivAt.comp_hasDerivAt s hpi
        have hpair : HasDerivAt (fun τ => ((x : Euc d), gradU (x, τ)))
            ((0 : Euc d), WithLp.toLp 2 (fun k =>
              derivWithin (fun τ =>
                AnalysisBase.Domains.partialDeriv k (fun y => u (y, τ)) x) (Icc 0 T) s)) s :=
          (hasDerivAt_const s (x : Euc d)).prodMk hpath_g
        have hF_hd := ((hF.differentiable (by decide) (x, gradU (x, s))).hasFDerivAt.comp_hasDerivAt
          s hpair).hasDerivWithinAt (s := Icc 0 T)
        change derivWithin (F ∘ fun τ => (x, gradU (x, τ))) (Icc 0 T) s = _
        rw [hF_hd.derivWithin (uniqueDiffOn_Icc hT s hsT)]
        have hvec : ((0 : Euc d), WithLp.toLp 2 (fun k =>
              derivWithin (fun τ =>
                AnalysisBase.Domains.partialDeriv k (fun y => u (y, τ)) x) (Icc 0 T) s)) =
            ∑ k : Fin d,
              (derivWithin (fun τ =>
                AnalysisBase.Domains.partialDeriv k (fun y => u (y, τ)) x) (Icc 0 T) s) •
                ((0 : Euc d), EuclideanSpace.single k (1 : ℝ)) := by
          apply Prod.ext
          · simp [Prod.fst_sum]
          · simp only [Prod.snd_sum]
            ext m
            simp [EuclideanSpace.single, Pi.single_apply]
        rw [hvec, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, derivWithin_partialDeriv_comm hT hu k x hsIoo]
        have hu_dt_eq : (fun y => derivWithin (fun τ => u (y, τ)) (Icc 0 T) s) =
            fun y => H (y, gradU (y, s)) := by
          funext y
          linarith [h_hj y s hsT]
        rw [hu_dt_eq]
      -- Compute `derivWithin (fun τ => m (x, τ)) (Icc 0 T) s` and integrate by parts.
      have hflux_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun y =>
          fderiv ℝ H (y, gradU (y, s)) (0, EuclideanSpace.single i 1) * ρ (y, s)) := by
        intro i
        have hDpH : ContDiff ℝ 1 (fun y =>
            fderiv ℝ H (y, gradU (y, s)) (0, EuclideanSpace.single i 1)) :=
          ((hH.fderiv_right (m := 1) (by decide)).comp
            (contDiff_id.prodMk hgrad_x_cd)).clm_apply contDiff_const
        exact hDpH.mul hρx_s
      have hflux_per : ∀ i : Fin d, AnalysisBase.Domains.IsPeriodic (fun y =>
          fderiv ℝ H (y, gradU (y, s)) (0, EuclideanSpace.single i 1) * ρ (y, s)) := by
        intro i k y
        have hgp : gradU (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = gradU (y, s) :=
          hgrad_per k y
        have hρp : ρ (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = ρ (y, s) :=
          hρ_per s hsT k y
        dsimp only
        rw [hgp, hρp]
        congr 1
        -- Periodicity of `H` in the first variable implies periodicity of `D_p H` in `x`.
        let p := gradU (y, s)
        let Tshift : Euc d → Euc d := fun z => z + WithLp.toLp 2 (fun j => (k j : ℝ))
        have hshift_eq : (fun q => H (Tshift y, q)) = fun q => H (y, q) := by
          funext q
          exact hH_per q k y
        have hd1 : HasFDerivAt (fun q => H (Tshift y, q))
            ((fderiv ℝ H (Tshift y, p)).comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc d))) p :=
          (hH.differentiable (by decide) (Tshift y, p)).hasFDerivAt.comp p
            ((hasFDerivAt_const (Tshift y) p).prodMk (hasFDerivAt_id p))
        have hd2 : HasFDerivAt (fun q => H (y, q))
            ((fderiv ℝ H (y, p)).comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc d))) p :=
          (hH.differentiable (by decide) (y, p)).hasFDerivAt.comp p
            ((hasFDerivAt_const y p).prodMk (hasFDerivAt_id p))
        rw [hshift_eq] at hd1
        have heq := hd1.unique hd2
        simpa using congrArg (fun A => A (EuclideanSpace.single i 1)) heq
      have hFx_cd : ContDiff ℝ 1 (fun y => F (y, gradU (y, s))) :=
        hF.comp (contDiff_id.prodMk hgrad_x_cd)
      have hFx_per : AnalysisBase.Domains.IsPeriodic (fun y => F (y, gradU (y, s))) := by
        intro k y
        have hgp : gradU (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = gradU (y, s) :=
          hgrad_per k y
        dsimp only
        rw [hgp]
        exact hF_per (gradU (y, s)) k y
      have hprod_dt : ∀ x : Euc d, derivWithin (fun τ => m (x, τ)) (Icc 0 T) s =
          (∑ k : Fin d,
            AnalysisBase.Domains.partialDeriv k (fun y => H (y, gradU (y, s))) x *
              fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1)) * ρ (x, s) +
          F (x, gradU (x, s)) * (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i (fun y =>
              fderiv ℝ H (y, gradU (y, s)) (0, EuclideanSpace.single i 1) * ρ (y, s)) x) := by
        intro x
        have hdm := ((hasDerivWithinAt_slice_t_derivWithin hT hFcomp_cd x hsT).fun_mul
          (hasDerivWithinAt_slice_t_derivWithin hT hρ x hsT)).derivWithin
          (uniqueDiffOn_Icc hT s hsT)
        have hρ_dt_x : derivWithin (fun τ => ρ (x, τ)) (Icc 0 T) s =
            ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y =>
              fderiv ℝ H (y, gradU (y, s)) (0, EuclideanSpace.single i 1) * ρ (y, s)) x := by
          linarith [h_adj x s hsT]
        change derivWithin (fun τ => F (x, gradU (x, τ)) * ρ (x, τ)) (Icc 0 T) s = _
        rw [hdm, hF_dt x, hρ_dt_x]
      simp_rw [hprod_dt]
      have hHx_cd : ContDiff ℝ 1 (fun y => H (y, gradU (y, s))) :=
        (hH.of_le (by decide)).comp (contDiff_id.prodMk hgrad_x_cd)
      have hi1 : IntegrableOn (fun x =>
          (∑ k : Fin d, AnalysisBase.Domains.partialDeriv k (fun y => H (y, gradU (y, s))) x *
            fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1)) * ρ (x, s))
          (AnalysisBase.Domains.euclideanCell d) :=
        AnalysisBase.Domains.integrableOn_euclideanCell
          ((continuous_finsetSum univ fun k _ =>
            ((hHx_cd.continuous_fderiv (by decide)).clm_apply continuous_const).mul
              (((hF.continuous_fderiv (by decide)).comp
                (continuous_id.prodMk hgrad_x_cd.continuous)).clm_apply continuous_const)).mul
            hρx_s.continuous)
      have hi2 : IntegrableOn (fun x =>
          F (x, gradU (x, s)) * (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y =>
            fderiv ℝ H (y, gradU (y, s)) (0, EuclideanSpace.single i 1) * ρ (y, s)) x))
          (AnalysisBase.Domains.euclideanCell d) :=
        AnalysisBase.Domains.integrableOn_euclideanCell
          (hFx_cd.continuous.mul (continuous_finsetSum univ fun i _ =>
            ((hflux_cd i).continuous_fderiv (by decide)).clm_apply continuous_const))
      rw [integral_add hi1 hi2]
      -- Integrate the second term by parts on `euclideanCell d`.
      have hdiv_ibp : (∫ x in AnalysisBase.Domains.euclideanCell d,
          F (x, gradU (x, s)) * (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y =>
            fderiv ℝ H (y, gradU (y, s)) (0, EuclideanSpace.single i 1) * ρ (y, s)) x)) =
          -(∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (fun y => F (y, gradU (y, s))) x *
                fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single i 1)) * ρ (x, s)) := by
        have hlhs_i : ∀ i ∈ (univ : Finset (Fin d)),
            IntegrableOn (fun x => F (x, gradU (x, s)) *
              AnalysisBase.Domains.partialDeriv i (fun y =>
                fderiv ℝ H (y, gradU (y, s)) (0, EuclideanSpace.single i 1) * ρ (y, s)) x)
              (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
          AnalysisBase.Domains.integrableOn_euclideanCell
            (hFx_cd.continuous.mul
              (((hflux_cd i).continuous_fderiv (by decide)).clm_apply continuous_const))
        have hrhs_i : ∀ i ∈ (univ : Finset (Fin d)),
            IntegrableOn (fun x =>
              (AnalysisBase.Domains.partialDeriv i (fun y => F (y, gradU (y, s))) x *
                fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single i 1)) * ρ (x, s))
              (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
          AnalysisBase.Domains.integrableOn_euclideanCell
            ((((hFx_cd.continuous_fderiv (by decide)).clm_apply continuous_const).mul
              ((hH.continuous_fderiv (by decide)).comp
                (continuous_id.prodMk hgrad_x_cd.continuous) |>.clm_apply continuous_const)).mul
              hρx_s.continuous)
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [integral_finsetSum univ hlhs_i, integral_finsetSum univ hrhs_i,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hibp := periodic_ibp_contDiff_one hFx_cd (hflux_cd i) hFx_per (hflux_per i) i
        rw [hibp]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        ring
      have hi3 : IntegrableOn (fun x =>
          (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i (fun y => F (y, gradU (y, s))) x *
              fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single i 1)) * ρ (x, s))
          (AnalysisBase.Domains.euclideanCell d) :=
        AnalysisBase.Domains.integrableOn_euclideanCell
          ((continuous_finsetSum univ fun i _ =>
            ((hFx_cd.continuous_fderiv (by decide)).clm_apply continuous_const).mul
              ((hH.continuous_fderiv (by decide)).comp
                (continuous_id.prodMk hgrad_x_cd.continuous) |>.clm_apply continuous_const)).mul
            hρx_s.continuous)
      rw [hdiv_ibp, ← sub_eq_add_neg, ← integral_sub hi1 hi3]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
      -- Pointwise cancellation of second-order terms, leaving `{H, F} * ρ = 0`.
      have hpt_zero :
          (∑ k : Fin d, AnalysisBase.Domains.partialDeriv k (fun y => H (y, gradU (y, s))) x *
              fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1)) -
          (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j (fun y => F (y, gradU (y, s))) x *
              fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single j 1)) = 0 := by
        have hH_ch : ∀ k : Fin d,
            AnalysisBase.Domains.partialDeriv k (fun y => H (y, gradU (y, s))) x =
            fderiv ℝ H (x, gradU (x, s)) (EuclideanSpace.single k 1, 0) +
            ∑ j : Fin d,
              AnalysisBase.Domains.partialDeriv k
                (AnalysisBase.Domains.partialDeriv j (fun y => u (y, s))) x *
                fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single j 1) :=
          fun k => partialDeriv_comp_grad (hH.of_le (by decide)) hux_s k x
        have hF_ch : ∀ j : Fin d,
            AnalysisBase.Domains.partialDeriv j (fun y => F (y, gradU (y, s))) x =
            fderiv ℝ F (x, gradU (x, s)) (EuclideanSpace.single j 1, 0) +
            ∑ k : Fin d,
              AnalysisBase.Domains.partialDeriv j
                (AnalysisBase.Domains.partialDeriv k (fun y => u (y, s))) x *
                fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1) :=
          fun j => partialDeriv_comp_grad hF hux_s j x
        simp_rw [hH_ch, hF_ch, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        have hdouble :
            (∑ k : Fin d, ∑ j : Fin d,
              AnalysisBase.Domains.partialDeriv k
                (AnalysisBase.Domains.partialDeriv j (fun y => u (y, s))) x *
                fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single j 1) *
                fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1)) =
            (∑ j : Fin d, ∑ k : Fin d,
              AnalysisBase.Domains.partialDeriv j
                (AnalysisBase.Domains.partialDeriv k (fun y => u (y, s))) x *
                fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1) *
                fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single j 1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [partialDeriv_comm hux_s k j x]
          ring
        rw [hdouble]
        have hpois := hpoisson x (gradU (x, s))
        rw [Finset.sum_sub_distrib] at hpois
        have hcomm_sum :
            (∑ j : Fin d, fderiv ℝ F (x, gradU (x, s)) (EuclideanSpace.single j 1, 0) *
              fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single j 1)) =
            ∑ i : Fin d, fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single i 1) *
              fderiv ℝ F (x, gradU (x, s)) (EuclideanSpace.single i 1, 0) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        linarith
      calc (∑ k : Fin d, AnalysisBase.Domains.partialDeriv k (fun y => H (y, gradU (y, s))) x *
              fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1)) * ρ (x, s) -
            (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j (fun y => F (y, gradU (y, s))) x *
              fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single j 1)) * ρ (x, s)
          = ((∑ k : Fin d, AnalysisBase.Domains.partialDeriv k (fun y => H (y, gradU (y, s))) x *
                fderiv ℝ F (x, gradU (x, s)) (0, EuclideanSpace.single k 1)) -
              (∑ j : Fin d, AnalysisBase.Domains.partialDeriv j (fun y => F (y, gradU (y, s))) x *
                fderiv ℝ H (x, gradU (x, s)) (0, EuclideanSpace.single j 1))) * ρ (x, s) := by
              ring
        _ = 0 := by rw [hpt_zero, zero_mul]
    have hae : Ioc (0 : ℝ) t =ᵐ[volume] Ioo 0 t := Ioo_ae_eq_Ioc.symm
    rw [setIntegral_congr_set hae, setIntegral_eq_zero_of_forall_eq_zero hzero] at hftc
    exact sub_eq_zero.mp hftc
  intro t ht
  have hwithin : HasDerivWithinAt (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s))
      0 (Icc 0 T) t :=
    (hasDerivWithinAt_const t (Icc 0 T)
      (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0))).congr
      (fun s hs => hconst s hs) (hconst t ⟨ht.1.le, ht.2.le⟩)
  exact hwithin.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **Conservation of the Hamiltonian integral along the inviscid adjoint flow** (GPV, Chapter 5,
§5.2, Proposition 5.5, first statement, printed pp. 52–53): special case `F = H` of
`adjoint_conserved_quantity`, since `{H, H} = 0`. -/
theorem adjoint_hamiltonian_conserved {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hH : ContDiff ℝ 2 H)
    (hH_per : ∀ p, AnalysisBase.Domains.IsPeriodic (fun x => H (x, p)))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        H (x, WithLp.toLp 2 (fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) =
      0)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (fun y =>
              fderiv ℝ H
                (y, WithLp.toLp 2 (fun j =>
                  AnalysisBase.Domains.partialDeriv j (fun z => u (z, t)) y))
                (0, EuclideanSpace.single i 1) * ρ (y, t)) x = 0) :
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
          H (x, WithLp.toLp 2 (fun i =>
            AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x)) * ρ (x, s))
        0 t :=
  adjoint_conserved_quantity hT hu hu_per hρ hρ_per hH hH_per (hH.of_le (by decide)) hH_per
    h_hj h_adj fun x p => Finset.sum_eq_zero fun i _ => by ring

end PDEBase.FokkerPlanck
