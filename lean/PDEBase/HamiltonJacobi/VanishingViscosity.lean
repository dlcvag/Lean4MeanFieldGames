/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StrictLocalMaxStability
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.SecondOrderTest

/-!
# Vanishing Viscosity Method for Hamilton–Jacobi Equations

This file formalizes Theorem 1.13 (`Existence of viscosity solution via vanishing viscosity
method.`, `chapter1-HJ.tex`, lines 659–675; proof lines 677–700) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

We prove the result in two parts:
1. `PDEBase.HamiltonJacobi.viscositySolution_of_vanishing_viscosity`: if `u_k` are solutions of
   `∂_t u_k + H(D_x u_k) = ε_k Δ_x u_k` on `(0, ∞) × ℝ^d` (continuous on `(0, ∞) × ℝ^d`,
   differentiable in `t`, and `C²` in `x`) with `ε_k > 0`, `ε_k → 0`, and `u_k → u` locally
   uniformly on `(0, ∞) × ℝ^d`, then `u` is a viscosity solution of `∂_t u + H(D_x u) = 0` on
   `(0, ∞) × ℝ^d` for any continuous `H`. The proof follows Tran (lines 682–699), using
   `isViscositySubsolution_iff_contDiffOn_infty` to test against `C^∞` functions, the space-time
   form of Lemma 1.12, and the second-derivative test `Δ(u_k - ψ) ≤ 0` at local maxima.
2. `PDEBase.HamiltonJacobi.exists_vanishing_viscosity_limit`: given the uniform a priori bound
   `|∂_t u_k| + ‖D_x u_k‖ ≤ C` on `(0, ∞) × ℝ^d` and initial datum `u_k(0, x) = u₀(x)`, Arzelà–
   Ascoli (`BoundedContinuousFunction.arzela_ascoli`) on exhausting compact cylinders
   `[0, m + 1] × closedBall 0 (m + 1)` together with diagonal extraction yields a subsequence
   `u_{σ j}` converging locally uniformly on `[0, ∞) × ℝ^d` to a continuous viscosity solution `u`
   with `u(0, x) = u₀(x)`.

## Main declarations

* `PDEBase.HamiltonJacobi.viscositySolution_of_vanishing_viscosity`: vanishing viscosity limit
  is a viscosity solution (Tran Theorem 1.13, PDE part).
* `PDEBase.HamiltonJacobi.exists_vanishing_viscosity_limit`: compactness and existence of a
  vanishing viscosity limit (Tran Theorem 1.13, full theorem).
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Open-set space-time form of Lemma 1.12 -/

private theorem exists_isLocalMax_subseq_spacetime {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {u : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {v φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu_cont : ∀ k, ContinuousOn (u k) (I ×ˢ Set.univ))
    (hφ_cont : ContinuousOn φ (I ×ˢ Set.univ))
    (htend : TendstoLocallyUniformlyOn u v atTop (I ×ˢ Set.univ))
    (hstrict : ∀ᶠ z in 𝓝[≠] (t₀, x₀), v z - φ z < v (t₀, x₀) - φ (t₀, x₀)) :
    ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × EuclideanSpace ℝ (Fin d)),
      StrictMono σ ∧
      (∀ m, (z m).1 ∈ I) ∧
      (∀ m, IsLocalMax (fun y => u (σ m) y - φ y) (z m)) ∧
      Tendsto z atTop (𝓝 (t₀, x₀)) := by
  obtain ⟨σ, z, hσ, hz_mem, hz_max, hz_tend⟩ :=
    exists_isLocalMax_subseq_tendsto_of_strictLocalMax_on (hI.prod isOpen_univ)
      (Set.mk_mem_prod ht₀ (Set.mem_univ x₀)) hu_cont hφ_cont htend hstrict
  exact ⟨σ, z, hσ, fun m => (hz_mem m).1, hz_max, hz_tend⟩

/-! ### Second-derivative test for the Laplacian at a local maximum -/

private theorem laplacian_nonpos_of_isLocalMax {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffAt ℝ 2 g x) (hmax : IsLocalMax g x) :
    Laplacian.laplacian g x ≤ 0 := by
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
      (EuclideanSpace.basisFun (Fin d) ℝ)) x
  rw [hlap]
  refine Finset.sum_nonpos fun i _ => ?_
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hessian_apply_self_nonpos_of_isLocalMax hg hmax _

/-! ### Spatial Laplacian of a smooth space-time function is continuous -/

private theorem spatial_laplacian_eq_sum_spacetime {d : ℕ}
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffAt ℝ 2 ψ (t, x)) :
    Laplacian.laplacian (fun y => ψ (t, y)) x =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 ψ (t, x)
        ![(0, EuclideanSpace.basisFun (Fin d) ℝ i),
          (0, EuclideanSpace.basisFun (Fin d) ℝ i)] := by
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => ψ (t, y))
      (EuclideanSpace.basisFun (Fin d) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun i _ => ?_
  set e := EuclideanSpace.basisFun (Fin d) ℝ i
  let emb : EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := fun y => (t, y)
  let inrL := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hemb_d : ∀ y, HasFDerivAt emb inrL y := fun y =>
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  have hψ_ev : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ ψ z :=
    (hψ.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hfd_ev : fderiv ℝ (fun y => ψ (t, y)) =ᶠ[𝓝 x] fun y => (fderiv ℝ ψ (emb y)).comp inrL := by
    have hev_y : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ (emb y) :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hψ_ev
    filter_upwards [hev_y] with y hy
    exact (hy.hasFDerivAt.comp y (hemb_d y)).fderiv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (t, x) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcompL : HasFDerivAt (fun y => (fderiv ℝ ψ (emb y)).comp inrL)
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
          (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrL).comp
        ((fderiv ℝ (fderiv ℝ ψ) (t, x)).comp inrL)) x :=
    (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrL).hasFDerivAt).comp x
      (hfd_diff.hasFDerivAt.comp x (hemb_d x))
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y => ψ (t, y))) x =
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
          (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrL).comp
        ((fderiv ℝ (fderiv ℝ ψ) (t, x)).comp inrL)) :=
    (hcompL.congr_of_eventuallyEq hfd_ev).fderiv
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfd2]
  simp [inrL]

private theorem continuousAt_spatial_laplacian {d : ℕ}
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioi (0 : ℝ))
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiffOn ℝ ∞ ψ (Set.Ioi 0 ×ˢ Set.univ)) :
    ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      Laplacian.laplacian (fun y => ψ (z.1, y)) z.2) (t₀, x₀) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Ioi.prod isOpen_univ
  have hev : (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        Laplacian.laplacian (fun y => ψ (z.1, y)) z.2) =ᶠ[𝓝 (t₀, x₀)]
      fun z => ∑ i : Fin d, iteratedFDeriv ℝ 2 ψ z
        ![(0, EuclideanSpace.basisFun (Fin d) ℝ i),
          (0, EuclideanSpace.basisFun (Fin d) ℝ i)] := by
    filter_upwards [hopen.mem_nhds ⟨ht₀, trivial⟩] with z hz
    have hψz : ContDiffAt ℝ 2 ψ z := (hψ.contDiffAt (hopen.mem_nhds hz)).of_le (by simp)
    exact spatial_laplacian_eq_sum_spacetime hψz
  rw [continuousAt_congr hev]
  have hit_cont : ContinuousAt (iteratedFDeriv ℝ 2 ψ) (t₀, x₀) :=
    ((hψ.contDiffAt (hopen.mem_nhds ⟨ht₀, trivial⟩)).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).continuousAt_iteratedFDeriv (by simp)
  exact tendsto_finsetSum Finset.univ fun i _ =>
    (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 => ℝ × EuclideanSpace ℝ (Fin d)) ℝ
      ![(0, EuclideanSpace.basisFun (Fin d) ℝ i),
        (0, EuclideanSpace.basisFun (Fin d) ℝ i)]).continuous.continuousAt.comp hit_cont

/-! ### Part 1: Vanishing viscosity limit is a viscosity solution -/

private theorem viscositySubsolution_of_vanishing_viscosity {d : ℕ}
    {H : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ} (hH_cont : Continuous H)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_tend : Tendsto ε atTop (𝓝 0))
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (huk_cont : ∀ k, ContinuousOn (uk k) (Set.Ioi 0 ×ˢ Set.univ))
    (huk_diff_t : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun s => uk k (s, x)) t)
    (huk_c2_x : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      ContDiffAt ℝ 2 (fun y => uk k (t, y)) x)
    (huk_pde : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => uk k (s, x)) t + H (fderiv ℝ (fun y => uk k (t, y)) x) =
        ε k * Laplacian.laplacian (fun y => uk k (t, y)) x)
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (Set.Ioi 0 ×ˢ Set.univ)) :
    IsViscositySubsolution (Set.Ioi 0) (fun _ _ p => H p) u := by
  have hu_cont : ContinuousOn u (Set.Ioi 0 ×ˢ Set.univ) :=
    hu_tend.continuousOn (Filter.Frequently.of_forall huk_cont)
  have hH_on : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => H q.2.2)
      (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) :=
    (hH_cont.comp (continuous_snd.comp continuous_snd)).continuousOn
  rw [isViscositySubsolution_iff_contDiffOn_infty isOpen_Ioi hH_on hu_cont]
  intro φ hφ t₀ ht₀ x₀ hmax
  -- Perturb φ to ψ so u - ψ has a strict local max at (t₀, x₀) with the same derivative
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => φ z + (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2
  have h1_cd : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 - t₀) ^ 2) :=
    (contDiff_fst.sub contDiff_const).pow 2
  have h2_cd : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2 - x₀‖ ^ 2) :=
    (contDiff_snd.sub contDiff_const).norm_sq ℝ
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Set.Ioi 0 ×ˢ Set.univ) :=
    (hφ.add h1_cd.contDiffOn).add h2_cd.contDiffOn
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Ioi.prod isOpen_univ
  have hfd_ψ : fderiv ℝ ψ (t₀, x₀) = fderiv ℝ φ (t₀, x₀) := by
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀, x₀) :=
      ((hφ.contDiffAt (hopen.mem_nhds ⟨ht₀, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
    have hd1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 - t₀) ^ 2)
        (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (t₀, x₀) := by
      have hsub1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.1 - t₀)
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) (t₀, x₀) :=
        hasFDerivAt_fst.sub_const t₀
      simpa [sub_self] using hsub1.pow 2
    have hd2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2 - x₀‖ ^ 2)
        (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (t₀, x₀) := by
      have hsub2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 - x₀)
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) (t₀, x₀) :=
        hasFDerivAt_snd.sub_const x₀
      simpa [sub_self] using hsub2.norm_sq
    simpa using ((hfd_φ.fun_add hd1).fun_add hd2).fderiv
  have hmax_nhds : IsLocalMax (fun p => u p - φ p) (t₀, x₀) :=
    hmax.isLocalMax (hopen.mem_nhds ⟨ht₀, trivial⟩)
  have hstrict : ∀ᶠ z in 𝓝[≠] (t₀, x₀), u z - ψ z < u (t₀, x₀) - ψ (t₀, x₀) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax_nhds] with z hz hne
    have hquad_pos : 0 < (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2 := by
      by_cases h1 : z.1 = t₀
      · have h2 : z.2 ≠ x₀ := fun h2 => hne (Prod.ext h1 h2)
        have hpos : 0 < ‖z.2 - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h2))
        linarith [sq_nonneg (z.1 - t₀)]
      · have hpos : 0 < (z.1 - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        linarith [sq_nonneg ‖z.2 - x₀‖]
    have hψ₀ : ψ (t₀, x₀) = φ (t₀, x₀) := by simp [ψ]
    dsimp only [ψ] at *
    linarith
  -- Apply Lemma 1.12 (open-set space-time form)
  obtain ⟨σ, z, hσ_strict, hz_I, hz_max, hz_tend⟩ :=
    exists_isLocalMax_subseq_spacetime isOpen_Ioi ht₀ huk_cont hψ_cd.continuousOn hu_tend hstrict
  let inrCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  -- At each z m, first derivatives match and Δ u_{σ m} ≤ Δ ψ
  have hineq : ∀ m,
      fderiv ℝ ψ (z m) (1, 0) + H ((fderiv ℝ ψ (z m)).comp inrCLM) ≤
        ε (σ m) * Laplacian.laplacian (fun y => ψ ((z m).1, y)) (z m).2 := fun m => by
    have hψ_zm : ContDiffAt ℝ ∞ ψ (z m) := hψ_cd.contDiffAt (hopen.mem_nhds ⟨hz_I m, trivial⟩)
    have hψ_diff_zm : DifferentiableAt ℝ ψ (z m) := hψ_zm.differentiableAt (by simp)
    have hψ_fd_zm : HasFDerivAt ψ (fderiv ℝ ψ (z m)) ((z m).1, (z m).2) := by
      simpa [Prod.mk.eta] using hψ_diff_zm.hasFDerivAt
    -- Time derivative equality
    have ht_tend_z : Tendsto (fun s : ℝ => (s, (z m).2)) (𝓝 (z m).1) (𝓝 (z m)) := by
      simpa [Prod.mk.eta] using
        (continuous_id.prodMk continuous_const).continuousAt.tendsto (x := (z m).1)
    have ht_max : IsLocalMax (fun s => uk (σ m) (s, (z m).2) - ψ (s, (z m).2)) (z m).1 := by
      rw [IsLocalMax, IsMaxFilter]
      simpa [Prod.mk.eta] using ht_tend_z.eventually (hz_max m)
    have hψ_t_hasDeriv :
        HasDerivAt (fun s => ψ (s, (z m).2)) (fderiv ℝ ψ (z m) (1, 0)) (z m).1 := by
      simpa [Function.comp_def] using
        hψ_fd_zm.comp_hasDerivAt (z m).1
          ((hasDerivAt_id (z m).1).prodMk (hasDerivAt_const (z m).1 (z m).2))
    have hψ_t_diff : DifferentiableAt ℝ (fun s => ψ (s, (z m).2)) (z m).1 :=
      hψ_t_hasDeriv.differentiableAt
    have ht_zero : deriv (fun s => uk (σ m) (s, (z m).2) - ψ (s, (z m).2)) (z m).1 = 0 :=
      ht_max.deriv_eq_zero
    have ht_sub : deriv (fun s => uk (σ m) (s, (z m).2) - ψ (s, (z m).2)) (z m).1 =
        deriv (fun s => uk (σ m) (s, (z m).2)) (z m).1 - deriv (fun s => ψ (s, (z m).2)) (z m).1 :=
      ((huk_diff_t (σ m) (z m).1 (hz_I m) (z m).2).hasDerivAt.sub hψ_t_diff.hasDerivAt).deriv
    have hψ_t_eq : deriv (fun s => ψ (s, (z m).2)) (z m).1 = fderiv ℝ ψ (z m) (1, 0) :=
      hψ_t_hasDeriv.deriv
    have ht_eq : deriv (fun s => uk (σ m) (s, (z m).2)) (z m).1 = fderiv ℝ ψ (z m) (1, 0) := by
      linarith
    -- Spatial gradient equality
    have hx_tend_z : Tendsto (fun y : EuclideanSpace ℝ (Fin d) => ((z m).1, y))
        (𝓝 (z m).2) (𝓝 (z m)) := by
      simpa [Prod.mk.eta] using
        (continuous_const.prodMk continuous_id).continuousAt.tendsto (x := (z m).2)
    have hx_max : IsLocalMax (fun y => uk (σ m) ((z m).1, y) - ψ ((z m).1, y)) (z m).2 := by
      rw [IsLocalMax, IsMaxFilter]
      simpa [Prod.mk.eta] using hx_tend_z.eventually (hz_max m)
    have hψ_c2_x : ContDiffAt ℝ 2 (fun y => ψ ((z m).1, y)) (z m).2 :=
      (hψ_zm.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp (z m).2
        (contDiff_const.prodMk contDiff_id).contDiffAt
    have hu_diff_x : DifferentiableAt ℝ (fun y => uk (σ m) ((z m).1, y)) (z m).2 :=
      (huk_c2_x (σ m) (z m).1 (hz_I m) (z m).2).differentiableAt (by norm_num)
    have hψ_diff_x : DifferentiableAt ℝ (fun y => ψ ((z m).1, y)) (z m).2 :=
      hψ_c2_x.differentiableAt (by norm_num)
    have hx_zero : fderiv ℝ (fun y => uk (σ m) ((z m).1, y) - ψ ((z m).1, y)) (z m).2 = 0 :=
      hx_max.fderiv_eq_zero
    have hx_sub : fderiv ℝ (fun y => uk (σ m) ((z m).1, y) - ψ ((z m).1, y)) (z m).2 =
        fderiv ℝ (fun y => uk (σ m) ((z m).1, y)) (z m).2 -
          fderiv ℝ (fun y => ψ ((z m).1, y)) (z m).2 :=
      (hu_diff_x.hasFDerivAt.fun_sub hψ_diff_x.hasFDerivAt).fderiv
    have hψ_x_eq : fderiv ℝ (fun y => ψ ((z m).1, y)) (z m).2 = (fderiv ℝ ψ (z m)).comp inrCLM :=
      (hψ_fd_zm.comp (z m).2
        ((hasFDerivAt_const (z m).1 (z m).2).prodMk (hasFDerivAt_id (z m).2))).fderiv
    have hx_eq : fderiv ℝ (fun y => uk (σ m) ((z m).1, y)) (z m).2 =
        (fderiv ℝ ψ (z m)).comp inrCLM := by
      rw [← hψ_x_eq]
      exact sub_eq_zero.mp (hx_sub.symm.trans hx_zero)
    -- Laplacian inequality Δ u_{σ m} ≤ Δ ψ
    have hlap_diff : Laplacian.laplacian
        (fun y => uk (σ m) ((z m).1, y) - ψ ((z m).1, y)) (z m).2 ≤ 0 :=
      laplacian_nonpos_of_isLocalMax
        ((huk_c2_x (σ m) (z m).1 (hz_I m) (z m).2).sub hψ_c2_x) hx_max
    have hlap_sub : Laplacian.laplacian
        (fun y => uk (σ m) ((z m).1, y) - ψ ((z m).1, y)) (z m).2 =
        Laplacian.laplacian (fun y => uk (σ m) ((z m).1, y)) (z m).2 -
          Laplacian.laplacian (fun y => ψ ((z m).1, y)) (z m).2 :=
      (huk_c2_x (σ m) (z m).1 (hz_I m) (z m).2).laplacian_sub hψ_c2_x
    have hlap_le : Laplacian.laplacian (fun y => uk (σ m) ((z m).1, y)) (z m).2 ≤
        Laplacian.laplacian (fun y => ψ ((z m).1, y)) (z m).2 := by linarith
    -- Substitute into the viscous PDE
    have hpde := huk_pde (σ m) (z m).1 (hz_I m) (z m).2
    rw [ht_eq, hx_eq] at hpde
    rw [hpde]
    exact mul_le_mul_of_nonneg_left hlap_le (hε_pos (σ m)).le
  -- Pass to the limit m → ∞
  have hfd_cont : ContinuousAt (fderiv ℝ ψ) (t₀, x₀) :=
    ((hψ_cd.contDiffAt (hopen.mem_nhds ⟨ht₀, trivial⟩)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv one_ne_zero
  have hfd_tend : Tendsto (fun m => fderiv ℝ ψ (z m)) atTop (𝓝 (fderiv ℝ ψ (t₀, x₀))) :=
    hfd_cont.tendsto.comp hz_tend
  have htime_tend : Tendsto (fun m => fderiv ℝ ψ (z m) (1, 0)) atTop
      (𝓝 (fderiv ℝ ψ (t₀, x₀) (1, 0))) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.tendsto _
      |>.comp hfd_tend
  have hspace_tend : Tendsto (fun m => (fderiv ℝ ψ (z m)).comp inrCLM) atTop
      (𝓝 ((fderiv ℝ ψ (t₀, x₀)).comp inrCLM)) := by
    have hcomp_cont : Continuous (fun L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ =>
        L.comp inrCLM) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrCLM |>.continuous
    exact hcomp_cont.continuousAt.tendsto.comp hfd_tend
  have hlhs_tend : Tendsto
      (fun m => fderiv ℝ ψ (z m) (1, 0) + H ((fderiv ℝ ψ (z m)).comp inrCLM)) atTop
      (𝓝 (fderiv ℝ ψ (t₀, x₀) (1, 0) + H ((fderiv ℝ ψ (t₀, x₀)).comp inrCLM))) :=
    htime_tend.add (hH_cont.continuousAt.tendsto.comp hspace_tend)
  have hlap_tend : Tendsto (fun m => Laplacian.laplacian (fun y => ψ ((z m).1, y)) (z m).2) atTop
      (𝓝 (Laplacian.laplacian (fun y => ψ (t₀, y)) x₀)) :=
    (continuousAt_spatial_laplacian ht₀ hψ_cd).tendsto.comp hz_tend
  have hrhs_tend : Tendsto
      (fun m => ε (σ m) * Laplacian.laplacian (fun y => ψ ((z m).1, y)) (z m).2) atTop
      (𝓝 0) := by
    simpa using (hε_tend.comp hσ_strict.tendsto_atTop).mul hlap_tend
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hineq)
  simpa only [hfd_ψ, inrCLM] using hlim

/-- **Vanishing viscosity limit is a viscosity solution** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Theorem 1.13, label
`Existence of viscosity solution via vanishing viscosity method.`, `chapter1-HJ.tex`,
lines 659–675; proof lines 682–699):

If `H` is continuous, `ε_k > 0` with `ε_k → 0`, and `u_k` are solutions of
`∂_t u_k + H(D_x u_k) = ε_k Δ_x u_k` on `(0, ∞) × ℝ^d` (continuous on `(0, ∞) × ℝ^d`,
differentiable in `t`, and `C²` in `x`) converging locally uniformly on `(0, ∞) × ℝ^d` to `u`,
then `u` is a viscosity solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝ^d`. -/
theorem viscositySolution_of_vanishing_viscosity {d : ℕ}
    {H : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ} (hH_cont : Continuous H)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_tend : Tendsto ε atTop (𝓝 0))
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (huk_cont : ∀ k, ContinuousOn (uk k) (Set.Ioi 0 ×ˢ Set.univ))
    (huk_diff_t : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun s => uk k (s, x)) t)
    (huk_c2_x : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      ContDiffAt ℝ 2 (fun y => uk k (t, y)) x)
    (huk_pde : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => uk k (s, x)) t + H (fderiv ℝ (fun y => uk k (t, y)) x) =
        ε k * Laplacian.laplacian (fun y => uk k (t, y)) x)
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (Set.Ioi 0 ×ˢ Set.univ)) :
    IsViscositySolution (Set.Ioi 0) (fun _ _ p => H p) u := by
  refine ⟨viscositySubsolution_of_vanishing_viscosity hH_cont hε_pos hε_tend
      huk_cont huk_diff_t huk_c2_x huk_pde hu_tend, ?_⟩
  rw [isViscositySupersolution_iff_neg]
  have hH_neg : Continuous (fun p => -H (-p)) := (hH_cont.comp continuous_neg).neg
  have huk_neg_cont : ∀ k, ContinuousOn (-uk k) (Set.Ioi 0 ×ˢ Set.univ) :=
    fun k => (huk_cont k).neg
  have huk_neg_diff_t : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun s => (-uk k) (s, x)) t :=
    fun k t ht x => (huk_diff_t k t ht x).neg
  have huk_neg_c2_x : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      ContDiffAt ℝ 2 (fun y => (-uk k) (t, y)) x :=
    fun k t ht x => (huk_c2_x k t ht x).neg
  have huk_neg_pde : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => (-uk k) (s, x)) t + (-H (-(fderiv ℝ (fun y => (-uk k) (t, y)) x))) =
        ε k * Laplacian.laplacian (fun y => (-uk k) (t, y)) x := fun k t ht x => by
    have h1 : deriv (fun s => (-uk k) (s, x)) t = -deriv (fun s => uk k (s, x)) t := by
      change deriv (-(fun s => uk k (s, x))) t = _
      exact deriv.neg
    have h2 : fderiv ℝ (fun y => (-uk k) (t, y)) x = -fderiv ℝ (fun y => uk k (t, y)) x := by
      change fderiv ℝ (-(fun y => uk k (t, y))) x = _
      exact fderiv_neg
    have h3 : Laplacian.laplacian (fun y => (-uk k) (t, y)) x =
        -Laplacian.laplacian (fun y => uk k (t, y)) x := by
      change Laplacian.laplacian (-(fun y => uk k (t, y))) x = _
      exact congrFun InnerProductSpace.laplacian_neg x
    rw [h1, h2, neg_neg, h3]
    have hpde := huk_pde k t ht x
    linarith
  have hu_neg_tend : TendstoLocallyUniformlyOn (fun k => -uk k) (-u) atTop
      (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hu_tend ⊢
    intro δ hδ z hz
    obtain ⟨t, ht_nhds, ht_ev⟩ := hu_tend δ hδ z hz
    refine ⟨t, ht_nhds, ?_⟩
    filter_upwards [ht_ev] with k hk y hy
    simpa [Pi.neg_apply, dist_neg_neg] using hk y hy
  exact viscositySubsolution_of_vanishing_viscosity hH_neg hε_pos hε_tend
    huk_neg_cont huk_neg_diff_t huk_neg_c2_x huk_neg_pde hu_neg_tend

/-! ### Part 2: Arzelà–Ascoli compactness and diagonal extraction (Theorem 1.13) -/

private theorem lipschitz_on_halfspace_of_deriv_bound {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cont : ContinuousOn v (Set.Ici 0 ×ˢ Set.univ))
    (hv_diff_t : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun s => v (s, x)) t)
    (hv_diff_x : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun y => v (t, y)) x)
    (hv_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      |deriv (fun s => v (s, x)) t| + ‖fderiv ℝ (fun y => v (t, y)) x‖ ≤ C) :
    ∀ z₁ ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
    ∀ z₂ ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      |v z₁ - v z₂| ≤ (2 * C) * dist z₁ z₂ := by
  -- Helper: Lipschitz in time for fixed x
  have htime : ∀ (x : EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ), 0 ≤ t₁ → 0 ≤ t₂ →
      |v (t₁, x) - v (t₂, x)| ≤ C * |t₁ - t₂| := by
    intro x t₁ t₂ ht₁ ht₂
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [abs_sub_comm (v (t₁, x)), abs_sub_comm t₁ t₂]
      exact this t₂ t₁ ht₂ ht₁ (le_of_not_ge hle)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun s => v (s, x)) (Set.Icc t₁ t₂) :=
        hv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨le_trans ht₁ hs.1, trivial⟩
      have hdiff : DifferentiableOn ℝ (fun s => v (s, x)) (Set.Ioo t₁ t₂) := fun s hs =>
        (hv_diff_t s (lt_of_le_of_lt ht₁ hs.1) x).differentiableWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun s => v (s, x)) hlt hcont hdiff
      have hder_le : |deriv (fun s => v (s, x)) c| ≤ C := by
        have hb := hv_bound c (lt_of_le_of_lt ht₁ hc_mem.1) x
        linarith [norm_nonneg (fderiv ℝ (fun y => v (c, y)) x)]
      have hsub : v (t₂, x) - v (t₁, x) = deriv (fun s => v (s, x)) c * (t₂ - t₁) := by
        rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [abs_sub_comm, hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm,
        abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hder_le (sub_pos.mpr hlt).le
  -- Helper: Lipschitz in space for fixed t ≥ 0
  have hspace : ∀ (t : ℝ), 0 ≤ t → ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      |v (t, x₁) - v (t, x₂)| ≤ C * ‖x₁ - x₂‖ := by
    intro t ht x₁ x₂
    have hspace_pos : ∀ s : ℝ, 0 < s → |v (s, x₁) - v (s, x₂)| ≤ C * ‖x₁ - x₂‖ := by
      intro s hs
      have hbd := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun y => v (s, y)) (s := Set.univ) (C := C)
        (fun y _ => hv_diff_x s hs y)
        (fun y _ => by
          have hb := hv_bound s hs y
          linarith [abs_nonneg (deriv (fun s' => v (s', y)) s)])
        convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)
      simpa [Real.norm_eq_abs] using hbd
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · -- Pass s → 0⁺ using continuity of v at (0, x₁) and (0, x₂)
      have h1 : Tendsto (fun n : ℕ => v (1 / ((n : ℝ) + 1), x₁)) atTop (𝓝 (v (0, x₁))) := by
        have ht0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1), x₁)) atTop
            (𝓝[Set.Ici 0 ×ˢ Set.univ] (0, x₁)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds)
            (Eventually.of_forall fun n =>
              ⟨show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity, trivial⟩)
        exact (hv_cont (0, x₁) ⟨(le_rfl : (0 : ℝ) ≤ 0), trivial⟩).tendsto.comp ht0
      have h2 : Tendsto (fun n : ℕ => v (1 / ((n : ℝ) + 1), x₂)) atTop (𝓝 (v (0, x₂))) := by
        have ht0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1), x₂)) atTop
            (𝓝[Set.Ici 0 ×ˢ Set.univ] (0, x₂)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds)
            (Eventually.of_forall fun n =>
              ⟨show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity, trivial⟩)
        exact (hv_cont (0, x₂) ⟨(le_rfl : (0 : ℝ) ≤ 0), trivial⟩).tendsto.comp ht0
      exact le_of_tendsto (h1.sub h2).abs
        (Eventually.of_forall fun n => hspace_pos (1 / ((n : ℝ) + 1)) (by positivity))
    · exact hspace_pos t ht_pos
  -- Combine time and space bounds
  intro z₁ hz₁ z₂ hz₂
  have htri : |v z₁ - v z₂| ≤ |v (z₁.1, z₁.2) - v (z₂.1, z₁.2)| +
      |v (z₂.1, z₁.2) - v (z₂.1, z₂.2)| := by
    rw [show v z₁ - v z₂ = (v (z₁.1, z₁.2) - v (z₂.1, z₁.2)) +
      (v (z₂.1, z₁.2) - v (z₂.1, z₂.2)) by ring]
    exact abs_add_le _ _
  have h1 : |v (z₁.1, z₁.2) - v (z₂.1, z₁.2)| ≤ C * dist z₁ z₂ := by
    have := htime z₁.2 z₁.1 z₂.1 hz₁.1 hz₂.1
    rw [← Real.dist_eq] at this
    exact le_trans this (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
  have h2 : |v (z₂.1, z₁.2) - v (z₂.1, z₂.2)| ≤ C * dist z₁ z₂ := by
    have := hspace z₂.1 hz₂.1 z₁.2 z₂.2
    rw [← dist_eq_norm] at this
    exact le_trans this (mul_le_mul_of_nonneg_left (le_max_right _ _) hC)
  linarith

private theorem exists_uniform_subseq_on_compact {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    {M : ℝ}
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (huk_cont : ∀ k, ContinuousOn (uk k) K)
    (huk_bdd : ∀ k, ∀ z ∈ K, |uk k z| ≤ M)
    (huk_lip : ∀ k, ∀ z₁ ∈ K, ∀ z₂ ∈ K, |uk k z₁ - uk k z₂| ≤ (2 * C) * dist z₁ z₂)
    (τ : ℕ → ℕ) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∃ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        TendstoUniformlyOn (fun j => uk (τ (ρ j))) g atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  classical
  let f : ℕ → (K →ᵇ ℝ) := fun j =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z : K => uk (τ j) z.1,
        (huk_cont (τ j)).comp_continuous continuous_subtype_val fun z => z.2⟩
  let A : Set (K →ᵇ ℝ) := Set.range f
  have hin_s : ∀ (g : K →ᵇ ℝ) (z : K), g ∈ A → g z ∈ Metric.closedBall (0 : ℝ) M := by
    rintro _ z ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact huk_bdd (τ j) z.1 z.2
  have hequi : Equicontinuous ((↑) : A → K → ℝ) := by
    intro z₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (2 * C + 1), div_pos hε (by positivity), fun z hz ⟨_, ⟨j, rfl⟩⟩ => ?_⟩
    have hlip := huk_lip (τ j) z.1 z.2 z₀.1 z₀.2
    rw [Real.dist_eq]
    have hlt : (2 * C) * dist z.1 z₀.1 < ε := by
      have hd : dist z.1 z₀.1 < ε / (2 * C + 1) := hz
      have hle : (2 * C) * dist z.1 z₀.1 ≤ (2 * C) * (ε / (2 * C + 1)) :=
        mul_le_mul_of_nonneg_left hd.le (by positivity)
      have hlt2 : (2 * C) * (ε / (2 * C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * C + 1)]
        nlinarith
      exact lt_of_le_of_lt hle hlt2
    dsimp [f]
    rw [abs_sub_comm]
    exact lt_of_le_of_lt hlip hlt
  have hcomp_cl : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall 0 M) A hin_s hequi
  have hf_mem : ∀ j, f j ∈ closure A := fun j => subset_closure ⟨j, rfl⟩
  obtain ⟨g, _, ρ, hρ_strict, hg_tend⟩ := hcomp_cl.tendsto_subseq hf_mem
  refine ⟨ρ, hρ_strict, fun z => if hz : z ∈ K then g ⟨z, hz⟩ else 0, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_tend ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N, fun j hj z hz => ?_⟩
  have hdist := hN j hj
  dsimp only [Function.comp_apply] at hdist
  have hpt : dist (f (ρ j) ⟨z, hz⟩) (g ⟨z, hz⟩) ≤ dist (f (ρ j)) g :=
    BoundedContinuousFunction.dist_coe_le_dist (f := f (ρ j)) (g := g) ⟨z, hz⟩
  have hlt : dist (g ⟨z, hz⟩) (uk (τ (ρ j)) z) < ε := by
    rw [dist_comm]
    exact lt_of_le_of_lt hpt hdist
  simpa [hz] using hlt

/-- **Existence of a viscosity solution via the vanishing viscosity method** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.13, label
`Existence of viscosity solution via vanishing viscosity method.`, `chapter1-HJ.tex`,
lines 659–675; proof lines 677–700):

Suppose `H` is continuous, `ε_k > 0` with `ε_k → 0`, and `u_k` are solutions of
`∂_t u_k + H(D_x u_k) = ε_k Δ_x u_k` on `(0, ∞) × ℝ^d` (continuous on `[0, ∞) × ℝ^d`,
differentiable in `t` and `C²` in `x` on `(0, ∞) × ℝ^d`), with initial datum `u_k(0, x) = u₀(x)`
and uniform derivative bound `|∂_t u_k| + ‖D_x u_k‖ ≤ C` on `(0, ∞) × ℝ^d`.
Then there exist a strictly increasing subsequence `σ : ℕ → ℕ` and a continuous function
`u` on `[0, ∞) × ℝ^d` such that `u_{σ j} → u` locally uniformly on `[0, ∞) × ℝ^d`,
`u(0, x) = u₀(x)` for all `x`, and `u` is a viscosity solution of `∂_t u + H(D_x u) = 0` on
`(0, ∞) × ℝ^d`. -/
theorem exists_vanishing_viscosity_limit {d : ℕ}
    {H : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ} (hH_cont : Continuous H)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_tend : Tendsto ε atTop (𝓝 0))
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (huk_cont : ∀ k, ContinuousOn (uk k) (Set.Ici 0 ×ˢ Set.univ))
    (huk_diff_t : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun s => uk k (s, x)) t)
    (huk_c2_x : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      ContDiffAt ℝ 2 (fun y => uk k (t, y)) x)
    (huk_pde : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => uk k (s, x)) t + H (fderiv ℝ (fun y => uk k (t, y)) x) =
        ε k * Laplacian.laplacian (fun y => uk k (t, y)) x)
    (huk_init : ∀ k, ∀ x : EuclideanSpace ℝ (Fin d), uk k (0, x) = u₀ x)
    (huk_bound : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      |deriv (fun s => uk k (s, x)) t| + ‖fderiv ℝ (fun y => uk k (t, y)) x‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono σ ∧
      ContinuousOn u (Set.Ici 0 ×ˢ Set.univ) ∧
      TendstoLocallyUniformlyOn (fun j => uk (σ j)) u atTop (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x) ∧
      IsViscositySolution (Set.Ioi 0) (fun _ _ p => H p) u := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ici 0 ×ˢ Set.univ
  have huk_lip : ∀ k, ∀ z₁ ∈ S, ∀ z₂ ∈ S, |uk k z₁ - uk k z₂| ≤ (2 * C) * dist z₁ z₂ :=
    fun k => lipschitz_on_halfspace_of_deriv_bound hC (huk_cont k) (huk_diff_t k)
      (fun t ht x => (huk_c2_x k t ht x).differentiableAt (by norm_num)) (huk_bound k)
  -- Exhausting compact sets K m = [0, m + 1] × closedBall 0 (m + 1)
  let K : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun m => Set.Icc (0 : ℝ) ((m : ℝ) + 1) ×ˢ Metric.closedBall 0 ((m : ℝ) + 1)
  have hK_comp : ∀ m, IsCompact (K m) := fun m =>
    isCompact_Icc.prod (isCompact_closedBall 0 ((m : ℝ) + 1))
  have hK_sub : ∀ m, K m ⊆ S := fun m z hz => ⟨hz.1.1, trivial⟩
  have huk_bdd_K : ∀ m k, ∀ z ∈ K m, |uk k z| ≤ (2 * C) * ((m : ℝ) + 1) + |u₀ 0| := by
    intro m k z hz
    have h0_S : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ∈ S := ⟨(le_rfl : (0 : ℝ) ≤ 0), trivial⟩
    have hlip := huk_lip k z (hK_sub m hz) (0, 0) h0_S
    have hdist : dist z ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ≤ (m : ℝ) + 1 := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hz.1.1, dist_zero_right]
      exact max_le hz.1.2 (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)
    have hinit0 : uk k (0, 0) = u₀ 0 := huk_init k 0
    have htri : |uk k z| ≤ |uk k z - uk k (0, 0)| + |uk k (0, 0)| := by
      simpa using abs_add_le (uk k z - uk k (0, 0)) (uk k (0, 0))
    rw [hinit0] at hlip htri
    nlinarith
  -- Step function for diagonal extraction
  have hstep : ∀ (m : ℕ) (τ : ℕ → ℕ),
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        ∃ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          TendstoUniformlyOn (fun j => uk (τ (ρ j))) g atTop (K m) := fun m τ =>
    exists_uniform_subseq_on_compact hC (hK_comp m)
      (fun k => (huk_cont k).mono (hK_sub m)) (huk_bdd_K m)
      (fun k z₁ hz₁ z₂ hz₂ => huk_lip k z₁ (hK_sub m hz₁) z₂ (hK_sub m hz₂)) τ
  choose stepρ hstepρ_strict stepg hstepg_tend using hstep
  -- Define nested subsequences σ_seq m recursively
  let σ_seq : ℕ → ℕ → ℕ :=
    Nat.rec (stepρ 0 id) (fun m prev => prev ∘ stepρ (m + 1) prev)
  have hσ_seq_strict : ∀ m, StrictMono (σ_seq m) := by
    intro m
    induction m with
    | zero => exact hstepρ_strict 0 id
    | succ m ih => exact ih.comp (hstepρ_strict (m + 1) (σ_seq m))
  -- For m ≤ n, σ_seq n factors through σ_seq m via a strictly increasing map
  have hfactor : ∀ m n, m ≤ n → ∃ φ : ℕ → ℕ, StrictMono φ ∧ σ_seq n = σ_seq m ∘ φ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k hmk ih =>
      obtain ⟨φ, hφ, heq⟩ := ih
      refine ⟨φ ∘ stepρ (k + 1) (σ_seq k), hφ.comp (hstepρ_strict (k + 1) (σ_seq k)), ?_⟩
      change σ_seq k ∘ stepρ (k + 1) (σ_seq k) = _
      rw [heq]
      rfl
  -- Diagonal subsequence σ j = σ_seq j j
  let σ : ℕ → ℕ := fun j => σ_seq j j
  have hσ_strict : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    change σ_seq j j < σ_seq j (stepρ (j + 1) (σ_seq j) (j + 1))
    exact hσ_seq_strict j (lt_of_le_of_lt ((hstepρ_strict (j + 1) (σ_seq j)).id_le j)
      (hstepρ_strict (j + 1) (σ_seq j) (Nat.lt_succ_self j)))
  -- Define the limit u pointwise via limUnder
  let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => limUnder atTop (fun j => uk (σ j) z)
  -- Show uniform convergence of uk (σ j) to u on every K m
  have hunif_K : ∀ m, TendstoUniformlyOn (fun j => uk (σ j)) u atTop (K m) := by
    intro m
    -- Get the uniform limit function gm on K m for σ_seq m
    let gm : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      match m with
      | 0 => stepg 0 id
      | m' + 1 => stepg (m' + 1) (σ_seq m')
    have hgm_tend : TendstoUniformlyOn (fun j => uk (σ_seq m j)) gm atTop (K m) := by
      cases m with
      | zero => exact hstepg_tend 0 id
      | succ m' => exact hstepg_tend (m' + 1) (σ_seq m')
    -- First show uk (σ j) → gm uniformly on K m
    have hdiag_gm : TendstoUniformlyOn (fun j => uk (σ j)) gm atTop (K m) := by
      rw [Metric.tendstoUniformlyOn_iff] at hgm_tend ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hgm_tend δ hδ)
      rw [Filter.eventually_atTop]
      refine ⟨max m N, fun j hj z hz => ?_⟩
      obtain ⟨φ, hφ_strict, hφ_eq⟩ := hfactor m j (le_of_max_le_left hj)
      have hσ_eq : σ j = σ_seq m (φ j) := congrFun hφ_eq j
      have hφ_ge : N ≤ φ j := le_trans (le_of_max_le_right hj) (hφ_strict.id_le j)
      rw [hσ_eq]
      exact hN (φ j) hφ_ge z hz
    -- Identify u = gm on K m
    have hu_eq : ∀ z ∈ K m, u z = gm z := fun z hz =>
      (hdiag_gm.tendsto_at hz).limUnder_eq
    rw [Metric.tendstoUniformlyOn_iff] at hdiag_gm ⊢
    intro δ hδ
    filter_upwards [hdiag_gm δ hδ] with j hj z hz
    rw [hu_eq z hz]
    exact hj z hz
  -- Deduce locally uniform convergence on S = [0, ∞) × ℝ^d
  have hu_tend_S : TendstoLocallyUniformlyOn (fun j => uk (σ j)) u atTop S := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro δ hδ z hz
    let m : ℕ := Nat.ceil (max z.1 ‖z.2‖) + 1
    have hKm_nhds : K m ∈ 𝓝[S] z := by
      rw [mem_nhdsWithin]
      refine ⟨Metric.ball z 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, ?_⟩
      intro y ⟨hy_ball, hy_S⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hy_ball
      have hm_ge : max z.1 ‖z.2‖ ≤ (Nat.ceil (max z.1 ‖z.2‖) : ℝ) := Nat.le_ceil _
      have hy1 : y.1 ≤ (m : ℝ) + 1 := by
        have h1 : y.1 - z.1 < 1 := lt_of_le_of_lt (le_abs_self _) hy_ball.1
        have h2 : z.1 ≤ (Nat.ceil (max z.1 ‖z.2‖) : ℝ) := le_trans (le_max_left _ _) hm_ge
        push_cast [m]
        linarith
      have hy2 : ‖y.2‖ ≤ (m : ℝ) + 1 := by
        have h1 : ‖y.2‖ - ‖z.2‖ ≤ ‖y.2 - z.2‖ := norm_sub_norm_le y.2 z.2
        have h2 : ‖z.2‖ ≤ (Nat.ceil (max z.1 ‖z.2‖) : ℝ) := le_trans (le_max_right _ _) hm_ge
        push_cast [m]
        linarith
      exact ⟨⟨hy_S.1, hy1⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hy2⟩
    exact ⟨K m, hKm_nhds, Metric.tendstoUniformlyOn_iff.mp (hunif_K m) δ hδ⟩
  -- Continuity of u on S, initial condition, and viscosity solution on (0, ∞) × ℝ^d
  have hu_cont : ContinuousOn u S :=
    hu_tend_S.continuousOn (Filter.Frequently.of_forall fun j => huk_cont (σ j))
  have hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x := fun x => by
    have hpt : Tendsto (fun j => uk (σ j) (0, x)) atTop (𝓝 (u (0, x))) :=
      hu_tend_S.tendsto_at ⟨(le_rfl : (0 : ℝ) ≤ 0), trivial⟩
    have hconst : (fun j => uk (σ j) (0, x)) = fun _ => u₀ x := funext fun j => huk_init (σ j) x
    rw [hconst] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  have hIoi_sub : Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ S :=
    Set.prod_mono Set.Ioi_subset_Ici_self Subset.rfl
  have hu_sol : IsViscositySolution (Set.Ioi 0) (fun _ _ p => H p) u :=
    viscositySolution_of_vanishing_viscosity hH_cont (fun j => hε_pos (σ j))
      (hε_tend.comp hσ_strict.tendsto_atTop)
      (fun j => (huk_cont (σ j)).mono hIoi_sub)
      (fun j => huk_diff_t (σ j))
      (fun j => huk_c2_x (σ j))
      (fun j => huk_pde (σ j))
      (hu_tend_S.mono hIoi_sub)
  exact ⟨σ, u, hσ_strict, hu_cont, hu_tend_S, hu_init, hu_sol⟩

end PDEBase.HamiltonJacobi
