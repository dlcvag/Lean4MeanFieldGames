/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.HamiltonJacobi.ViscosityOpen

/-!
# Viscosity solutions of Hamilton–Jacobi equations: definitions and consistency

Following L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 10.1
(printed pp. 579–586), and the conventions of `docs/HAMILTON_JACOBI_PLAN.md`, we define viscosity
subsolutions, supersolutions, and solutions of the first-order Hamilton–Jacobi equation
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d` for a time set `I ⊆ ℝ` (covering both the infinite
horizon `I = (0, ∞)` of Evans §10.1 and the finite horizon `I = (0, T)` of Evans §10.2), and
prove:

* Equivalence with smooth (`C^∞`) domain test functions
  (`isViscositySubsolution_iff_contDiffOn_infty`, `isViscositySupersolution_iff_contDiffOn_infty`,
  `isViscositySolution_iff_contDiffOn_infty`):
  when `I` is open and `u` and `H` are continuous on `I × ℝ^d`, testing against globally `C^1`
  functions on `ℝ × ℝ^d` is equivalent to testing against `C^∞(I × ℝ^d)` functions as in
  Evans §10.1.1 (16)–(17) (printed pp. 582–583), via the mollification argument of Evans §10.1.2,
  proof of Theorem 1, Step 2 (printed pp. 585–586).
* Touching by a `C^1` function (`exists_contDiff_one_touching_above`,
  `exists_contDiff_one_touching_below`): Evans §10.1.2, Lemma (printed p. 584). If
  `u : ℝ^n → ℝ` is continuous and differentiable at `x₀`, there exists `v ∈ C^1(ℝ^n)` with
  `u x₀ = v x₀` such that `u - v` has a strict local maximum (respectively, strict local minimum)
  at `x₀`.
* Consistency (`isViscositySubsolution_of_classical`, `isViscositySupersolution_of_classical`,
  `isViscositySolution_of_classical`, `viscositySubsolution_pde_le_zero_of_differentiableAt`,
  `viscositySupersolution_pde_ge_zero_of_differentiableAt`,
  `viscositySolution_pde_eq_zero_of_differentiableAt`,
  `pde_eq_zero_of_contDiffOn_infty_viscosity`): Evans §10.1.2 (printed pp. 583–584) and Theorem 1
  (printed p. 585). Every classical (pointwise differentiable) subsolution, supersolution, or
  solution is a viscosity subsolution, supersolution, or solution, and conversely any continuous
  viscosity subsolution, supersolution, or solution on `I × ℝ^d` (`I` open) satisfies the PDE
  inequality or equality at every interior point where it is differentiable.

## Main declarations

* `PDEBase.HamiltonJacobi.IsViscositySubsolution`: viscosity subsolution on `I × ℝ^d`.
* `PDEBase.HamiltonJacobi.IsViscositySupersolution`: viscosity supersolution on `I × ℝ^d`.
* `PDEBase.HamiltonJacobi.IsViscositySolution`: viscosity solution on `I × ℝ^d`.
* `PDEBase.HamiltonJacobi.isViscositySolution_iff_contDiffOn_infty`: equivalence between `C^1`
  and `C^∞` test functions under continuity of `u` and `H`.
* `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above`: Evans §10.1.2, Lemma (p. 584).
* `PDEBase.HamiltonJacobi.isViscositySolution_of_classical`: classical solutions are viscosity
  solutions (Evans §10.1.2, pp. 583–584).
* `PDEBase.HamiltonJacobi.viscositySolution_pde_eq_zero_of_differentiableAt`: viscosity solutions
  satisfy the Hamilton–Jacobi equation at points of differentiability (Evans §10.1.2, Theorem 1,
  p. 585).
-/

open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Convolution NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Partial derivative helpers for space-time functions -/

private theorem deriv_time_eq_fderiv_apply
    {d : ℕ} {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w (t₀, x₀)) :
    deriv (fun s => w (s, x₀)) t₀ = fderiv ℝ w (t₀, x₀) (1, 0) := by
  have hemb : HasDerivAt (fun s : ℝ => (s, x₀)) (1, 0) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
  exact (hw.hasFDerivAt.comp_hasDerivAt t₀ hemb).deriv

private theorem fderiv_space_eq_fderiv_comp_inr
    {d : ℕ} {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w (t₀, x₀)) :
    fderiv ℝ (fun y => w (t₀, y)) x₀ =
      (fderiv ℝ w (t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  have hemb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (t₀, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x₀ :=
    (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
  exact (hw.hasFDerivAt.comp x₀ hemb).fderiv

/-- `u` is a viscosity supersolution of `∂ₜ u + H(t, x, D_x u) = 0` if and only if `-u` is a
viscosity subsolution of `∂ₜ u - H(t, x, -D_x u) = 0`. -/
theorem isViscositySupersolution_iff_neg
    {d : ℕ} (I : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsViscositySupersolution I H u ↔
      IsViscositySubsolution I (fun t x p => -H t x (-p)) (-u) := by
  constructor
  · intro hsup φ hφ t₀ ht₀ x₀ hmax
    have hmin : IsLocalMinOn (fun p => u p - (-φ) p) (I ×ˢ univ) (t₀, x₀) := by
      filter_upwards [hmax] with p hp
      simp only [Pi.neg_apply, sub_neg_eq_add] at hp ⊢
      linarith
    have hineq := hsup (-φ) hφ.neg t₀ ht₀ x₀ hmin
    have hfd : fderiv ℝ (-φ) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) := fderiv_neg
    have hcomp :
        -(fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
          (fderiv ℝ (-φ) (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [hfd]
      rfl
    dsimp only
    rw [hcomp]
    have h1 : fderiv ℝ (-φ) (t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      rw [hfd, neg_apply]
    linarith
  · intro hsub φ hφ t₀ ht₀ x₀ hmin
    have hmax : IsLocalMaxOn (fun p => (-u) p - (-φ) p) (I ×ˢ univ) (t₀, x₀) := by
      filter_upwards [hmin] with p hp
      simp only [Pi.neg_apply] at hp ⊢
      linarith
    have hineq := hsub (-φ) hφ.neg t₀ ht₀ x₀ hmax
    have hfd : fderiv ℝ (-φ) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) := fderiv_neg
    have hcomp :
        -(fderiv ℝ (-φ) (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
          (fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [hfd]
      ext v
      simp
    dsimp only at hineq
    rw [hcomp] at hineq
    have h1 : fderiv ℝ (-φ) (t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      rw [hfd, neg_apply]
    linarith

/-! ### Classical solutions are viscosity solutions (Evans §10.1.2, pp. 583–584) -/

/-- **Classical subsolutions are viscosity subsolutions** (Evans, *Partial Differential Equations*,
2nd ed., §10.1.2, printed pp. 583–584).

Let `I` be open. If `u` is differentiable at every point `(t, x) ∈ I × ℝ^d` and satisfies
`∂_t u(t, x) + H(t, x, D_x u(t, x)) ≤ 0` pointwise on `I × ℝ^d`, then `u` is a viscosity
subsolution on `I × ℝ^d`. Openness is needed because the definition tests with maxima relative to
`I × ℝ^d`: at a point on the boundary of `I` in time such a maximum doesn't force
`D(u - φ) = 0`. Because `DifferentiableAt ℝ u (t, x)` is assumed at every `(t, x)` in
`I × ℝ^d`, both `deriv (fun s => u (s, x)) t` and `fderiv ℝ (fun y => u (t, y)) x` are genuine
derivatives rather than junk values. -/
theorem isViscositySubsolution_of_classical
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hdu : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ u (t, x))
    (hpde : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x) ≤ 0) :
    IsViscositySubsolution I H u := by
  intro φ hφ t₀ ht₀ x₀ hmax
  replace hmax := (isLocalMaxOn_prod_univ_iff hI ht₀ x₀).mp hmax
  have hu₀ : DifferentiableAt ℝ u (t₀, x₀) := hdu t₀ ht₀ x₀
  have hφ₀ : DifferentiableAt ℝ φ (t₀, x₀) := hφ.differentiable one_ne_zero (t₀, x₀)
  have hzero : fderiv ℝ (fun p => u p - φ p) (t₀, x₀) = 0 := hmax.fderiv_eq_zero
  have hsub : fderiv ℝ (fun p => u p - φ p) (t₀, x₀) =
      fderiv ℝ u (t₀, x₀) - fderiv ℝ φ (t₀, x₀) :=
    (hu₀.hasFDerivAt.sub hφ₀.hasFDerivAt).fderiv
  have heq : fderiv ℝ φ (t₀, x₀) = fderiv ℝ u (t₀, x₀) :=
    (sub_eq_zero.mp (hsub.symm.trans hzero)).symm
  rw [heq, ← deriv_time_eq_fderiv_apply hu₀, ← fderiv_space_eq_fderiv_comp_inr hu₀]
  exact hpde t₀ ht₀ x₀

/-- **Classical supersolutions are viscosity supersolutions** (Evans, *Partial Differential
Equations*, 2nd ed., §10.1.2, printed pp. 583–584).

Let `I` be open. If `u` is differentiable at every point `(t, x) ∈ I × ℝ^d` and satisfies
`0 ≤ ∂_t u(t, x) + H(t, x, D_x u(t, x))` pointwise on `I × ℝ^d`, then `u` is a viscosity
supersolution on `I × ℝ^d`. -/
theorem isViscositySupersolution_of_classical
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hdu : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ u (t, x))
    (hpde : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
      0 ≤ deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x)) :
    IsViscositySupersolution I H u := by
  intro φ hφ t₀ ht₀ x₀ hmin
  replace hmin := (isLocalMinOn_prod_univ_iff hI ht₀ x₀).mp hmin
  have hu₀ : DifferentiableAt ℝ u (t₀, x₀) := hdu t₀ ht₀ x₀
  have hφ₀ : DifferentiableAt ℝ φ (t₀, x₀) := hφ.differentiable one_ne_zero (t₀, x₀)
  have hzero : fderiv ℝ (fun p => u p - φ p) (t₀, x₀) = 0 := hmin.fderiv_eq_zero
  have hsub : fderiv ℝ (fun p => u p - φ p) (t₀, x₀) =
      fderiv ℝ u (t₀, x₀) - fderiv ℝ φ (t₀, x₀) :=
    (hu₀.hasFDerivAt.sub hφ₀.hasFDerivAt).fderiv
  have heq : fderiv ℝ φ (t₀, x₀) = fderiv ℝ u (t₀, x₀) :=
    (sub_eq_zero.mp (hsub.symm.trans hzero)).symm
  rw [heq, ← deriv_time_eq_fderiv_apply hu₀, ← fderiv_space_eq_fderiv_comp_inr hu₀]
  exact hpde t₀ ht₀ x₀

/-- **Classical solutions are viscosity solutions** (Evans, *Partial Differential Equations*,
2nd ed., §10.1.2, printed pp. 583–584).

Let `I` be open. If `u` is differentiable at every point `(t, x) ∈ I × ℝ^d` and satisfies
`∂_t u(t, x) + H(t, x, D_x u(t, x)) = 0` pointwise on `I × ℝ^d`, then `u` is a viscosity solution
on `I × ℝ^d`. Evans states this for `u ∈ C^1(ℝ^n × [0, ∞))` on `I = (0, ∞)`; pointwise
differentiability on `I × ℝ^d` is weaker and requires neither boundedness, uniform continuity, nor
continuity of `H`. -/
theorem isViscositySolution_of_classical
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hdu : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ u (t, x))
    (hpde : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x) = 0) :
    IsViscositySolution I H u :=
  ⟨isViscositySubsolution_of_classical hI hdu fun t ht x => (hpde t ht x).le,
    isViscositySupersolution_of_classical hI hdu fun t ht x => (hpde t ht x).ge⟩

/-! ### Equivalence between `C^1` and `C^∞` test functions (Evans §10.1.2, pp. 585–586) -/

private theorem hasFDerivAt_norm_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt hsq
  have hcomp := hsqrt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hfun : (Real.sqrt ∘ fun y : E => ‖y‖ ^ 2) = fun y : E => ‖y‖ := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq (norm_nonneg x)] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hnx]

private theorem contDiff_cutoff_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsOpen s) {n : ℕ∞}
    {φ : E → ℝ} (hφ : ContDiffOn ℝ n φ s)
    {z₀ : E} {r : ℝ} (hr : 0 < r) (hball : closedBall z₀ (2 * r) ⊆ s) :
    let χ : ContDiffBump z₀ := ⟨r, 2 * r, hr, by linarith⟩
    ContDiff ℝ n (fun p => χ p * φ p) ∧
      HasCompactSupport (fun p => χ p * φ p) ∧
      (fun p => χ p * φ p) =ᶠ[𝓝 z₀] φ := by
  intro χ
  have htsupp : tsupport (χ : E → ℝ) ⊆ s := by
    rw [χ.tsupport_eq]
    exact hball
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_, χ.hasCompactSupport.mul_right, ?_⟩
  · by_cases hp : p ∈ s
    · exact ((χ.contDiff (n := n)).contDiffAt).mul (hφ.contDiffAt (hs.mem_nhds hp))
    · have hp_not : p ∉ tsupport (χ : E → ℝ) := fun hmem => hp (htsupp hmem)
      have hev : (fun q => χ q * φ q) =ᶠ[𝓝 p] 0 := by
        filter_upwards [isClosed_tsupport (χ : E → ℝ) |>.isOpen_compl.mem_nhds hp_not] with q hq
        have hχ0 : χ q = 0 := image_eq_zero_of_notMem_tsupport hq
        simp [hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [ball_mem_nhds z₀ hr] with p hp
    have h1 : χ p = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hp)
    simp [h1]

/-- A compactly supported `C¹` function on a finite-dimensional real Banach space with a Haar
measure is the uniform limit of `C^∞` functions whose derivatives converge locally uniformly in the
sense of sequences: if `km → ∞` and `zm → z₀`, then `D(v (km m)) (zm m) → Dφ₂ z₀`. The `v k` are
mollifications of `φ₂`. -/
theorem exists_smooth_approx_c1_compactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {φ₂ : E → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂) (hφ₂_supp : HasCompactSupport φ₂) :
    ∃ v : ℕ → E → ℝ,
      (∀ k : ℕ, ContDiff ℝ ∞ (v k)) ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ p : E, |v k p - φ₂ p| ≤ ε) ∧
      (∀ (km : ℕ → ℕ) (zm : ℕ → E) (z₀ : E),
        Tendsto km atTop atTop → Tendsto zm atTop (𝓝 z₀) →
        Tendsto (fun m => fderiv ℝ (v (km m)) (zm m)) atTop (𝓝 (fderiv ℝ φ₂ z₀))) := by
  let μH : Measure E := Measure.addHaar
  let ψ : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact div_lt_div_of_pos_left one_pos hk (by linarith)⟩
  have hψ_rOut : Tendsto (fun k : ℕ => (ψ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let v : ℕ → E → ℝ := fun k =>
    (ψ k).normed μH ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ), μH] φ₂
  have hv_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (v k) := fun k =>
    (ψ k).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
      (ψ k).contDiff_normed (hφ₂.continuous.locallyIntegrable (μ := μH))
  have hv_unif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ p : E, |v k p - φ₂ p| ≤ ε := by
    intro ε hε
    have huc : UniformContinuous φ₂ := hφ₂_supp.uniformContinuous_of_continuous hφ₂.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    obtain ⟨K, hK⟩ := (hψ_rOut.eventually (gt_mem_nhds hδ_pos)).exists_forall_of_atTop
    refine ⟨K, fun k hk p => ?_⟩
    have hdist := ContDiffBump.dist_normed_convolution_le (φ := ψ k) (μ := μH)
      (g := φ₂) (x₀ := p) (ε := ε) hφ₂.continuous.aestronglyMeasurable fun y hy => by
        have hyδ : dist y p < δ := lt_trans (mem_ball.mp hy) (hK k hk)
        exact (hδ hyδ).le
    simpa [v, Real.dist_eq] using hdist
  have hv_fd : ∀ k : ℕ, ∀ p : E,
      fderiv ℝ (v k) p =
        ((ψ k).normed μH ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] ℝ), μH]
          fderiv ℝ φ₂) p := by
    intro k p
    have hconv := hφ₂_supp.hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
      (((ψ k).contDiff_normed (μ := μH) (n := 1)).continuous.locallyIntegrable (μ := μH)) hφ₂ p
    have hL : (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompR E =
        ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] ℝ) := by
      ext c A
      rfl
    rw [hL] at hconv
    exact hconv.fderiv
  refine ⟨v, hv_smooth, hv_unif, fun km zm z₀ hkm_atTop hzm_tendsto => ?_⟩
  simp_rw [hv_fd]
  have hφ₂_fd_cont : Continuous (fderiv ℝ φ₂) := (contDiff_one_iff_fderiv.mp hφ₂).2
  exact ContDiffBump.convolution_tendsto_right (φ := fun m => ψ (km m)) (μ := μH)
    (g := fun _ => fderiv ℝ φ₂) (hψ_rOut.comp hkm_atTop)
    (Eventually.of_forall fun _ => hφ₂_fd_cont.aestronglyMeasurable)
    ((hφ₂_fd_cont.tendsto z₀).comp tendsto_snd) hzm_tendsto

/-- **Equivalence between `C^1` and `C^∞` test functions for viscosity subsolutions**
(Evans, *Partial Differential Equations*, 2nd ed., §10.1.1 (16), printed p. 583, and §10.1.2,
proof of Theorem 1, Step 2, printed pp. 585–586).

When the time set `I` is open and `u` and `H` are continuous on `I × ℝ^d`, `IsViscositySubsolution`
(testing against globally `C^1` functions on `ℝ × ℝ^d`) holds if and only if the subsolution
inequality holds for every smooth function `φ ∈ C^∞(I × ℝ^d)` at every local maximum of `u - φ`
in `I × ℝ^d`. -/
theorem isViscositySubsolution_iff_contDiffOn_infty
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (I ×ˢ Set.univ)) :
    IsViscositySubsolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 := by
  have hs_open : IsOpen (I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    hI.prod isOpen_univ
  constructor
  · intro hsub φ hφ t₀ ht₀ x₀ hmax
    have hz₀_mem : (t₀, x₀) ∈ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨ht₀, trivial⟩
    obtain ⟨R, hR_pos, hR_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hs_open.mem_nhds hz₀_mem)
    have hr : 0 < R / 2 := half_pos hR_pos
    have hball : closedBall (t₀, x₀) (2 * (R / 2)) ⊆ I ×ˢ Set.univ := by
      simpa [mul_div_cancel₀ R two_ne_zero] using hR_sub
    let χ₀ : ContDiffBump (t₀, x₀) := ⟨R / 2, 2 * (R / 2), hr, by linarith⟩
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => χ₀ p * φ p
    obtain ⟨hψ_smooth, _, hψ_eq⟩ : ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 (t₀, x₀)] φ :=
      contDiff_cutoff_mul hs_open hφ hr hball
    have hmax_glob : IsLocalMax (fun p => u p - φ p) (t₀, x₀) :=
      hmax.isLocalMax (hs_open.mem_nhds hz₀_mem)
    have hmax_ψ : IsLocalMax (fun p => u p - ψ p) (t₀, x₀) := by
      have hψ_at : ψ (t₀, x₀) = φ (t₀, x₀) := hψ_eq.self_of_nhds
      filter_upwards [hmax_glob, hψ_eq] with p hp hp_eq
      rw [hp_eq, hψ_at]
      exact hp
    have hfd : fderiv ℝ ψ (t₀, x₀) = fderiv ℝ φ (t₀, x₀) := hψ_eq.fderiv_eq
    have hineq := hsub ψ (hψ_smooth.of_le (by simp)) t₀ ht₀ x₀ (hmax_ψ.isLocalMaxOn _)
    rwa [hfd] at hineq
  · intro hsmooth φ hφ t₀ ht₀ x₀ hmax
    replace hmax := (isLocalMaxOn_prod_univ_iff hI ht₀ x₀).mp hmax
    let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (t₀, x₀)
    have hz₀_mem : z₀ ∈ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨ht₀, trivial⟩
    let e := toEuclidean (E := ℝ × EuclideanSpace ℝ (Fin d))
    let q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => ‖e (p - z₀)‖ ^ 2
    have hq_smooth : ContDiff ℝ ∞ q :=
      (contDiff_norm_sq ℝ).comp (e.contDiff.comp (contDiff_id.sub contDiff_const))
    have hq_zero : q z₀ = 0 := by simp [q]
    have hq_pos : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p ≠ z₀ → 0 < q p := by
      intro p hp
      have hne : e (p - z₀) ≠ 0 := by
        intro he0
        apply hp
        exact sub_eq_zero.mp (e.injective (by simpa using he0))
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hq_fderiv : fderiv ℝ q z₀ = 0 := by
      have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => e (p - z₀))
          (e : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] _) z₀ :=
        e.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub (hasFDerivAt_const z₀ z₀))
          |>.congr_fderiv (by simp)
      have h2 : HasFDerivAt q
          (2 • (innerSL ℝ (e (z₀ - z₀))).comp
            (e : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] _)) z₀ :=
        h1.norm_sq
      rw [h2.fderiv]
      simp
    let φ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => φ p + q p
    have hφ₁ : ContDiff ℝ 1 φ₁ := hφ.add (hq_smooth.of_le (by simp))
    have hφ₁_z₀ : φ₁ z₀ = φ z₀ := by simp [φ₁, hq_zero]
    have hφ₁_fd : fderiv ℝ φ₁ z₀ = fderiv ℝ φ z₀ := by
      have hd1 : DifferentiableAt ℝ φ z₀ := hφ.differentiable one_ne_zero z₀
      have hd2 : DifferentiableAt ℝ q z₀ :=
        (hq_smooth.of_le (by simp)).differentiable one_ne_zero z₀
      have hsum : HasFDerivAt φ₁ (fderiv ℝ φ z₀ + fderiv ℝ q z₀) z₀ :=
        hd1.hasFDerivAt.add hd2.hasFDerivAt
      rw [hsum.fderiv, hq_fderiv, add_zero]
    obtain ⟨R, hR_pos, hR_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp
        (Filter.inter_mem (hs_open.mem_nhds hz₀_mem) hmax)
    let r : ℝ := R / 3
    have hr : 0 < r := by positivity
    have h3r : closedBall z₀ (3 * r) ⊆ I ×ˢ Set.univ := by
      intro p hp
      have hpR : p ∈ closedBall z₀ R := by
        simpa [r, mul_div_cancel₀ R (by norm_num : (3 : ℝ) ≠ 0)] using hp
      exact (hR_sub hpR).1
    have h2r_max : ∀ p ∈ closedBall z₀ (2 * r), u p - φ p ≤ u z₀ - φ z₀ := by
      intro p hp
      have hpR : p ∈ closedBall z₀ R :=
        closedBall_subset_closedBall (by dsimp [r]; linarith) hp
      exact (hR_sub hpR).2
    let χ : ContDiffBump z₀ := ⟨2 * r, 3 * r, by positivity, by linarith⟩
    let φ₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => χ p * φ₁ p
    have hφ₂ : ContDiff ℝ 1 φ₂ := (χ.contDiff (n := 1)).mul hφ₁
    have hφ₂_supp : HasCompactSupport φ₂ := χ.hasCompactSupport.mul_right
    have hφ₂_eq_on : ∀ p ∈ closedBall z₀ (2 * r), φ₂ p = φ₁ p := by
      intro p hp
      simp [φ₂, χ.one_of_mem_closedBall hp]
    have hφ₂_fd : fderiv ℝ φ₂ z₀ = fderiv ℝ φ z₀ := by
      have hev : φ₂ =ᶠ[𝓝 z₀] φ₁ := by
        filter_upwards [ball_mem_nhds z₀ (by positivity : 0 < 2 * r)] with p hp
        exact hφ₂_eq_on p (ball_subset_closedBall hp)
      exact hev.fderiv_eq.trans hφ₁_fd
    have hφ₂_strict : ∀ p ∈ closedBall z₀ (2 * r), p ≠ z₀ →
        u p - φ₂ p < u z₀ - φ₂ z₀ := by
      intro p hp hpne
      rw [hφ₂_eq_on p hp, hφ₂_eq_on z₀ (mem_closedBall_self (by positivity))]
      have hle := h2r_max p hp
      have hqp := hq_pos p hpne
      dsimp only [φ₁]
      linarith [hq_zero]
    obtain ⟨v, hv_smooth, hv_unif, hv_fd_tendsto⟩ :=
      exists_smooth_approx_c1_compactSupport hφ₂ hφ₂_supp
    let rad : ℕ → ℝ := fun m => min r (1 / ((m : ℝ) + 1))
    have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m => lt_min hr (by positivity)
    have hrad_le_r : ∀ m : ℕ, rad m ≤ r := fun m => min_le_left _ _
    have hrad_tendsto : Tendsto rad atTop (𝓝 0) := by
      refine squeeze_zero (fun m => (hrad_pos m).le) (fun m => min_le_right _ _)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hex_step : ∀ m : ℕ, ∃ k ≥ m, ∃ zm ∈ ball z₀ (rad m / 2),
        IsLocalMax (fun p => u p - v k p) zm := by
      intro m
      let Am : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
        closedBall z₀ (rad m) \ ball z₀ (rad m / 2)
      have hAm_comp : IsCompact Am := (isCompact_closedBall z₀ (rad m)).diff isOpen_ball
      have hAm_ne : Am.Nonempty := by
        have hd : dist (t₀ + rad m, x₀) z₀ = rad m := by
          simp [z₀, Prod.dist_eq, abs_of_pos (hrad_pos m), (hrad_pos m).le]
        refine ⟨(t₀ + rad m, x₀), ?_, ?_⟩
        · simp [mem_closedBall, hd]
        · simp only [mem_ball, hd, not_lt]
          linarith [hrad_pos m]
      have hAm_sub_2r : Am ⊆ closedBall z₀ (2 * r) := fun p hp =>
        closedBall_subset_closedBall (by linarith [hrad_le_r m]) hp.1
      have hAm_sub_s : Am ⊆ I ×ˢ Set.univ := fun p hp =>
        h3r (closedBall_subset_closedBall (by linarith [hrad_le_r m]) hp.1)
      have hcont_Am : ContinuousOn (fun p => u p - φ₂ p) Am :=
        (hu.mono hAm_sub_s).sub hφ₂.continuous.continuousOn
      obtain ⟨wm, hwm_mem, hwm_max⟩ := hAm_comp.exists_isMaxOn hAm_ne hcont_Am
      have hwm_ne : wm ≠ z₀ := by
        intro heq
        apply hwm_mem.2
        rw [heq]
        exact mem_ball_self (half_pos (hrad_pos m))
      have hstrict_wm : u wm - φ₂ wm < u z₀ - φ₂ z₀ :=
        hφ₂_strict wm (hAm_sub_2r hwm_mem) hwm_ne
      let η : ℝ := (u z₀ - φ₂ z₀ - (u wm - φ₂ wm)) / 3
      have hη : 0 < η := by dsimp [η]; linarith
      obtain ⟨K, hK⟩ := hv_unif η hη
      let k : ℕ := max m K
      have hk_m : m ≤ k := le_max_left m K
      have hk_K : K ≤ k := le_max_right m K
      have hcb_sub_s : closedBall z₀ (rad m) ⊆ I ×ˢ Set.univ :=
        closedBall_subset_closedBall (by linarith [hrad_le_r m]) |>.trans h3r
      have hcont_cb : ContinuousOn (fun p => u p - v k p) (closedBall z₀ (rad m)) :=
        (hu.mono hcb_sub_s).sub (hv_smooth k).continuous.continuousOn
      obtain ⟨zm, hzm_cb, hzm_max⟩ := (isCompact_closedBall z₀ (rad m)).exists_isMaxOn
        ⟨z₀, mem_closedBall_self (hrad_pos m).le⟩ hcont_cb
      have hzm_ball : zm ∈ ball z₀ (rad m / 2) := by
        by_contra hnot
        have hzm_Am : zm ∈ Am := ⟨hzm_cb, hnot⟩
        have hle_wm : u zm - φ₂ zm ≤ u wm - φ₂ wm := hwm_max hzm_Am
        have hv_zm : |v k zm - φ₂ zm| ≤ η := hK k hk_K zm
        have hv_z₀ : |v k z₀ - φ₂ z₀| ≤ η := hK k hk_K z₀
        have hz₀_le_zm : u z₀ - v k z₀ ≤ u zm - v k zm :=
          hzm_max (mem_closedBall_self (hrad_pos m).le)
        have h1 : φ₂ zm - η ≤ v k zm := by linarith [(abs_le.mp hv_zm).1]
        have h2 : v k z₀ ≤ φ₂ z₀ + η := by linarith [(abs_le.mp hv_z₀).2]
        have : u z₀ - φ₂ z₀ - η ≤ u wm - φ₂ wm + η := by linarith
        dsimp [η] at this
        linarith
      have hzm_loc : IsLocalMax (fun p => u p - v k p) zm := by
        have hnhds : closedBall z₀ (rad m) ∈ 𝓝 zm :=
          Filter.mem_of_superset (isOpen_ball.mem_nhds hzm_ball)
            (ball_subset_closedBall.trans
              (closedBall_subset_closedBall (half_le_self (hrad_pos m).le)))
        filter_upwards [hnhds] with p hp
        exact hzm_max hp
      exact ⟨k, hk_m, zm, hzm_ball, hzm_loc⟩
    choose km hkm zm hzm_ball hzm_loc using hex_step
    have hkm_atTop : Tendsto km atTop atTop :=
      tendsto_atTop_mono hkm tendsto_id
    have hzm_tendsto : Tendsto zm atTop (𝓝 z₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => (mem_ball.mp (hzm_ball m)).le) ?_
      simpa using hrad_tendsto.div_const 2
    have hfd_tendsto : Tendsto (fun m => fderiv ℝ (v (km m)) (zm m)) atTop
        (𝓝 (fderiv ℝ φ₂ z₀)) :=
      hv_fd_tendsto km zm z₀ hkm_atTop hzm_tendsto
    have hineq_m : ∀ m : ℕ,
        fderiv ℝ (v (km m)) (zm m) (1, 0) +
          H (zm m).1 (zm m).2 ((fderiv ℝ (v (km m)) (zm m)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 := by
      intro m
      have hzm_in_s : zm m ∈ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
        apply h3r
        have hlt : dist (zm m) z₀ < 3 * r :=
          lt_of_lt_of_le (mem_ball.mp (hzm_ball m)) (by linarith [hrad_le_r m, hrad_pos m])
        exact mem_closedBall.mpr hlt.le
      exact hsmooth (v (km m)) (hv_smooth (km m)).contDiffOn (zm m).1 hzm_in_s.1 (zm m).2
        ((hzm_loc m).isLocalMaxOn _)
    have h_eval1 : Tendsto (fun m => fderiv ℝ (v (km m)) (zm m) (1, 0)) atTop
        (𝓝 (fderiv ℝ φ₂ z₀ (1, 0))) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.tendsto _
        |>.comp hfd_tendsto
    let compInr : ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    have h_comp_tendsto : Tendsto (fun m => (fderiv ℝ (v (km m)) (zm m)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 ((fderiv ℝ φ₂ z₀).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) :=
      (compInr.continuous.tendsto _).comp hfd_tendsto
    have hH_at : ContinuousWithinAt
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
          H q.1 q.2.1 q.2.2)
        (I ×ˢ Set.univ ×ˢ Set.univ)
        (t₀, x₀, (fderiv ℝ φ₂ z₀).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
      hH _ ⟨ht₀, trivial, trivial⟩
    have hH_nhds : I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ∈
        𝓝 (t₀, x₀, (fderiv ℝ φ₂ z₀).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
      (hI.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨ht₀, trivial, trivial⟩
    have hH_tendsto : Tendsto
        (fun m => H (zm m).1 (zm m).2 ((fderiv ℝ (v (km m)) (zm m)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) atTop
        (𝓝 (H t₀ x₀ ((fderiv ℝ φ₂ z₀).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))))) := by
      have hc := (hH_at.continuousAt hH_nhds).tendsto.comp
        (((continuous_fst.tendsto z₀).comp hzm_tendsto).prodMk_nhds
          (((continuous_snd.tendsto z₀).comp hzm_tendsto).prodMk_nhds h_comp_tendsto))
      exact hc
    have hlim : fderiv ℝ φ₂ z₀ (1, 0) +
        H t₀ x₀ ((fderiv ℝ φ₂ z₀).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 :=
      le_of_tendsto (h_eval1.add hH_tendsto) (Eventually.of_forall hineq_m)
    rwa [hφ₂_fd] at hlim

/-- **Equivalence between `C^1` and `C^∞` test functions for viscosity supersolutions**
(Evans, *Partial Differential Equations*, 2nd ed., §10.1.1 (17), printed p. 583, and §10.1.2,
proof of Theorem 1, Step 3, printed p. 586). -/
theorem isViscositySupersolution_iff_contDiffOn_infty
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (I ×ˢ Set.univ)) :
    IsViscositySupersolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMinOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
  rw [isViscositySupersolution_iff_neg]
  have hH_neg : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        -H q.1 q.2.1 (-q.2.2))
      (I ×ˢ Set.univ ×ˢ Set.univ) := by
    have hmap : Continuous
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
          (q.1, q.2.1, -q.2.2)) :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd).neg)
    exact (hH.comp hmap.continuousOn fun q hq => by
      simp only [mem_prod, mem_univ, and_true] at hq ⊢
      exact hq).neg
  rw [isViscositySubsolution_iff_contDiffOn_infty hI hH_neg hu.neg]
  constructor
  · intro h φ hφ t₀ ht₀ x₀ hmin
    have hmax : IsLocalMaxOn (fun p => (-u) p - (-φ) p) (I ×ˢ Set.univ) (t₀, x₀) := by
      filter_upwards [hmin] with p hp
      simp only [Pi.neg_apply] at hp ⊢
      linarith
    have hineq := h (-φ) hφ.neg t₀ ht₀ x₀ hmax
    have hfd : fderiv ℝ (-φ) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) := fderiv_neg
    have hcomp :
        -(fderiv ℝ (-φ) (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
          (fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [hfd]
      ext v
      simp
    rw [hcomp] at hineq
    have h1 : fderiv ℝ (-φ) (t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      rw [hfd, neg_apply]
    linarith
  · intro h φ hφ t₀ ht₀ x₀ hmax
    have hmin : IsLocalMinOn (fun p => u p - (-φ) p) (I ×ˢ Set.univ) (t₀, x₀) := by
      filter_upwards [hmax] with p hp
      simp only [Pi.neg_apply, sub_neg_eq_add] at hp ⊢
      linarith
    have hineq := h (-φ) hφ.neg t₀ ht₀ x₀ hmin
    have hfd : fderiv ℝ (-φ) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) := fderiv_neg
    have hcomp :
        -(fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
          (fderiv ℝ (-φ) (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [hfd]
      rfl
    rw [hcomp]
    have h1 : fderiv ℝ (-φ) (t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      rw [hfd, neg_apply]
    linarith

/-- **Equivalence between `C^1` and `C^∞` test functions for viscosity solutions**
(Evans, *Partial Differential Equations*, 2nd ed., §10.1.1, Definition, printed pp. 582–583, and
§10.1.2, proof of Theorem 1, Step 2, printed pp. 585–586).

When `I` is open and `u` and `H` are continuous on `I × ℝ^d`, `IsViscositySolution I H u` holds if
and only if `u` satisfies both smooth-test-function inequalities (16) and (17) of Evans §10.1.1 for
every `φ ∈ C^∞(I × ℝ^d)`. -/
theorem isViscositySolution_iff_contDiffOn_infty
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (I ×ˢ Set.univ)) :
    IsViscositySolution I H u ↔
      (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0) ∧
      (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMinOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) :=
  and_congr (isViscositySubsolution_iff_contDiffOn_infty hI hH hu)
    (isViscositySupersolution_iff_contDiffOn_infty hI hH hu)

/-! ### Touching by a `C^1` function (Evans §10.1.2, Lemma, p. 584) -/

private theorem radial_proj_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) {y : E} (hy : y ∈ closedBall (0 : E) r₂) :
    ∃ y' ∈ closedBall (0 : E) r₁, dist y y' ≤ max (r₂ - r₁) 0 := by
  rw [mem_closedBall_zero_iff] at hy
  by_cases hle : ‖y‖ ≤ r₁
  · refine ⟨y, mem_closedBall_zero_iff.mpr hle, ?_⟩
    rw [dist_self]
    exact le_max_right _ _
  · have hlt : r₁ < ‖y‖ := lt_of_not_ge hle
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hr₁ hlt
    let y' : E := (r₁ / ‖y‖) • y
    refine ⟨y', ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hy_pos.le),
        div_mul_cancel₀ _ hy_pos.ne']
    · have hsub : y - y' = ((‖y‖ - r₁) / ‖y‖) • y := by
        dsimp [y']
        rw [sub_div, div_self hy_pos.ne', sub_smul, one_smul]
      have hpos_diff : 0 ≤ (‖y‖ - r₁) / ‖y‖ :=
        div_nonneg (sub_nonneg.mpr hlt.le) hy_pos.le
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hpos_diff,
        div_mul_cancel₀ _ hy_pos.ne']
      exact (sub_le_sub_right hy r₁).trans (le_max_left _ _)

private theorem exists_contDiff_one_global_strict_max_at_zero
    {n : ℕ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_zero : u₀ 0 = 0)
    (hdu₀ : HasFDerivAt u₀ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0) :
    ∃ v₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 v₀ ∧ v₀ 0 = 0 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → u₀ x - v₀ x < 0 := by
  let ρ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if x = 0 then 0 else |u₀ x| / ‖x‖
  have hρ₁_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ρ₁ x := by
    intro x
    by_cases hx : x = 0
    · simp [ρ₁, hx]
    · simp only [ρ₁, hx, ↓reduceIte]
      exact div_nonneg (abs_nonneg (u₀ x)) (norm_nonneg x)
  have hρ₁_mul : ∀ x : EuclideanSpace ℝ (Fin n), |u₀ x| = ‖x‖ * ρ₁ x := by
    intro x
    by_cases hx : x = 0
    · simp [ρ₁, hx, hu₀_zero]
    · simp only [ρ₁, hx, ↓reduceIte]
      exact (mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx)).symm
  have hρ₁_cont : Continuous ρ₁ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, show ρ₁ 0 = 0 by simp [ρ₁], Metric.tendsto_nhds]
      intro ε hε
      have ho := Asymptotics.isLittleO_iff.mp
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdu₀) (half_pos hε)
      filter_upwards [ho] with y hy
      rw [Real.dist_eq, sub_zero]
      by_cases hy0 : y = 0
      · simp [ρ₁, hy0, hε]
      · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        simp only [zero_add, hu₀_zero, sub_zero, zero_apply, Real.norm_eq_abs] at hy
        rw [abs_of_nonneg (hρ₁_nonneg y)]
        simp only [ρ₁, hy0, ↓reduceIte]
        have hle : |u₀ y| / ‖y‖ ≤ ε / 2 := (div_le_iff₀ hny).mpr hy
        linarith
    · have hopen : {y : EuclideanSpace ℝ (Fin n) | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
      have hev : (fun y : EuclideanSpace ℝ (Fin n) => |u₀ y| / ‖y‖) =ᶠ[𝓝 x] ρ₁ := by
        filter_upwards [hopen] with y hy
        simp [ρ₁, hy]
      exact (hu₀_cont.abs.continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hx)).congr hev
  let ρ₂ : ℝ → ℝ := fun r => sSup (ρ₁ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0))
  have hρ₂_ne : ∀ r : ℝ, (ρ₁ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0)).Nonempty :=
    fun r => ⟨ρ₁ 0, 0, mem_closedBall_self (le_max_right r 0), rfl⟩
  have hρ₂_bdd : ∀ r : ℝ, BddAbove (ρ₁ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0)) :=
    fun r =>
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0)).image hρ₁_cont).bddAbove
  have hρ₂_zero : ρ₂ 0 = 0 := by
    have himg : ρ₁ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (max 0 0) = {0} := by
      simp [ρ₁]
    dsimp [ρ₂]
    rw [himg, csSup_singleton]
  have hρ₂_nonneg : ∀ r : ℝ, 0 ≤ ρ₂ r := by
    intro r
    have hmem : ρ₁ 0 ∈ ρ₁ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0) :=
      ⟨0, mem_closedBall_self (le_max_right r 0), rfl⟩
    exact (hρ₁_nonneg 0).trans (le_csSup (hρ₂_bdd r) hmem)
  have hρ₂_mono : Monotone ρ₂ := by
    intro r₁ r₂ hr
    exact csSup_le_csSup (hρ₂_bdd r₂) (hρ₂_ne r₁)
      (image_mono (closedBall_subset_closedBall (max_le_max_right 0 hr)))
  have hρ₁_le_ρ₂ : ∀ x : EuclideanSpace ℝ (Fin n), ρ₁ x ≤ ρ₂ ‖x‖ := by
    intro x
    refine le_csSup (hρ₂_bdd ‖x‖) ⟨x, ?_, rfl⟩
    rw [max_eq_left (norm_nonneg x)]
    exact mem_closedBall_zero_iff.mpr le_rfl
  have hρ₂_cont : Continuous ρ₂ := by
    rw [Metric.continuous_iff]
    intro r₀ ε hε
    let R : ℝ := max r₀ 0 + 1
    have huc : UniformContinuousOn ρ₁ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).uniformContinuousOn_of_continuous
        hρ₁_cont.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨min δ 1, lt_min hδ_pos one_pos, fun r hr => ?_⟩
    have hr_lt_δ : |r - r₀| < δ :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hr) (min_le_left _ _)
    have hr_lt_1 : |r - r₀| < 1 :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hr) (min_le_right _ _)
    have hmax_r_le_R : max r 0 ≤ R := by
      have : r ≤ r₀ + 1 := by linarith [(abs_lt.mp hr_lt_1).2]
      dsimp [R]
      exact max_le (by linarith [le_max_left r₀ 0]) (by linarith [le_max_right r₀ 0])
    have hmax_r₀_le_R : max r₀ 0 ≤ R := by dsimp [R]; linarith
    have hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R → b - a < δ → ρ₂ b - ρ₂ a ≤ ε / 2 := by
      intro a b ha hab hbR hba
      have h_le : ρ₂ b ≤ ρ₂ a + ε / 2 := by
        refine csSup_le (hρ₂_ne b) ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [max_eq_left (ha.trans hab)] at hy
        obtain ⟨y', hy', hdist⟩ := radial_proj_closedBall ha hy
        have hyR : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
          closedBall_subset_closedBall hbR hy
        have hy'R : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
          closedBall_subset_closedBall (hab.trans hbR) hy'
        have hdist_lt : dist y y' < δ :=
          lt_of_le_of_lt hdist (max_lt hba hδ_pos)
        have hdiff : dist (ρ₁ y) (ρ₁ y') < ε / 2 := hδ y hyR y' hy'R hdist_lt
        have h1 : ρ₁ y - ρ₁ y' ≤ ε / 2 :=
          (le_abs_self _).trans (by simpa [Real.dist_eq] using hdiff.le)
        have h2 : ρ₁ y' ≤ ρ₂ a := by
          refine le_csSup (hρ₂_bdd a) ⟨y', ?_, rfl⟩
          rwa [max_eq_left ha]
        linarith
      linarith
    have hmax_diff : |max r 0 - max r₀ 0| ≤ |r - r₀| := abs_max_sub_max_le_abs r r₀ 0
    rw [Real.dist_eq]
    rcases le_total (max r 0) (max r₀ 0) with hle | hle
    · have h0 : ρ₂ (max r 0) ≤ ρ₂ (max r₀ 0) := hρ₂_mono hle
      have h1 : ρ₂ (max r₀ 0) - ρ₂ (max r 0) ≤ ε / 2 :=
        hbound (max r 0) (max r₀ 0) (le_max_right r 0) hle hmax_r₀_le_R
          (by linarith [le_abs_self (max r₀ 0 - max r 0),
            abs_sub_comm (max r 0) (max r₀ 0), hmax_diff, hr_lt_δ])
      have heq_r : ρ₂ (max r 0) = ρ₂ r := by simp [ρ₂]
      have heq_r₀ : ρ₂ (max r₀ 0) = ρ₂ r₀ := by simp [ρ₂]
      rw [heq_r, heq_r₀] at h0 h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h0)]
      linarith
    · have h0 : ρ₂ (max r₀ 0) ≤ ρ₂ (max r 0) := hρ₂_mono hle
      have h1 : ρ₂ (max r 0) - ρ₂ (max r₀ 0) ≤ ε / 2 :=
        hbound (max r₀ 0) (max r 0) (le_max_right r₀ 0) hle hmax_r_le_R
          (lt_of_le_of_lt (by rw [← abs_of_nonneg (sub_nonneg.mpr hle)]; exact hmax_diff) hr_lt_δ)
      have heq_r : ρ₂ (max r 0) = ρ₂ r := by simp [ρ₂]
      have heq_r₀ : ρ₂ (max r₀ 0) = ρ₂ r₀ := by simp [ρ₂]
      rw [heq_r, heq_r₀] at h0 h1
      rw [abs_of_nonneg (sub_nonneg.mpr h0)]
      linarith
  let G : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, ρ₂ r
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (ρ₂ t) t :=
    fun t => (hρ₂_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG_lower : ∀ t : ℝ, 0 ≤ t → t * ρ₂ t ≤ G (2 * t) - G t := by
    intro t ht
    have hle := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t (2 * t))
      (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hG_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hG_deriv s).deriv]
        exact hρ₂_mono (interior_subset hs).1)
      t (left_mem_Icc.mpr (by linarith)) (2 * t) (right_mem_Icc.mpr (by linarith)) (by linarith)
    linarith
  have hG_upper : ∀ t : ℝ, 0 ≤ t → 0 ≤ G (2 * t) - G t ∧ G (2 * t) - G t ≤ t * ρ₂ (2 * t) := by
    intro t ht
    refine ⟨(mul_nonneg ht (hρ₂_nonneg t)).trans (hG_lower t ht), ?_⟩
    have hle := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc t (2 * t))
      (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hG_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hG_deriv s).deriv]
        exact hρ₂_mono (interior_subset hs).2)
      t (left_mem_Icc.mpr (by linarith)) (2 * t) (right_mem_Icc.mpr (by linarith)) (by linarith)
    linarith
  let v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => G (2 * ‖x‖) - G ‖x‖ + ‖x‖ ^ 2
  have hv₀_zero : v₀ 0 = 0 := by simp [v₀]
  let L : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x =>
    if x = 0 then 0
    else (2 * ρ₂ (2 * ‖x‖) - ρ₂ ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x) + (2 : ℝ) • innerSL ℝ x
  have hv₀_fderiv : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt v₀ (L x) x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [L, ↓reduceIte]
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, hv₀_zero, sub_zero, zero_apply]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hc_aux : Continuous fun y : EuclideanSpace ℝ (Fin n) => ρ₂ (2 * ‖y‖) + ‖y‖ :=
        (hρ₂_cont.comp ((continuous_const : Continuous fun _ => (2 : ℝ)).mul continuous_norm)).add
          continuous_norm
      have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => ρ₂ (2 * ‖y‖) + ‖y‖) (𝓝 0) (𝓝 0) := by
        simpa [hρ₂_zero] using hc_aux.tendsto 0
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hc)] with y hy
      have hy_abs : |ρ₂ (2 * ‖y‖) + ‖y‖| < c := by simpa [Real.dist_eq] using hy
      obtain ⟨hnonneg, hup⟩ := hG_upper ‖y‖ (norm_nonneg y)
      have hv_nonneg : 0 ≤ v₀ y := add_nonneg hnonneg (sq_nonneg ‖y‖)
      have hv_le : v₀ y ≤ ‖y‖ * (ρ₂ (2 * ‖y‖) + ‖y‖) := by
        dsimp [v₀]
        nlinarith
      rw [Real.norm_of_nonneg hv_nonneg]
      have hc_le : ρ₂ (2 * ‖y‖) + ‖y‖ ≤ c := (le_abs_self _).trans hy_abs.le
      calc
        v₀ y ≤ ‖y‖ * (ρ₂ (2 * ‖y‖) + ‖y‖) := hv_le
        _ ≤ ‖y‖ * c := mul_le_mul_of_nonneg_left hc_le (norm_nonneg y)
        _ = c * ‖y‖ := mul_comm _ _
    · have hnorm := hasFDerivAt_norm_of_ne_zero hx
      have h2norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => 2 * ‖y‖)
          ((2 : ℝ) • (‖x‖⁻¹ • innerSL ℝ x)) x := by
        simpa using hnorm.const_mul (2 : ℝ)
      have hG2 := (hG_deriv (2 * ‖x‖)).comp_hasFDerivAt x h2norm
      have hG1 := (hG_deriv ‖x‖).comp_hasFDerivAt x hnorm
      have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hall : HasFDerivAt v₀ _ x := (hG2.sub hG1).add hsq
      refine hall.congr_fderiv ?_
      ext w
      simp [L, hx, smul_eq_mul, nsmul_eq_mul]
      ring
  have hL_cont : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro x
    have hc_two_norm : Continuous fun y : EuclideanSpace ℝ (Fin n) => 2 * ‖y‖ :=
      (continuous_const : Continuous fun _ => (2 : ℝ)).mul continuous_norm
    have hc_coef_glob :
        Continuous fun y : EuclideanSpace ℝ (Fin n) => 2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖ :=
      ((continuous_const : Continuous fun _ => (2 : ℝ)).mul (hρ₂_cont.comp hc_two_norm)).sub
        (hρ₂_cont.comp continuous_norm)
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, show L 0 = 0 by simp [L], tendsto_iff_norm_sub_tendsto_zero]
      have hbound_zero : Tendsto
          (fun y : EuclideanSpace ℝ (Fin n) => |2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖| + 2 * ‖y‖)
          (𝓝 0) (𝓝 0) := by
        have h1 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => 2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖)
            (𝓝 0) (𝓝 0) := by
          simpa [hρ₂_zero] using hc_coef_glob.tendsto 0
        have h2 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => 2 * ‖y‖) (𝓝 0) (𝓝 0) := by
          simpa using hc_two_norm.tendsto 0
        simpa using h1.abs.add h2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hbound_zero
      rw [sub_zero]
      by_cases hy : y = 0
      · simp [L, hy]
      · simp only [L, hy, ↓reduceIte]
        have hinner_le : ‖innerSL ℝ y‖ ≤ ‖y‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun w => by
            simpa using abs_real_inner_le_norm y w
        have hunit : ‖‖y‖⁻¹ • innerSL ℝ y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
          calc
            ‖y‖⁻¹ * ‖innerSL ℝ y‖ ≤ ‖y‖⁻¹ * ‖y‖ :=
              mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr (norm_nonneg y))
            _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)
        calc
          ‖(2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖) • (‖y‖⁻¹ • innerSL ℝ y) + (2 : ℝ) • innerSL ℝ y‖
            ≤ ‖(2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖) • (‖y‖⁻¹ • innerSL ℝ y)‖ +
                ‖(2 : ℝ) • innerSL ℝ y‖ := norm_add_le _ _
          _ = |2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖| * ‖‖y‖⁻¹ • innerSL ℝ y‖ + 2 * ‖innerSL ℝ y‖ := by
              rw [norm_smul (2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖), Real.norm_eq_abs,
                norm_smul (2 : ℝ) (innerSL ℝ y), Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
          _ ≤ |2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖| * 1 + 2 * ‖y‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_left hunit (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hinner_le (zero_le_two : (0 : ℝ) ≤ 2))
          _ = |2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖| + 2 * ‖y‖ := by ring
    · have hopen : {y : EuclideanSpace ℝ (Fin n) | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
      let F : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun y =>
        (2 * ρ₂ (2 * ‖y‖) - ρ₂ ‖y‖) • (‖y‖⁻¹ • innerSL ℝ y) + (2 : ℝ) • innerSL ℝ y
      have hev : F =ᶠ[𝓝 x] L := by
        filter_upwards [hopen] with y hy
        simp [F, L, hy]
      have hF_cont : ContinuousAt F x := by
        have hc_inv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖⁻¹) x :=
          continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)
        have hc_in : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => innerSL ℝ y) x :=
          (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.continuousAt
        exact (hc_coef_glob.continuousAt.smul (hc_inv.smul hc_in)).add
          ((continuousAt_const : ContinuousAt (fun _ => (2 : ℝ)) x).smul hc_in)
      exact hF_cont.congr hev
  have hv₀_C1 : ContDiff ℝ 1 v₀ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hv₀_fderiv x).differentiableAt, ?_⟩
    have hfd_eq : fderiv ℝ v₀ = L := by
      ext x v
      rw [(hv₀_fderiv x).fderiv]
    rwa [hfd_eq]
  refine ⟨v₀, hv₀_C1, hv₀_zero, fun x hx => ?_⟩
  have h1 : u₀ x ≤ |u₀ x| := le_abs_self (u₀ x)
  have h2 : |u₀ x| ≤ ‖x‖ * ρ₂ ‖x‖ := by
    rw [hρ₁_mul x]
    exact mul_le_mul_of_nonneg_left (hρ₁_le_ρ₂ x) (norm_nonneg x)
  have h3 : ‖x‖ * ρ₂ ‖x‖ ≤ G (2 * ‖x‖) - G ‖x‖ := hG_lower ‖x‖ (norm_nonneg x)
  have h4 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  dsimp [v₀]
  linarith

/-- **Touching from above by a `C^1` function** (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.2, Lemma, printed p. 584).

If `u : ℝ^n → ℝ` is continuous and is differentiable at `x₀ ∈ ℝ^n`, then there exists a function
`v ∈ C^1(ℝ^n)` (`ContDiff ℝ 1 v`) such that `u x₀ = v x₀` and `u - v` has a strict local maximum
at `x₀`, expressed in Mathlib's filter form `∀ᶠ x in 𝓝[≠] x₀, u x - v x < u x₀ - v x₀` (matching
Evans §10.1.1 (5), printed p. 581: `(u - v)(x) < (u - v)(x₀)` for all `x ≠ x₀` sufficiently close
to `x₀`). -/
theorem exists_contDiff_one_touching_above
    {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ u x₀) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 v ∧ u x₀ = v x₀ ∧
        ∀ᶠ x in 𝓝[≠] x₀, u x - v x < u x₀ - v x₀ := by
  let L := fderiv ℝ u x₀
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u (x + x₀) - u x₀ - L x
  have hu₀_cont : Continuous u₀ :=
    ((hu.comp (continuous_id.add continuous_const)).sub continuous_const).sub L.continuous
  have hu₀_zero : u₀ 0 = 0 := by simp [u₀]
  have hdu₀ : HasFDerivAt u₀ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have htr : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => x + x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 :=
      ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).add
        (hasFDerivAt_const x₀ (0 : EuclideanSpace ℝ (Fin n)))).congr_fderiv (by simp)
    have hu_tr : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => u (x + x₀)) L 0 := by
      have hat : HasFDerivAt u L ((0 : EuclideanSpace ℝ (Fin n)) + x₀) := by
        simpa using hdu.hasFDerivAt
      change HasFDerivAt (u ∘ fun x : EuclideanSpace ℝ (Fin n) => x + x₀) L 0
      exact (hat.comp (0 : EuclideanSpace ℝ (Fin n)) htr).congr_fderiv (by simp)
    exact ((hu_tr.sub (hasFDerivAt_const (u x₀) 0)).sub L.hasFDerivAt).congr_fderiv (by simp)
  obtain ⟨v₀, hv₀_C1, hv₀_zero, hv₀_strict⟩ :=
    exists_contDiff_one_global_strict_max_at_zero hu₀_cont hu₀_zero hdu₀
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => v₀ (x - x₀) + u x₀ + L (x - x₀)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact ((hv₀_C1.comp (contDiff_id.sub contDiff_const)).add contDiff_const).add
      (L.contDiff.comp (contDiff_id.sub contDiff_const))
  · simp [v, hv₀_zero]
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    have hlt := hv₀_strict (x - x₀) (sub_ne_zero.mpr hx)
    have heq : u x - v x = u₀ (x - x₀) - v₀ (x - x₀) := by
      dsimp [v, u₀]
      rw [sub_add_cancel]
      ring
    have heq₀ : u x₀ - v x₀ = 0 := by simp [v, hv₀_zero]
    rw [heq, heq₀]
    exact hlt

/-- **Touching from below by a `C^1` function** (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.2, Lemma applied to `-u`, as in the proof of Theorem 1, Step 3, printed p. 586).

If `u : ℝ^n → ℝ` is continuous and differentiable at `x₀ ∈ ℝ^n`, then there exists `v ∈ C^1(ℝ^n)`
with `u x₀ = v x₀` such that `u - v` has a strict local minimum at `x₀`
(`∀ᶠ x in 𝓝[≠] x₀, u x₀ - v x₀ < u x - v x`). -/
theorem exists_contDiff_one_touching_below
    {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ u x₀) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 v ∧ u x₀ = v x₀ ∧
        ∀ᶠ x in 𝓝[≠] x₀, u x₀ - v x₀ < u x - v x := by
  obtain ⟨w, hw_C1, hw_eq, hw_strict⟩ :=
    exists_contDiff_one_touching_above hu.neg hdu.neg
  refine ⟨-w, hw_C1.neg, by simp [← hw_eq], ?_⟩
  filter_upwards [hw_strict] with x hx
  simp only [Pi.neg_apply] at hx ⊢
  linarith

private theorem exists_contDiff_one_touching_above_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsOpen s) {u : E → ℝ} (hu : ContinuousOn u s)
    {z₀ : E} (hz₀ : z₀ ∈ s) (hdu : DifferentiableAt ℝ u z₀) :
    ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ u z₀ = φ z₀ ∧ IsLocalMax (fun p => u p - φ p) z₀ := by
  obtain ⟨R, hR_pos, hR_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hz₀)
  have hr : 0 < R / 2 := half_pos hR_pos
  let χ : ContDiffBump z₀ := ⟨R / 2, R, hr, half_lt_self hR_pos⟩
  let u_ext : E → ℝ := fun p => χ p * u p
  have hu_ext_cont : Continuous u_ext := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ s
    · exact (χ.contDiff (n := 1)).continuous.continuousAt.mul (hu.continuousAt (hs.mem_nhds hp))
    · have hp_not : p ∉ tsupport (χ : E → ℝ) := by
        rw [χ.tsupport_eq]
        exact fun hmem => hp (hR_sub hmem)
      have hev : u_ext =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isClosed_tsupport (χ : E → ℝ)).isOpen_compl.mem_nhds hp_not] with q hq
        have hχ0 : χ q = 0 := image_eq_zero_of_notMem_tsupport hq
        simp [u_ext, hχ0]
      exact continuousAt_const.congr hev.symm
  have hu_ext_eq : u_ext =ᶠ[𝓝 z₀] u := by
    filter_upwards [ball_mem_nhds z₀ hr] with p hp
    have h1 : χ p = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hp)
    simp [u_ext, h1]
  have hdu_ext : DifferentiableAt ℝ u_ext z₀ :=
    (hu_ext_eq.hasFDerivAt_iff.mpr hdu.hasFDerivAt).differentiableAt
  let e := toEuclidean (E := E)
  have hu_e_cont : Continuous (u_ext ∘ e.symm) := hu_ext_cont.comp e.symm.continuous
  have hdu_e : DifferentiableAt ℝ (u_ext ∘ e.symm) (e z₀) := by
    have h1 : DifferentiableAt ℝ u_ext (e.symm (e z₀)) := by simpa using hdu_ext
    exact h1.comp (e z₀) e.symm.differentiableAt
  obtain ⟨w, hw_C1, hw_eq, hw_strict⟩ :=
    exists_contDiff_one_touching_above hu_e_cont hdu_e
  let φ : E → ℝ := w ∘ e
  have hφ_C1 : ContDiff ℝ 1 φ := hw_C1.comp e.contDiff
  have hφ_eq : u z₀ = φ z₀ := by
    have : u_ext z₀ = u z₀ := hu_ext_eq.self_of_nhds
    simpa [φ, this] using hw_eq
  have hstrict_nhds : ∀ᶠ y in 𝓝 (e z₀), y ≠ e z₀ →
      (u_ext ∘ e.symm) y - w y < (u_ext ∘ e.symm) (e z₀) - w (e z₀) :=
    eventually_nhdsWithin_iff.mp hw_strict
  have hpull : ∀ᶠ p in 𝓝 z₀, e p ≠ e z₀ →
      u_ext p - φ p < u_ext z₀ - φ z₀ := by
    filter_upwards [e.continuous.continuousAt.eventually hstrict_nhds] with p hp hne
    simpa [φ] using hp hne
  have hmax : IsLocalMax (fun p => u p - φ p) z₀ := by
    have huz₀ : u_ext z₀ = u z₀ := hu_ext_eq.self_of_nhds
    filter_upwards [hu_ext_eq, hpull] with p hp_eq hp_lt
    by_cases hpz : p = z₀
    · subst hpz
      exact le_rfl
    · have hne : e p ≠ e z₀ := e.injective.ne hpz
      have hlt := hp_lt hne
      rw [hp_eq, huz₀] at hlt
      exact hlt.le
  exact ⟨φ, hφ_C1, hφ_eq, hmax⟩

/-! ### Consistency of viscosity solutions (Evans §10.1.2, Theorem 1, p. 585) -/

/-- **Viscosity subsolution consistency at points of differentiability**
(subsolution half of Evans, *Partial Differential Equations*, 2nd ed., §10.1.2, Theorem 1,
printed pp. 585–586).

Let `I ⊆ ℝ` be open, and let `u : ℝ × ℝ^d → ℝ` be continuous on `I × ℝ^d` and a viscosity
subsolution of `∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`. If `u` is differentiable at `(t₀, x₀)`
with `t₀ ∈ I`, then `∂_t u(t₀, x₀) + H(t₀, x₀, D_x u(t₀, x₀)) ≤ 0`. -/
theorem viscositySubsolution_pde_le_zero_of_differentiableAt
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution I H u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    deriv (fun s => u (s, x₀)) t₀ +
      H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) ≤ 0 := by
  have hs_open : IsOpen (I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    hI.prod isOpen_univ
  obtain ⟨φ, hφ_C1, _, hmax⟩ :=
    exists_contDiff_one_touching_above_on_open hs_open hu_cont ⟨ht₀, trivial⟩ hdu
  have hφ_diff : DifferentiableAt ℝ φ (t₀, x₀) := hφ_C1.differentiable one_ne_zero (t₀, x₀)
  have hzero : fderiv ℝ (fun p => u p - φ p) (t₀, x₀) = 0 := hmax.fderiv_eq_zero
  have hsub : fderiv ℝ (fun p => u p - φ p) (t₀, x₀) =
      fderiv ℝ u (t₀, x₀) - fderiv ℝ φ (t₀, x₀) :=
    (hdu.hasFDerivAt.sub hφ_diff.hasFDerivAt).fderiv
  have heq : fderiv ℝ u (t₀, x₀) = fderiv ℝ φ (t₀, x₀) :=
    sub_eq_zero.mp (hsub.symm.trans hzero)
  rw [deriv_time_eq_fderiv_apply hdu, fderiv_space_eq_fderiv_comp_inr hdu, heq]
  exact hu_sub φ hφ_C1 t₀ ht₀ x₀ (hmax.isLocalMaxOn _)

/-- **Viscosity supersolution consistency at points of differentiability**
(supersolution half of Evans, *Partial Differential Equations*, 2nd ed., §10.1.2, Theorem 1,
printed pp. 585–586).

Let `I ⊆ ℝ` be open, and let `u : ℝ × ℝ^d → ℝ` be continuous on `I × ℝ^d` and a viscosity
supersolution of `∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`. If `u` is differentiable at `(t₀, x₀)`
with `t₀ ∈ I`, then `0 ≤ ∂_t u(t₀, x₀) + H(t₀, x₀, D_x u(t₀, x₀))`. -/
theorem viscositySupersolution_pde_ge_zero_of_differentiableAt
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hu_sup : IsViscositySupersolution I H u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    0 ≤ deriv (fun s => u (s, x₀)) t₀ +
      H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) := by
  have hsub : IsViscositySubsolution I (fun t x p => -H t x (-p)) (-u) :=
    (isViscositySupersolution_iff_neg I H u).mp hu_sup
  have hineq := viscositySubsolution_pde_le_zero_of_differentiableAt hI hu_cont.neg hsub ht₀ hdu.neg
  have hdt : deriv (fun s => (-u) (s, x₀)) t₀ = -deriv (fun s => u (s, x₀)) t₀ := by
    rw [deriv_time_eq_fderiv_apply hdu.neg, deriv_time_eq_fderiv_apply hdu, fderiv_neg,
      neg_apply]
  have hdx : -fderiv ℝ (fun y => (-u) (t₀, y)) x₀ = fderiv ℝ (fun y => u (t₀, y)) x₀ := by
    rw [fderiv_space_eq_fderiv_comp_inr hdu.neg, fderiv_space_eq_fderiv_comp_inr hdu, fderiv_neg]
    ext v
    simp
  rw [hdt, hdx] at hineq
  linarith

/-- **Consistency of viscosity solutions** (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.2, Theorem 1, printed p. 585).

Let `I ⊆ ℝ` be open (for instance `I = Set.Ioi 0 = (0, ∞)` as in §10.1, or `I = Set.Ioo 0 T` as in
§10.2), and let `u : ℝ × ℝ^d → ℝ` be continuous on `I × ℝ^d` and a viscosity solution of
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`. If `u` is differentiable at `(t₀, x₀)` with `t₀ ∈ I`,
then `∂_t u(t₀, x₀) + H(t₀, x₀, D_x u(t₀, x₀)) = 0`. Both derivatives are genuine because
`DifferentiableAt ℝ u (t₀, x₀)` implies differentiability in `t` and in `x`. -/
theorem viscositySolution_pde_eq_zero_of_differentiableAt
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hu_visc : IsViscositySolution I H u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    deriv (fun s => u (s, x₀)) t₀ +
      H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) = 0 :=
  le_antisymm
    (viscositySubsolution_pde_le_zero_of_differentiableAt hI hu_cont hu_visc.1 ht₀ hdu)
    (viscositySupersolution_pde_ge_zero_of_differentiableAt hI hu_cont hu_visc.2 ht₀ hdu)

/-- **Consistency of viscosity solutions tested against `C^∞(I × ℝ^d)` functions**
(Evans, *Partial Differential Equations*, 2nd ed., §10.1.1 (16)–(17) and §10.1.2, Theorem 1,
printed pp. 582–586).

Directly combines `isViscositySolution_iff_contDiffOn_infty` (Step 2 of Evans's proof, via smooth
mollification) with `viscositySolution_pde_eq_zero_of_differentiableAt` (Steps 1 and 3, via
`exists_contDiff_one_touching_above`): when `I` is open and `u` and `H` are continuous on
`I × ℝ^d`, any function `u` satisfying the local-maximum and local-minimum inequalities against
smooth test functions `φ ∈ C^∞(I × ℝ^d)` satisfies `∂_t u(t₀, x₀) + H(t₀, x₀, D_x u(t₀, x₀)) = 0`
at every point `(t₀, x₀) ∈ I × ℝ^d` where `u` is differentiable. -/
theorem pde_eq_zero_of_contDiffOn_infty_viscosity
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hu_sub : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
      ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
        IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
          fderiv ℝ φ (t₀, x₀) (1, 0) +
            H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0)
    (hu_sup : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
      ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
        IsLocalMinOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
          0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
            H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    deriv (fun s => u (s, x₀)) t₀ +
      H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) = 0 :=
  viscositySolution_pde_eq_zero_of_differentiableAt hI hu_cont
    ((isViscositySolution_iff_contDiffOn_infty hI hH hu_cont).mpr ⟨hu_sub, hu_sup⟩) ht₀ hdu

end PDEBase.HamiltonJacobi
