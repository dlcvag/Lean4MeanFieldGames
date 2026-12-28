/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Trace inequalities for positive semidefinite maps and the Hessian of a convex function

* `AnalysisBase.Convex.opNorm_le_trace_of_isPositive`: a positive semidefinite map `P` on a
  finite-dimensional real inner product space has `‖P‖ ≤ tr P`.
* `AnalysisBase.Convex.trace_comp_nonpos_of_isPositive_neg`: if `A` is positive semidefinite and
  `-B` is positive semidefinite, then `tr (A ∘ B) ≤ 0`, with no commutation assumed.
* `AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_isOpen`: a `C²` function that is convex
  on an open set has a positive semidefinite Hessian there.
* `AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_closedBall`: the same on a closed ball.

Both trace inequalities use the eigenbasis of a symmetric map; Mathlib has `LinearMap.IsPositive`
and `IsPositive.trace_nonneg`, but not these two.
-/

open Set Filter Metric
open scoped InnerProductSpace Topology

namespace AnalysisBase.Convex

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Operator norm at most the trace.** A positive semidefinite linear map `P` on a
finite-dimensional real inner product space satisfies `‖P‖ ≤ tr P`. -/
theorem opNorm_le_trace_of_isPositive {P : E →L[ℝ] E} (hP : (P : E →ₗ[ℝ] E).IsPositive) :
    ‖P‖ ≤ LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) := by
  have hn : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  set b := hP.isSymmetric.eigenvectorBasis hn with hb
  set μ := hP.isSymmetric.eigenvalues hn with hμ
  have hPb : ∀ i, P (b i) = μ i • b i := fun i => hP.isSymmetric.apply_eigenvectorBasis hn i
  have hμ_nonneg : ∀ i, 0 ≤ μ i := by
    intro i
    have h := hP.2 (b i)
    rw [RCLike.re_to_real, show (P : E →ₗ[ℝ] E) (b i) = μ i • b i from hPb i,
      real_inner_smul_left] at h
    simpa [b.orthonormal.1 i] using h
  have htrace : LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) = ∑ i, μ i :=
    hP.isSymmetric.trace_eq_sum_eigenvalues hn
  set T : ℝ := ∑ i, μ i with hT
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun i _ => hμ_nonneg i
  have hμ_le : ∀ i, μ i ≤ T := fun i =>
    Finset.single_le_sum (f := μ) (fun j _ => hμ_nonneg j) (Finset.mem_univ i)
  rw [htrace]
  refine ContinuousLinearMap.opNorm_le_bound P hT_nonneg fun v => ?_
  have hcoord : ∀ i, ⟪b i, P v⟫_ℝ = μ i * ⟪b i, v⟫_ℝ := by
    intro i
    have hsym : ⟪b i, P v⟫_ℝ = ⟪P (b i), v⟫_ℝ := (hP.isSymmetric (b i) v).symm
    rw [hsym, hPb i, real_inner_smul_left]
  have hsq : ‖P v‖ ^ 2 ≤ (T * ‖v‖) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (P v), mul_pow, ← b.sum_sq_norm_inner_right v,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoord i, norm_mul, mul_pow, Real.norm_eq_abs]
    have h1 : |μ i| = μ i := abs_of_nonneg (hμ_nonneg i)
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hμ_nonneg i) (hμ_le i) 2) (by positivity)
  exact le_of_sq_le_sq (by simpa using hsq) (by positivity)

/-- **A positive semidefinite map against a negative semidefinite one has nonpositive trace.**
If `A` and `-B` are positive semidefinite then `tr (A ∘ B) ≤ 0`; `A` and `B` need not commute. -/
theorem trace_comp_nonpos_of_isPositive_neg {A B : E →ₗ[ℝ] E} (hA : A.IsPositive)
    (hB : (-B).IsPositive) : LinearMap.trace ℝ E (A ∘ₗ B) ≤ 0 := by
  have hn : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  set b := hA.isSymmetric.eigenvectorBasis hn
  set μ := hA.isSymmetric.eigenvalues hn
  have hAb : ∀ i, A (b i) = μ i • b i := fun i => hA.isSymmetric.apply_eigenvectorBasis hn i
  have hμ_nonneg : ∀ i, 0 ≤ μ i := by
    intro i
    have h := hA.2 (b i)
    rw [RCLike.re_to_real, hAb i, real_inner_smul_left] at h
    simpa [b.orthonormal.1 i] using h
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_nonpos fun i _ => ?_
  have h1 : ⟪b i, A (B (b i))⟫_ℝ = μ i * ⟪b i, B (b i)⟫_ℝ := by
    rw [← hA.isSymmetric (b i) (B (b i)), hAb i, real_inner_smul_left]
  have h2 : ⟪b i, B (b i)⟫_ℝ ≤ 0 := by
    have := hB.2 (b i)
    simp only [LinearMap.neg_apply, inner_neg_left, RCLike.re_to_real] at this
    rw [real_inner_comm]
    linarith
  simp only [LinearMap.comp_apply]
  rw [h1]
  exact mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg i) h2

end Trace

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Hessian of a `C²` function convex on an open set is positive semidefinite.** -/
theorem fderiv_fderiv_nonneg_of_convexOn_isOpen {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hconv : ConvexOn ℝ U f) {x : E} (hx : x ∈ U) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  set S : Set ℝ := {t | x + t • v ∈ U} with hS
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hSopen : IsOpen S := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hS0 : (0 : ℝ) ∈ S := by simpa [hS] using hx
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  set g : ℝ → ℝ := fun t => f (x + t • v) with hg
  have hg' : ∀ t ∈ S, HasDerivAt g (fderiv ℝ f (x + t • v) v) t := fun t ht =>
    (hdiff _ ht).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hSconv : Convex ℝ S := by
    intro s hs t ht a b ha hb hab
    have : x + (a • s + b • t) • v = a • (x + s • v) + b • (x + t • v) := by
      calc x + (a • s + b • t) • v = (a + b) • x + (a * s + b * t) • v := by
            rw [hab, one_smul]; simp only [smul_eq_mul]
        _ = _ := by module
    show x + (a • s + b • t) • v ∈ U
    rw [this]
    exact hconv.1 hs ht ha hb hab
  have hg_conv : ConvexOn ℝ S g := by
    refine ⟨hSconv, fun s hs t ht a b ha hb hab => ?_⟩
    have heq : x + (a • s + b • t) • v = a • (x + s • v) + b • (x + t • v) := by
      calc x + (a • s + b • t) • v = (a + b) • x + (a * s + b * t) • v := by
            rw [hab, one_smul]; simp only [smul_eq_mul]
        _ = _ := by module
    simpa only [hg, heq] using hconv.2 hs ht ha hb hab
  have hmono : MonotoneOn (deriv g) S :=
    hg_conv.monotoneOn_deriv (fun t ht => (hg' t ht).differentiableAt)
  have hf2 : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdf2_at : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa using hdf2.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    hdf2_at.comp_hasDerivAt 0 (hline 0)
  have hg'' : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  refine ge_of_tendsto hg''.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hSopen.mem_nhds hS0)]
    with t ht htS
  have hle := hmono hS0 htS (mem_Ioi.mp ht).le
  rw [(hg' 0 hS0).deriv, (hg' t htS).deriv] at hle
  simp only [zero_add, smul_eq_mul, zero_smul, add_zero] at hle ⊢
  exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp ht).le) (sub_nonneg.mpr hle)

/-- **The Hessian of a `C²` function convex on a closed ball is positive semidefinite on the
ball**, boundary included. -/
theorem fderiv_fderiv_nonneg_of_convexOn_closedBall {f : E → ℝ} (hf : ContDiff ℝ 2 f) {c : E}
    {r : ℝ} (hr : 0 < r) (hconv : ConvexOn ℝ (closedBall c r) f) {p : E}
    (hp : p ∈ closedBall c r) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) p v v := by
  have hcont : Continuous fun q : E => fderiv ℝ (fderiv ℝ f) q v v :=
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const |>.clm_apply continuous_const
  have hball : ball c r ⊆ {q | 0 ≤ fderiv ℝ (fderiv ℝ f) q v v} := fun q hq =>
    fderiv_fderiv_nonneg_of_convexOn_isOpen isOpen_ball hf.contDiffOn
      (hconv.subset ball_subset_closedBall (convex_ball c r)) hq v
  have hclosed : IsClosed {q | 0 ≤ fderiv ℝ (fderiv ℝ f) q v v} :=
    isClosed_le continuous_const hcont
  rw [← closure_ball c hr.ne'] at hp
  exact closure_minimal hball hclosed hp

end Hessian

end AnalysisBase.Convex
