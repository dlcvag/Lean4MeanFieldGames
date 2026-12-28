/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatCauchy
import PDEBase.Parabolic.HeatKernelIntegrals
import PDEBase.Parabolic.LocalSubsolutionEstimates.Basic

/-!
# The heat kernel as a function of the space variable

The heat kernel `PDEBase.Parabolic.heatKernel n x s` with the time parameter `s` placed first,
`hk s x`, together with the facts that the mean-value inequality uses: smoothness in `x`, the
explicit gradient, Laplacian and time derivative, and the approximate-identity property against a
bounded continuous function.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Gradient Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- The heat kernel at time `s`, as a function of the space variable. -/
def hk {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ := heatKernel n z s

lemma hk_apply {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    hk s z = (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * s)) := rfl

lemma hk_pos {n : ℕ} {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin n)) : 0 < hk s z :=
  heatKernel_pos z hs

lemma hk_le {n : ℕ} {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin n)) :
    hk s z ≤ (4 * Real.pi * s) ^ (-(n : ℝ) / 2) :=
  heatKernel_le_const z hs

lemma hk_neg {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) : hk s (-z) = hk s z := by
  simp [hk_apply]

lemma contDiff_hk {n : ℕ} (s : ℝ) : ContDiff ℝ 2 (hk (n := n) s) := by
  have h : hk (n := n) s = fun z ↦ (4 * Real.pi * s) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖z‖ ^ 2 / (4 * s)) := funext (hk_apply s)
  rw [h]
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const _))

/-- Time derivative of the heat kernel. -/
lemma hasDerivAt_hk_time {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun τ ↦ hk τ z)
      ((‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) * hk s z) s := by
  have h4pt_pos : 0 < 4 * Real.pi * s := by positivity
  have ht_ne : s ≠ 0 := hs.ne'
  have hlin : HasDerivAt (fun τ : ℝ ↦ 4 * Real.pi * τ) (4 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
  have hrpow : HasDerivAt (fun τ : ℝ ↦ (4 * Real.pi * τ) ^ (-(n : ℝ) / 2))
      ((4 * Real.pi * s) ^ (-(n : ℝ) / 2 - 1) * (-(n : ℝ) / 2 * (4 * Real.pi))) s := by
    convert hlin.rpow_const (p := -(n : ℝ) / 2) (Or.inl h4pt_pos.ne') using 1
    ring
  have hrpow_simp : (4 * Real.pi * s) ^ (-(n : ℝ) / 2 - 1) * (-(n : ℝ) / 2 * (4 * Real.pi)) =
      (-(n : ℝ) / (2 * s)) * (4 * Real.pi * s) ^ (-(n : ℝ) / 2) := by
    rw [Real.rpow_sub h4pt_pos, Real.rpow_one]
    field_simp
  rw [hrpow_simp] at hrpow
  have hexp_arg : HasDerivAt (fun τ : ℝ ↦ -‖z‖ ^ 2 / (4 * τ)) (‖z‖ ^ 2 / (4 * s ^ 2)) s := by
    have h_eq : (fun τ : ℝ ↦ -‖z‖ ^ 2 / (4 * τ)) = fun τ : ℝ ↦ (-‖z‖ ^ 2 / 4) * τ⁻¹ := by
      ext τ; ring
    rw [h_eq]
    convert (hasDerivAt_inv ht_ne).const_mul (-‖z‖ ^ 2 / 4) using 1
    field_simp
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-‖z‖ ^ 2 / (4 * τ)))
      (Real.exp (-‖z‖ ^ 2 / (4 * s)) * (‖z‖ ^ 2 / (4 * s ^ 2))) s := hexp_arg.exp
  have hmul := hrpow.mul hexp
  convert hmul using 1
  · ext τ; exact hk_apply τ z
  · rw [hk_apply]; ring

/-- The Laplacian of the heat kernel in the space variable. -/
lemma laplacian_hk {n : ℕ} {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (hk s) z =
      (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) * hk s z := by
  have h := heatKernel_heat_eq z hs
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (hk (n := n) s)) z :=
    ((contDiff_hk s).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
  rw [laplacian_eq_sum_fderiv_fderiv hdiff]
  have hder : deriv (fun τ ↦ heatKernel n z τ) s =
      (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) * hk s z :=
    (hasDerivAt_hk_time z hs).deriv
  rw [hder] at h
  have : ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y ↦ heatKernel n y s)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ (hk (n := n) s)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := rfl
  rw [← this]
  linarith

/-- The gradient of the heat kernel. -/
lemma gradient_hk {n : ℕ} {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin n)) :
    gradient (hk s) z = (-(2 * s)⁻¹ * hk s z) • z := by
  have h := hasFDerivAt_heatKernel z hs
  have h' : HasFDerivAt (hk (n := n) s) ((-(heatKernel n z s / (2 * s))) • innerSL ℝ z) z := h
  rw [gradient, h'.fderiv]
  have : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      ((-(heatKernel n z s / (2 * s))) • innerSL ℝ z) = (-(2 * s)⁻¹ * hk s z) • z := by
    rw [map_smul]
    have h2 : (innerSL ℝ z : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) z := rfl
    rw [h2, LinearIsometryEquiv.symm_apply_apply]
    congr 1
    simp only [hk]
    ring
  exact this

/-- Approximate identity: the heat kernel at time `d * ε` centered at `x₀` integrates a bounded
continuous function to its value at `x₀`, as `ε → 0⁺`. -/
lemma tendsto_integral_hk {n : ℕ} {d : ℝ} (hd : 0 < d) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε : ℝ ↦ ∫ y, hk (d * ε) (x₀ - y) * g y) (𝓝[>] 0) (𝓝 (g x₀)) := by
  have hgb : MemLp g ⊤ volume :=
    memLp_top_of_bound hg.aestronglyMeasurable M (Eventually.of_forall hM)
  have h := heatCauchy_tendsto hg hgb x₀
  have hmap : Tendsto (fun ε : ℝ ↦ ((x₀, d * ε) : EuclideanSpace ℝ (Fin n) × ℝ)) (𝓝[>] 0)
      (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ ↦ d * ε) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun ε : ℝ ↦ d * ε) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_id (X := ℝ)).const_mul d).tendsto (0 : ℝ)
        exact h0.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.prodMk_nhds this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hd hε
  exact h.comp hmap

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
