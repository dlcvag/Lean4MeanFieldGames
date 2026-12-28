/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTranslation

/-! # The translation estimate on the line

Step 3 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, in dimension one, where there is no
fundamental kernel and none is needed: the antiderivative of a test field `ψ` along the line gives
the tensor `Θ(x) = ∫_{x}^{x - h} ψ` with `Θ' = ψ(· - h) - ψ` and `|Θ| ≤ ‖h‖`.

* `translation_le_line`: for `v` integrable on `E 1`, vanishing outside `closedBall 0 R`, with
  finite total deformation, `∫ ‖v(· + h) - v‖ ≤ ‖h‖ |ε(v)|(ℝ)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

/-- **The translation estimate in dimension one.** -/
theorem translation_le_line {v : E 1 → E 1} (hv : Integrable v) {R : ℝ} (hR : 0 ≤ R)
    (hv0 : ∀ x, R < ‖x‖ → v x = 0) (hV : deformationVariation (univ : Set (E 1)) v < ⊤)
    {h : E 1} (hh : ‖h‖ ≤ 1) :
    ∫ x, ‖v (x + h) - v x‖ ≤ ‖h‖ * (deformationVariation (univ : Set (E 1)) v).toReal := by
  refine translation_le_of_tensors hv hR hv0 hV hh (norm_nonneg h) ?_
  intro ψ hψd hψc hψ0 hψ1
  set e1 : E 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he1
  let e : E 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hx : ∀ x : E 1, x = (x 0) • e1 := fun x => by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [he1]
  set φ : ℝ → ℝ := fun t => ψ 0 (t • e1) with hφ
  have hφd : ContDiff ℝ ∞ φ := (hψd 0).comp (contDiff_id.smul contDiff_const)
  have hφ1 : ∀ t, |φ t| ≤ 1 := fun t => hψ1 0 _
  have hψφ : ∀ x : E 1, ψ 0 x = φ (x 0) := fun x => by
    simp only [hφ]
    exact congrArg (ψ 0) (hx x)
  set P : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, φ t with hP
  have hPd : ∀ s, HasDerivAt P (φ s) s := fun s =>
    (hφd.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hPsm : ContDiff ℝ ∞ P := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hPd s).differentiableAt, ?_⟩
    have : deriv P = φ := funext fun s => (hPd s).deriv
    rw [this]; exact hφd
  set Q : ℝ → ℝ := fun s => P (s - h 0) - P s with hQ
  have hQd : ∀ s, HasDerivAt Q (φ (s - h 0) - φ s) s := fun s =>
    ((hPd (s - h 0)).comp_sub_const s (h 0)).sub (hPd s)
  have hQsm : ContDiff ℝ ∞ Q := (hPsm.comp (contDiff_id.sub contDiff_const)).sub hPsm
  have hQb : ∀ s, |Q s| ≤ ‖h‖ := fun s => by
    have h1 : Q s = ∫ t in s..(s - h 0), φ t := by
      simp only [hQ, hP]
      rw [intervalIntegral.integral_interval_sub_left]
      · exact (hφd.continuous.intervalIntegrable _ _)
      · exact (hφd.continuous.intervalIntegrable _ _)
    rw [h1, ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s - h 0)
      (f := φ) (C := 1) fun t _ => by simpa using hφ1 t
    refine this.trans ?_
    have h2 : |s - h 0 - s| ≤ ‖h‖ := by
      have := PiLp.norm_apply_le h 0
      simpa [abs_sub_comm] using this
    simpa using h2
  refine ⟨fun _ _ x => Q (x 0), fun i j => ?_, fun i j => rfl, fun i x => ?_, fun x _ => ?_⟩
  · exact hQsm.comp e.contDiff
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hdx : HasFDerivAt (fun x : E 1 => Q (x 0)) ((φ (x 0 - h 0) - φ (x 0)) • e) x :=
      (hQd (e x)).comp_hasFDerivAt x e.hasFDerivAt
    have : coordDeriv (fun y : E 1 => Q (y 0)) 0 x = φ (x 0 - h 0) - φ (x 0) := by
      unfold coordDeriv
      rw [hdx.fderiv]
      simp [e]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [this, hψφ, hψφ]
    simp
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb _) 2

end AnalysisBase.BoundedVariation
