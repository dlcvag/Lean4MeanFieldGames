/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaMultidimCalculus

/-!
# Components of a `C²` map into `ℝᵖ`, for the general Itô formula

Øksendal's Theorem 4.2.1 applies to a `C²` map `g(t, x) = (g_1(t, x), …, g_p(t, x))` from
`[0, ∞) × ℝⁿ` into `ℝᵖ`, and its statement takes the partial derivatives of `g` and then their
component number `k`: `∂ₜg(t, x)_k`, `(∂ᵢg)(t, x)_k` and `(∂ᵢⱼg)(t, x)_k`. The proof works with
the real function `g_k`. This file shows that the two agree on `[0, ∞) × ℝⁿ`, since the
projection onto a coordinate is a continuous linear map, and that the coefficients of the formula
for `g_k` are continuous there.

## Main results

* `AnalysisBase.Stochastic.contDiffOn_uncurry_component`: each component `g_k` is `C²` on
  `[0, ∞) × ℝⁿ`.
* `AnalysisBase.Stochastic.derivWithin_component`, `fderiv_component`,
  `fderiv_fderiv_component`: `∂ₜg_k`, `∂ᵢg_k` and `∂ᵢⱼg_k` are the components of `∂ₜg`, `∂ᵢg`
  and `∂ᵢⱼg`.
* `AnalysisBase.Stochastic.continuousOn_partialTime_component`,
  `continuousOn_partialSpace_component`, `continuousOn_partialSpace2_component`: these
  coefficients are continuous on `[0, ∞) × ℝⁿ`.
-/

open Set

namespace AnalysisBase.Stochastic

variable {n p : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}

/-- Each component of a `C²` map on `[0, ∞) × ℝⁿ` is `C²` there. -/
theorem contDiffOn_uncurry_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) (k : Fin p) :
    ContDiffOn ℝ 2 (Function.uncurry fun t x ↦ g t x k) (Ici 0 ×ˢ univ) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).contDiff.comp_contDiffOn hg

/-- The slice `r ↦ g r x` of a `C²` map on `[0, ∞) × ℝⁿ` is differentiable within `[0, ∞)`. -/
private lemma differentiableOn_slice_time_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableOn ℝ (fun r ↦ g r x) (Ici 0) := by
  have h : ContDiffOn ℝ 2 (fun r : ℝ ↦ g r x) (Ici 0) :=
    hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun r hr ↦ ⟨hr, mem_univ _⟩
  exact h.differentiableOn two_ne_zero

/-- For `t ≥ 0`, the slice `x ↦ g t x` of a `C²` map on `[0, ∞) × ℝⁿ` is `C²`. -/
private lemma contDiff_slice_space_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 2 (g t) := by
  have h : ContDiffOn ℝ 2 (fun y ↦ g t y) univ :=
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨ht, mem_univ _⟩
  exact contDiffOn_univ.1 h

/-- The time derivative of a component is the component of the time derivative, for `t ≥ 0`. -/
theorem derivWithin_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin p) :
    derivWithin (fun r ↦ g r x) (Ici 0) t k = derivWithin (fun r ↦ g r x k) (Ici 0) t := by
  have hd := ((differentiableOn_slice_time_component hg x) t ht).hasDerivWithinAt
  have h := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt t hd
  exact (h.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm

/-- The space derivative of a component is the component of the space derivative, for
`t ≥ 0`. -/
theorem fderiv_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t)
    (x h : EuclideanSpace ℝ (Fin n)) (k : Fin p) :
    fderiv ℝ (g t) x h k = fderiv ℝ (fun y ↦ g t y k) x h := by
  have hd := ((contDiff_slice_space_component hg ht).differentiable two_ne_zero x).hasFDerivAt
  have e := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt.comp x
    hd).fderiv
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L h) e).symm

/-- The second space derivative `∂ⱼ(∂ᵢg_k)` of a component is the component of `∂ⱼ(∂ᵢg)`, for
`t ≥ 0`. -/
theorem fderiv_fderiv_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (k : Fin p) :
    fderiv ℝ (fun y ↦ fderiv ℝ (g t) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) k =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g t y' k) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  have hcomp : (fun y ↦ fderiv ℝ (fun y' ↦ g t y' k) y (EuclideanSpace.single i 1)) =
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) ∘
        fun y ↦ fderiv ℝ (g t) y (EuclideanSpace.single i 1) := by
    funext y
    exact (fderiv_component hg ht y _ k).symm
  have hF : Differentiable ℝ fun y ↦ fderiv ℝ (g t) y (EuclideanSpace.single i 1) :=
    (((contDiff_slice_space_component hg ht).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero).clm_apply (differentiable_const _)
  rw [hcomp, ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt.comp x
    (hF x).hasFDerivAt).fderiv]
  rfl

/-- The time derivative `∂ₜg(t, x)_k` is continuous on `[0, ∞) × ℝⁿ`. -/
theorem continuousOn_partialTime_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) (k : Fin p) :
    ContinuousOn (Function.uncurry fun t x ↦ derivWithin (fun r ↦ g r x) (Ici 0) t k)
      (Ici 0 ×ˢ univ) :=
  (continuousOn_partialTime_multidim (contDiffOn_uncurry_component hg k)).congr
    fun q hq ↦ derivWithin_component hg hq.1 q.2 k

/-- The space derivative `∂ᵢg(t, x)_k` is continuous on `[0, ∞) × ℝⁿ`. -/
theorem continuousOn_partialSpace_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) (k : Fin p) (i : Fin n) :
    ContinuousOn
      (Function.uncurry fun t x ↦ fderiv ℝ (g t) x (EuclideanSpace.single i 1) k)
      (Ici 0 ×ˢ univ) :=
  ((continuousOn_fderiv_slice_multidim (contDiffOn_uncurry_component hg k)).clm_apply
    continuousOn_const).congr fun q hq ↦ fderiv_component hg hq.1 q.2 _ k

/-- The second space derivative `∂ᵢⱼg(t, x)_k` is continuous on `[0, ∞) × ℝⁿ`. -/
theorem continuousOn_partialSpace2_component
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ici 0 ×ˢ univ)) (k : Fin p) (i j : Fin n) :
    ContinuousOn
      (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (g t) y
        (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) k)
      (Ici 0 ×ˢ univ) := by
  have hk := contDiffOn_uncurry_component hg k
  refine (((continuousOn_fderiv_fderiv_slice_multidim hk).clm_apply
    (continuousOn_const (c := EuclideanSpace.single j 1))).clm_apply
      (continuousOn_const (c := EuclideanSpace.single i 1))).congr fun q hq ↦ ?_
  have hs : ContDiff ℝ 2 fun y ↦ g q.1 y k :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).contDiff.comp
      (contDiff_slice_space_component hg hq.1)
  change fderiv ℝ (fun y ↦ fderiv ℝ (g q.1) y (EuclideanSpace.single i 1)) q.2
    (EuclideanSpace.single j 1) k = _
  rw [fderiv_fderiv_component hg hq.1 q.2 i j k, fderiv_partial_eq_fderiv_fderiv hs q.2 i j]

end AnalysisBase.Stochastic
