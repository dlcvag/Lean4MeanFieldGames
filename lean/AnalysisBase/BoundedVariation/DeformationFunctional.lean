/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.DeformationBasic
import AnalysisBase.BoundedVariation.DeformationTensor
import AnalysisBase.BoundedVariation.SignedFunctionalRiesz

/-! # The symmetric-gradient functional of a field of bounded deformation

For a field `u` of bounded deformation on `Ω` and a pair `(i, j)`, the functional
`φ ↦ ∫_Ω (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2` on smooth tests supported in `Ω` is bounded by the total
deformation `|ε(u)|(Ω)` times the supremum norm of `φ`: pair `u` with the symmetric tensor field
`φ (eᵢ ⊗ eⱼ + eⱼ ⊗ eᵢ)/2`, whose Frobenius norm is at most `|φ|`. Hahn–Banach and the
representation of bounded functionals (`exists_signedMeasure_of_functional`) then give a finite
signed measure `εᵢⱼ` carried by `Ω` with `∫_Ω (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2 = -∫ φ dεᵢⱼ`.

The argument follows `exists_sharp_gradient` in
`AnalysisBase.BoundedVariation.DerivativeInterface`, adapted to the symmetric gradient.

* `bdPairing Ω u i j f`: the pairing `∫_Ω (uᵢ ∂ⱼf + uⱼ ∂ᵢf)/2`.
* `exists_pair_measure`: the signed measure `εᵢⱼ` for a single pair.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The pairing `∫_Ω (uᵢ ∂ⱼf + uⱼ ∂ᵢf)/2` of the symmetric gradient of `u` with a test `f`. -/
noncomputable def bdPairing (Ω : Set (E d)) (u : E d → E d) (i j : Fin d) (f : E d → ℝ) : ℝ :=
  ∫ x in Ω, (u x i * coordDeriv f j x + u x j * coordDeriv f i x) / 2

theorem integrable_bdPairing_term {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) {f : E d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (i j : Fin d) :
    Integrable (fun x => (u x i * coordDeriv f j x + u x j * coordDeriv f i x) / 2)
      (volume.restrict Ω) := by
  refine Integrable.div_const (Integrable.add ?_ ?_) 2
  · exact integrableOn_mul_of_compact (integrable_component hu i)
      (continuous_coordDeriv_of_contDiff hf j) (hc.fderiv_apply ℝ _)
  · exact integrableOn_mul_of_compact (integrable_component hu j)
      (continuous_coordDeriv_of_contDiff hf i) (hc.fderiv_apply ℝ _)

theorem bdPairing_add {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) {f g : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (i j : Fin d) :
    bdPairing Ω u i j (fun y => f y + g y) = bdPairing Ω u i j f + bdPairing Ω u i j g := by
  have hf1 : ContDiff ℝ 1 f := by simpa using contDiff_infty.1 hf 1
  have hg1 : ContDiff ℝ 1 g := by simpa using contDiff_infty.1 hg 1
  unfold bdPairing
  rw [← integral_add (integrable_bdPairing_term hu hf1 hfc i j)
    (integrable_bdPairing_term hu hg1 hgc i j)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [coordDeriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    coordDeriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  ring

theorem bdPairing_smul {Ω : Set (E d)} {u : E d → E d} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (i j : Fin d) :
    bdPairing Ω u i j (fun y => c * f y) = c * bdPairing Ω u i j f := by
  unfold bdPairing
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [coordDeriv_const_mul c (hf.differentiable (by simp) x),
    coordDeriv_const_mul c (hf.differentiable (by simp) x)]
  ring

theorem bdPairing_neg {Ω : Set (E d)} {u : E d → E d} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin d) :
    bdPairing Ω u i j (fun y => -f y) = -bdPairing Ω u i j f := by
  have h := bdPairing_smul (Ω := Ω) (u := u) hf (-1) i j
  simpa using h

/-- The coefficients of the symmetric matrix `(eᵢ ⊗ eⱼ + eⱼ ⊗ eᵢ)/2`. -/
noncomputable def symUnit (i j k l : Fin d) : ℝ :=
  ((if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)) / 2

theorem symUnit_symm (i j k l : Fin d) : symUnit i j k l = symUnit i j l k := by
  unfold symUnit
  rw [add_comm]
  simp only [and_comm]

theorem sum_sq_symUnit_le (i j : Fin d) : ∑ k, ∑ l, symUnit i j k l ^ 2 ≤ 1 := by
  have h1 : ∀ k l : Fin d, symUnit i j k l ^ 2 ≤
      ((if k = i ∧ l = j then (1 : ℝ) else 0) + (if k = j ∧ l = i then 1 else 0)) / 2 := by
    intro k l
    unfold symUnit
    split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h1 k l).trans ?_
  simp [Finset.sum_add_distrib, ← Finset.sum_div, ite_and]

theorem sum_symUnit_mul (a g : Fin d → ℝ) (i j : Fin d) :
    ∑ k, ∑ l, a k * (symUnit i j k l * g l) = (a i * g j + a j * g i) / 2 := by
  have h : ∀ k l : Fin d, a k * (symUnit i j k l * g l) =
      (if k = i ∧ l = j then a k * g l / 2 else 0) +
        (if k = j ∧ l = i then a k * g l / 2 else 0) := by
    intro k l
    unfold symUnit
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, ite_and]
  simp
  ring

/-- The symmetric tensor field `f (eᵢ ⊗ eⱼ + eⱼ ⊗ eᵢ)/2` attached to a smooth test `f`
with `|f| ≤ 1`. -/
noncomputable def bdTensorOf {Ω : Set (E d)} (f : E d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) (hb : ∀ x, |f x| ≤ 1) (i j : Fin d) :
    SymUnitTensorField d Ω where
  val k l x := f x * symUnit i j k l
  smooth k l := hf.mul contDiff_const
  compact k l := hc.mul_right
  inside k l := (tsupport_mul_subset_left).trans hs
  symm k l := by funext x; simp only [symUnit_symm i j k l]
  bound x := by
    have h : ∑ k, ∑ l, (f x * symUnit i j k l) ^ 2 = f x ^ 2 * ∑ k, ∑ l, symUnit i j k l ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    rw [h]
    have h2 : f x ^ 2 ≤ 1 := by
      have := hb x
      nlinarith [abs_nonneg (f x), sq_abs (f x)]
    have h3 := sum_sq_symUnit_le i j
    have h4 : 0 ≤ ∑ k, ∑ l, symUnit i j k l ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (f x)]

theorem pairing_bdTensorOf {Ω : Set (E d)} {u : E d → E d} (f : E d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) (hb : ∀ x, |f x| ≤ 1) (i j : Fin d) :
    (∫ x in Ω, ∑ k, ∑ l, u x k * coordDeriv ((bdTensorOf f hf hc hs hb i j).val k l) l x) =
      bdPairing Ω u i j f := by
  unfold bdPairing
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [bdTensorOf]
  have hd (k l : Fin d) : coordDeriv (fun y => f y * symUnit i j k l) l x =
      symUnit i j k l * coordDeriv f l x := by
    have := coordDeriv_const_mul (symUnit i j k l) (hf.differentiable (by simp) x) l
    simpa only [mul_comm] using this
  simp_rw [hd]
  exact sum_symUnit_mul (fun k => u x k) (coordDeriv f · x) i j

end AnalysisBase.BoundedVariation
