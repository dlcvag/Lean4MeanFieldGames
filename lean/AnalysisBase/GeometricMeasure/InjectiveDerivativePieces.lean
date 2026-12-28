/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.GeometricMeasure.LipschitzNull
import AnalysisBase.GeometricMeasure.NormDetBounds

/-!
# The sets `E(c, T, i)` of Lemma 3.3

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), proof of
Lemma 3.3 (pp. 117–119), step 2. For `f : ℝⁿ → ℝᵐ`, a centre `c`, a linear map `T` and a radius
`r = 1/i`, `derivPiece f a b ε r c T` is the set of points `x` where `Df(x)` exists, `Jf(x) > 0`,
`|x - c| < r`, and

* `(⋆)`  `a |T v| ≤ |Df(x) v| ≤ b |T v|` for all `v`,
* `(⋆⋆)` `|f(y) - f(x) - Df(x)(y - x)| ≤ ε |T(y - x)|` for all `y` with `|y - x| < 2r`.

In the book `a = t⁻¹ + ε` and `b = t - ε`; here they are parameters with `t⁻¹ + ε ≤ a` and
`b + ε ≤ t`. We show that it is a Borel set (for continuous `f`), that `(⋆⋆⋆)`
`t⁻¹ |T(y-x)| ≤ |f(y) - f(x)| ≤ t |T(y-x)|` holds for `x, y` in it, and that `Jf` is comparable to
`|det T|` on it (the book's Claim).
-/

open MeasureTheory Metric Set Module
open scoped NNReal

namespace AnalysisBase.GeometricMeasure

variable {n m : ℕ}

local notation "𝔼ⁿ" => EuclideanSpace ℝ (Fin n)
local notation "𝔼ᵐ" => EuclideanSpace ℝ (Fin m)

/-- The set `E(c, T, i)` of Evans–Gariepy's proof of Lemma 3.3, with `r = 1/i`, `a = t⁻¹ + ε` and
`b = t - ε`. -/
def derivPiece (f : 𝔼ⁿ → 𝔼ᵐ) (a b ε r : ℝ) (c : 𝔼ⁿ) (T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : Set 𝔼ⁿ :=
  {x | DifferentiableAt ℝ f x ∧ 0 < (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet ∧ dist x c < r ∧
    (∀ v, a * ‖T v‖ ≤ ‖fderiv ℝ f x v‖ ∧ ‖fderiv ℝ f x v‖ ≤ b * ‖T v‖) ∧
    ∀ y, dist y x < 2 * r → ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖T (y - x)‖}

/-- The set `B = {x | Df(x) exists, Jf(x) > 0}` of Lemma 3.3 is Borel. -/
theorem measurableSet_differentiable_normDet_pos (f : 𝔼ⁿ → 𝔼ᵐ) :
    MeasurableSet {x | DifferentiableAt ℝ f x ∧
      0 < (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet} := by
  have hm : Measurable fun x => (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet :=
    continuous_normDet.measurable.comp (measurable_fderiv ℝ f)
  exact (measurableSet_of_differentiableAt ℝ f).inter (measurableSet_lt measurable_const hm)

/-- Condition `(⋆⋆)` need only be checked on a dense set of points `y`. -/
private theorem forall_ball_iff_forall_dense {D : Set 𝔼ⁿ} (hD : Dense D) {G : 𝔼ⁿ → ℝ}
    (hG : Continuous G) (x : 𝔼ⁿ) (ρ : ℝ) :
    (∀ y, dist y x < ρ → G y ≤ 0) ↔ ∀ y ∈ D, dist y x < ρ → G y ≤ 0 := by
  refine ⟨fun h y _ hy => h y hy, fun h y hy => ?_⟩
  have hcl : closure (ball x ρ ∩ D) ⊆ {y | G y ≤ 0} :=
    closure_minimal (fun z hz => h z hz.2 hz.1) (isClosed_le hG continuous_const)
  exact hcl (hD.open_subset_closure_inter isOpen_ball hy)

/-- The sets `E(c, T, i)` are Borel (book's step 2: "`E(c, T, i)` is a Borel set since `Df` is
Borel measurable"). -/
theorem measurableSet_derivPiece {f : 𝔼ⁿ → 𝔼ᵐ} (hf : Continuous f) (a b ε r : ℝ) (c : 𝔼ⁿ)
    (T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : MeasurableSet (derivPiece f a b ε r c T) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense 𝔼ⁿ
  -- the closed condition `(⋆)` on `Df(x)`
  have hstar : MeasurableSet {x | ∀ v, a * ‖T v‖ ≤ ‖fderiv ℝ f x v‖ ∧
      ‖fderiv ℝ f x v‖ ≤ b * ‖T v‖} := by
    have hX : IsClosed {L : 𝔼ⁿ →L[ℝ] 𝔼ᵐ | ∀ v, a * ‖T v‖ ≤ ‖L v‖ ∧ ‖L v‖ ≤ b * ‖T v‖} := by
      simp only [Set.ofPred_forall, Set.ofPred_and]
      refine isClosed_iInter fun v => (isClosed_le continuous_const ?_).inter
        (isClosed_le ?_ continuous_const) <;>
        exact (ContinuousLinearMap.apply ℝ 𝔼ᵐ v).continuous.norm
    exact hX.measurableSet.preimage (measurable_fderiv ℝ f)
  -- the condition `(⋆⋆)`, by density
  have hstar2 : MeasurableSet {x | ∀ y, dist y x < 2 * r →
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖T (y - x)‖} := by
    have hset : {x | ∀ y, dist y x < 2 * r →
        ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖T (y - x)‖} =
        ⋂ y ∈ D, ({x | ¬ dist y x < 2 * r} ∪
          {x | ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖T (y - x)‖}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      have hG : Continuous fun y => ‖f y - f x - fderiv ℝ f x (y - x)‖ - ε * ‖T (y - x)‖ := by
        fun_prop
      have := forall_ball_iff_forall_dense hD hG x (2 * r)
      simp only [sub_nonpos] at this
      rw [this]
      simp only [imp_iff_not_or]
    rw [hset]
    refine MeasurableSet.biInter hDc fun y _ => ?_
    refine (measurableSet_lt (measurable_const.dist measurable_id) measurable_const).compl.union ?_
    have h1 : Measurable fun x => fderiv ℝ f x (y - x) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp
        ((measurable_fderiv ℝ f).prodMk (measurable_const.sub measurable_id))
    exact measurableSet_le (by have := hf.measurable; fun_prop) (by fun_prop)
  have hm := measurableSet_differentiable_normDet_pos (f := f)
  have hball : MeasurableSet {x | dist x c < r} := measurableSet_lt (by fun_prop) measurable_const
  have := ((hm.inter hball).inter hstar).inter hstar2
  convert this using 1
  ext x
  simp only [derivPiece, Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

/-- **Estimate `(⋆⋆⋆)`** (book's step 2): for `x, y ∈ E(c, T, i)`,
`t⁻¹ |T(y - x)| ≤ |f(y) - f(x)| ≤ t |T(y - x)|`. -/
theorem norm_sub_bounds_of_mem_derivPiece {f : 𝔼ⁿ → 𝔼ᵐ} {a b ε r t : ℝ} {c : 𝔼ⁿ}
    {T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ} (ha : t⁻¹ + ε ≤ a) (hb : b + ε ≤ t) {x y : 𝔼ⁿ}
    (hx : x ∈ derivPiece f a b ε r c T) (hy : y ∈ derivPiece f a b ε r c T) :
    t⁻¹ * ‖T (y - x)‖ ≤ ‖f y - f x‖ ∧ ‖f y - f x‖ ≤ t * ‖T (y - x)‖ := by
  obtain ⟨-, -, hxc, hstar, hrem⟩ := hx
  have hyc := hy.2.2.1
  have hd : dist y x < 2 * r := by
    have := dist_triangle_right y x c
    linarith
  have hR := hrem y hd
  obtain ⟨h1, h2⟩ := hstar (y - x)
  have h0 : 0 ≤ ‖T (y - x)‖ := norm_nonneg _
  set w := f y - f x with hw
  set R := w - fderiv ℝ f x (y - x) with hR'
  have e1 : ‖fderiv ℝ f x (y - x)‖ ≤ ‖w‖ + ‖R‖ := by
    have : fderiv ℝ f x (y - x) = w - R := by simp [hR']
    rw [this]; exact norm_sub_le _ _
  have e2 : ‖w‖ ≤ ‖fderiv ℝ f x (y - x)‖ + ‖R‖ := by
    have : w = fderiv ℝ f x (y - x) + R := by simp [hR']
    rw [this]; simpa using norm_add_le _ _
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha) h0, mul_nonneg (sub_nonneg.2 hb) h0]

/-- **The Jacobian on `E(c, T, i)`** (book's Claim, step 3): for an automorphism `T` and
`x ∈ E(c, T, i)` with `0 < a`, `0 ≤ b`: `aⁿ |det T| ≤ Jf(x) ≤ bⁿ |det T|`. -/
theorem normDet_bounds_of_mem_derivPiece {f : 𝔼ⁿ → 𝔼ᵐ} {a b ε r : ℝ} {c : 𝔼ⁿ}
    (T : 𝔼ⁿ ≃L[ℝ] 𝔼ⁿ) (ha : 0 < a) (hb : 0 ≤ b) {x : 𝔼ⁿ}
    (hx : x ∈ derivPiece f a b ε r c (T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ)) :
    a ^ n * |LinearMap.det ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ)| ≤
        (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet ∧
      (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet ≤
        b ^ n * |LinearMap.det ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ)| := by
  have hstar := hx.2.2.2.1
  set L : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ := (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ) with hL
  set M : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ := L ∘ₗ (T.symm : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) with hM
  have hLM : L = M ∘ₗ ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ) := by
    ext v; simp [hM]
  have hnorm : ∀ v, a * ‖v‖ ≤ ‖M v‖ ∧ ‖M v‖ ≤ b * ‖v‖ := by
    intro v
    have := hstar (T.symm v)
    simpa [hM, hL] using this
  have hfin : finrank ℝ 𝔼ⁿ = n := finrank_euclideanSpace_fin
  have hdet : L.normDet = M.normDet * |LinearMap.det ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ)| := by
    rw [hLM, LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearMap.normDet_eq_abs_det]
  have hlow := pow_le_normDet_of_le_norm M (c := a.toNNReal) (by simpa using ha)
    (fun v => by simpa [Real.coe_toNNReal _ ha.le] using (hnorm v).1)
  have hup := normDet_le_pow_of_norm_le M (c := b.toNNReal)
    (fun v => by simpa [Real.coe_toNNReal _ hb] using (hnorm v).2)
  rw [hfin, Real.coe_toNNReal _ ha.le] at hlow
  rw [hfin, Real.coe_toNNReal _ hb] at hup
  rw [hdet]
  have h0 := abs_nonneg (LinearMap.det ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ))
  exact ⟨mul_le_mul_of_nonneg_right hlow h0, mul_le_mul_of_nonneg_right hup h0⟩

end AnalysisBase.GeometricMeasure
