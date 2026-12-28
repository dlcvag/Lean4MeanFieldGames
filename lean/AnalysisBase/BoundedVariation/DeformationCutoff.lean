/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationBasic

/-! # Cutoffs of fields of bounded deformation

Multiplying a field `u` by a smooth cutoff `χ` with compact support in `Ω` and extending by zero
gives a field of bounded deformation on all of `ℝ^d`, with
`|ε(χu)|(ℝ^d) ≤ |ε(u)|(Ω) + c ∫_Ω |u|`, where `c` depends on the gradient of `χ` only.
This is step 1 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`.

* `SymUnitTensorField.cutoff`: the product `χ Ψ` of a cutoff and a test field, a test field on `Ω`.
* `deformationVariation_cutoff_le`: the cutoff estimate.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- A cutoff: smooth, compactly supported inside `Ω`, with values in `[0, 1]`. -/
structure IsCutoff (Ω : Set (E d)) (χ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  inside : tsupport χ ⊆ Ω
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1

/-- The product of a cutoff and a symmetric unit tensor field is a symmetric unit tensor field
with compact support in `Ω`. -/
noncomputable def SymUnitTensorField.cutoff {Ω : Set (E d)} {χ : E d → ℝ} (hχ : IsCutoff Ω χ)
    (Ψ : SymUnitTensorField d (univ : Set (E d))) : SymUnitTensorField d Ω where
  val i j x := χ x * Ψ.val i j x
  smooth i j := hχ.smooth.mul (Ψ.smooth i j)
  compact i j := (Ψ.compact i j).mul_left
  inside i j := (tsupport_mul_subset_left).trans hχ.inside
  symm i j := by funext x; simp [Ψ.symm i j]
  bound x := by
    have h1 : ∀ i j, (χ x * Ψ.val i j x) ^ 2 = χ x ^ 2 * Ψ.val i j x ^ 2 := fun i j => by ring
    simp_rw [h1, ← Finset.mul_sum]
    have h2 : χ x ^ 2 ≤ 1 := by
      nlinarith [hχ.nonneg x, hχ.le_one x]
    calc χ x ^ 2 * ∑ i, ∑ j, Ψ.val i j x ^ 2 ≤ 1 * 1 :=
          mul_le_mul h2 (Ψ.bound x) (Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun j _ => sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1


/-- The first derivatives of a cutoff are bounded: `∑ⱼ |∂ⱼχ| ≤ K` for some `K ≥ 0`. -/
theorem IsCutoff.exists_gradient_bound {Ω : Set (E d)} {χ : E d → ℝ} (hχ : IsCutoff Ω χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ∑ j, |coordDeriv χ j x| ≤ K := by
  have hχ1 : ContDiff ℝ 1 χ := by simpa using contDiff_infty.1 hχ.smooth 1
  have hj : ∀ j : Fin d, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |coordDeriv χ j x| ≤ K := fun j => by
    obtain ⟨K, hK⟩ := (continuous_coordDeriv_of_contDiff hχ1 j).bounded_above_of_compact_support
      (hχ.compact.fderiv_apply ℝ _)
    refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
    have := hK x
    simp only [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  choose K hK0 hK using hj
  exact ⟨∑ j, K j, Finset.sum_nonneg fun j _ => hK0 j,
    fun x => Finset.sum_le_sum fun j _ => hK j x⟩

/-- Pointwise bound on the error term of the cutoff. -/
theorem abs_cutoff_error_le {K : ℝ} {χ : E d → ℝ}
    (Ψ : SymUnitTensorField d (univ : Set (E d))) (u : E d) (x : E d)
    (hK : ∑ j, |coordDeriv χ j x| ≤ K) :
    |∑ i, ∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)| ≤ d * K * ‖u‖ := by
  have hi : ∀ i : Fin d, |∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)| ≤ ‖u‖ * K := fun i => by
    calc |∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)|
        ≤ ∑ j, |u i * (Ψ.val i j x * coordDeriv χ j x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ‖u‖ * |coordDeriv χ j x| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul]
          have h1 : |u i| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u i
          have h2 := Ψ.abs_le_one i j x
          calc |u i| * (|Ψ.val i j x| * |coordDeriv χ j x|)
              ≤ ‖u‖ * (1 * |coordDeriv χ j x|) := by gcongr
            _ = ‖u‖ * |coordDeriv χ j x| := by rw [one_mul]
      _ = ‖u‖ * ∑ j, |coordDeriv χ j x| := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖u‖ * K := by gcongr
  calc |∑ i, ∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)|
      ≤ ∑ i, |∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ * K := Finset.sum_le_sum fun i _ => hi i
    _ = d * K * ‖u‖ := by simp; ring


/-- Leibniz rule for the coordinate derivative of a cutoff times a test component. -/
theorem coordDeriv_cutoff_mul {χ f : E d → ℝ} (hχ : ContDiff ℝ 1 χ) (hf : ContDiff ℝ 1 f)
    (j : Fin d) (x : E d) :
    coordDeriv (fun y => χ y * f y) j x =
      χ x * coordDeriv f j x + f x * coordDeriv χ j x := by
  unfold coordDeriv
  have := fderiv_mul (hχ.differentiable (by simp) x) (hf.differentiable (by simp) x)
  rw [show (fun y => χ y * f y) = χ * f from rfl, this]
  simp

/-- **The cutoff estimate.** If `χ` is a cutoff with compact support in `Ω` and `u` is integrable
on `Ω`, then `|ε(χu)|(ℝ^d) ≤ |ε(u)|(Ω) + c ∫_Ω |u|`, with `c` depending only on `∇χ`. -/
theorem deformationVariation_cutoff_le {Ω : Set (E d)} {χ : E d → ℝ} (hχ : IsCutoff Ω χ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : E d → E d, Integrable u (volume.restrict Ω) →
      deformationVariation (univ : Set (E d)) (fun x => χ x • u x) ≤
        deformationVariation Ω u + ENNReal.ofReal (c * ∫ x in Ω, ‖u x‖) := by
  obtain ⟨K, hK0, hK⟩ := hχ.exists_gradient_bound
  refine ⟨d * K, by positivity, fun u hu => ?_⟩
  have hχ1 : ContDiff ℝ 1 χ := by simpa using contDiff_infty.1 hχ.smooth 1
  unfold deformationVariation
  refine iSup_le fun Ψ => ?_
  set Φ := SymUnitTensorField.cutoff hχ Ψ with hΦ
  have hΨ1 := Ψ.contDiff_one
  -- the test integrand
  set g : E d → ℝ := fun x => ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x with hg
  set h : E d → ℝ := fun x => ∑ i, ∑ j, u x i * (Ψ.val i j x * coordDeriv χ j x) with hh
  have hgi : Integrable g (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_pairing_term hu Φ i j
  have hhi : Integrable h (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrableOn_mul_of_compact (integrable_component hu i)
        ((Ψ.smooth i j).continuous.mul (continuous_coordDeriv_of_contDiff hχ1 j))
        ((hχ.compact.fderiv_apply ℝ _).mul_left)
  -- the integrand is supported in `Ω`
  have hzero : ∀ x ∉ Ω, ∑ i, ∑ j, (χ x • u x) i * coordDeriv (Ψ.val i j) j x = 0 := by
    intro x hx
    have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hχ.inside hm)
    simp [this]
  have hpt : ∀ x, ∑ i, ∑ j, (χ x • u x) i * coordDeriv (Ψ.val i j) j x = g x - h x := by
    intro x
    simp only [hg, hh, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := coordDeriv_cutoff_mul hχ1 (hΨ1 i j) j x
    simp only [hΦ, SymUnitTensorField.cutoff, this, PiLp.smul_apply, smul_eq_mul]
    ring
  have hint : (∫ x in (univ : Set (E d)),
      ∑ i, ∑ j, (χ x • u x) i * coordDeriv (Ψ.val i j) j x) = (∫ x in Ω, g x) - ∫ x in Ω, h x := by
    rw [Measure.restrict_univ, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp_rw [hpt]
    exact integral_sub hgi hhi
  rw [hint]
  have hB : ‖∫ x in Ω, h x‖ ≤ d * K * ∫ x in Ω, ‖u x‖ := by
    have := norm_integral_le_of_norm_le (μ := volume.restrict Ω) (f := h)
      (g := fun x => d * K * ‖u x‖) (hu.norm.const_mul _)
      (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using abs_cutoff_error_le Ψ (u x) x (hK x))
    rwa [integral_const_mul] at this
  have hA : ENNReal.ofReal (∫ x in Ω, g x) ≤ ⨆ Φ : SymUnitTensorField d Ω,
      ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) :=
    le_iSup (fun Φ : SymUnitTensorField d Ω =>
      ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x)) Φ
  calc ENNReal.ofReal ((∫ x in Ω, g x) - ∫ x in Ω, h x)
      = ENNReal.ofReal ((∫ x in Ω, g x) + -∫ x in Ω, h x) := by rw [sub_eq_add_neg]
    _ ≤ ENNReal.ofReal (∫ x in Ω, g x) + ENNReal.ofReal (-∫ x in Ω, h x) :=
        ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add hA (ENNReal.ofReal_le_ofReal
        ((neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hB)))

end AnalysisBase.BoundedVariation
