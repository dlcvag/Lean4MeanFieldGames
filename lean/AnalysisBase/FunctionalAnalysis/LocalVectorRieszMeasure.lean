/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.LocalVectorRieszVar
import AnalysisBase.FunctionalAnalysis.LocalVectorRieszDual

/-!
# The measure and the density of the Riesz representation theorem

Evans–Gariepy, revised edition, Theorem 1.38, proof Steps 4 and 7, printed pp. 60–63. The measure
is `NNRealRMK.rieszMeasure` of the functional `lamLinear` (a departure from the book, which builds
it by hand in Claims 1 and 2); the density comes from `exists_bounded_density` applied to each
coordinate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

section Fields

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- The norm of a field as a compactly supported `ℝ≥0`-valued function. -/
noncomputable def normCc [T2Space X] (g : C_c(X, EuclideanSpace ℝ (Fin m))) : C_c(X, ℝ≥0) where
  toFun x := ‖g x‖₊
  continuous_toFun := g.continuous.nnnorm
  hasCompactSupport' := HasCompactSupport.intro g.hasCompactSupport (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx])

@[simp] theorem normCc_apply [T2Space X] (g : C_c(X, EuclideanSpace ℝ (Fin m))) (x : X) :
    (normCc g x : ℝ) = ‖g x‖ := rfl

/-- The `j`th coordinate of a field. -/
noncomputable def coordCc [T2Space X] (g : C_c(X, EuclideanSpace ℝ (Fin m))) (j : Fin m) :
    C_c(X, ℝ) where
  toFun x := g x j
  continuous_toFun := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp g.continuous
  hasCompactSupport' := HasCompactSupport.intro g.hasCompactSupport (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx])

/-- The field `f e_j` for a scalar function `f`. -/
noncomputable def fieldCc [T2Space X] (f : C_c(X, ℝ)) (j : Fin m) :
    C_c(X, EuclideanSpace ℝ (Fin m)) where
  toFun x := f x • EuclideanSpace.single j (1 : ℝ)
  continuous_toFun := f.continuous.smul continuous_const
  hasCompactSupport' := HasCompactSupport.intro f.hasCompactSupport (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx])

@[simp] theorem fieldCc_apply [T2Space X] (f : C_c(X, ℝ)) (j : Fin m) (x : X) :
    fieldCc f j x = f x • EuclideanSpace.single j (1 : ℝ) := rfl

@[simp] theorem coordCc_apply [T2Space X] (g : C_c(X, EuclideanSpace ℝ (Fin m))) (j : Fin m)
    (x : X) : coordCc g j x = g x j := rfl

theorem norm_fieldCc [T2Space X] (f : C_c(X, ℝ)) (j : Fin m) (x : X) :
    ‖fieldCc f j x‖ = ‖f x‖ := by
  simp [norm_smul]

theorem sum_fieldCc [T2Space X] (g : C_c(X, EuclideanSpace ℝ (Fin m))) :
    ∑ j, fieldCc (coordCc g j) j = g := by
  apply DFunLike.ext
  intro x
  simp only [CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply, fieldCc_apply,
    coordCc_apply]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end Fields

/-- Scalar multiplication by `e_j` as a linear map `C_c(X, ℝ) → C_c(X, ℝᵐ)`. -/
noncomputable def fieldLin {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} (j : Fin m) :
    C_c(X, ℝ) →ₗ[ℝ] C_c(X, EuclideanSpace ℝ (Fin m)) where
  toFun f := fieldCc f j
  map_add' f g := by
    apply DFunLike.ext
    intro x
    simp [add_smul]
  map_smul' c f := by
    apply DFunLike.ext
    intro x
    simp [mul_smul]

section Main

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}
  (L : C_c(X, EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ)
  (hL : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(X, EuclideanSpace ℝ (Fin m)),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : X → EuclideanSpace ℝ (Fin m)) ⊆ K → L f ≤ C)

/-- The Riesz–Markov–Kakutani measure of the functional `λ`. -/
noncomputable def rieszMu : Measure X := NNRealRMK.rieszMeasure (lamLinear L hL)

theorem rieszMu_regular : (rieszMu L hL).Regular := NNRealRMK.rieszMeasure_regular _

include hL in
theorem integral_rieszMu (f : C_c(X, ℝ≥0)) :
    ∫ x, (f x : ℝ) ∂(rieszMu L hL) = lamR L (fun x => (f x : ℝ)) := by
  rw [rieszMu, NNRealRMK.integral_rieszMeasure, coe_lamLinear L hL]

include hL in
/-- `|L g| ≤ ∫ |g| dμ`, the book's `λ (|g|) = ∫ |g| dμ` (Claim 4). -/
theorem abs_L_le_integral (g : C_c(X, EuclideanSpace ℝ (Fin m))) :
    |L g| ≤ ∫ x, ‖g x‖ ∂(rieszMu L hL) := by
  have h1 := le_lamR L hL (f := normCc g) (g := g) (fun x => le_of_eq rfl)
  have h2 := integral_rieszMu L hL (normCc g)
  simp only [normCc_apply] at h2
  rw [h2]
  exact h1

/-- The density `σ` of Claim 5: coordinatewise from the dual of `L¹`. For any measure `μ`
finite on compact sets with `|L g| ≤ ∫ |g| dμ`. -/
theorem exists_riesz_density (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (hb : ∀ g : C_c(X, EuclideanSpace ℝ (Fin m)), |L g| ≤ ∫ x, ‖g x‖ ∂μ) :
    ∃ σ : X → EuclideanSpace ℝ (Fin m), AEStronglyMeasurable σ μ ∧
      (∀ᵐ x ∂μ, ‖σ x‖ ≤ m) ∧
      ∀ g : C_c(X, EuclideanSpace ℝ (Fin m)),
        Integrable (fun x => inner ℝ (g x) (σ x)) μ ∧
          L g = ∫ x, inner ℝ (g x) (σ x) ∂μ := by
  have hj : ∀ j : Fin m, ∃ s : X → ℝ, AEStronglyMeasurable s μ ∧ (∀ᵐ x ∂μ, ‖s x‖ ≤ 1) ∧
      ∀ f : C_c(X, ℝ), Integrable (fun x => s x * f x) μ ∧
        L (fieldCc f j) = ∫ x, s x * f x ∂μ := fun j => by
    refine exists_bounded_density μ (L ∘ₗ fieldLin (X := X) j) (fun f => ?_)
    have h := hb (fieldCc f j)
    simp only [norm_fieldCc] at h
    exact h
  choose s hsm hsb hsr using hj
  refine ⟨fun x => ∑ j, s j x • EuclideanSpace.single j (1 : ℝ), ?_, ?_, fun g => ?_⟩
  · exact Finset.aestronglyMeasurable_fun_sum _ (fun j _ => (hsm j).smul
      (aestronglyMeasurable_const (b := EuclideanSpace.single j (1 : ℝ))))
  · have : ∀ᵐ x ∂μ, ∀ j, ‖s j x‖ ≤ 1 := ae_all_iff.2 hsb
    filter_upwards [this] with x hx
    calc ‖∑ j, s j x • EuclideanSpace.single j (1 : ℝ)‖
        ≤ ∑ j, ‖s j x • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun j _ => by simpa [norm_smul] using hx j)
      _ = m := by simp
  · have hin : ∀ x, inner ℝ (g x) (∑ j, s j x • EuclideanSpace.single j (1 : ℝ)) =
        ∑ j, s j x * coordCc g j x := fun x => by
      simp [inner_sum, inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
    simp only [hin]
    refine ⟨integrable_finsetSum _ (fun j _ => (hsr j (coordCc g j)).1), ?_⟩
    rw [integral_finsetSum _ (fun j _ => (hsr j (coordCc g j)).1)]
    conv_lhs => rw [← sum_fieldCc g]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => (hsr j (coordCc g j)).2)

end Main

end AnalysisBase.FunctionalAnalysis
