/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationBasic

/-! # `C¹` fields with compact support have bounded deformation

A `C¹` field with compact support on `ℝ^d` has an integrable weak gradient, so it has bounded
deformation on every set, with `|ε(w)|(Ω) ≤ ∫_Ω |∇w|` (Frobenius norm). This is the case of
`W^{1,1} ⊆ BD` used by Temam and Strang, *Functions of bounded deformation* (1980), p. 12, for
the surjectivity of the trace.

* `integral_mul_coordDeriv_eq_neg`: integration by parts for `C¹` functions, one of them with
  compact support.
* `deformationVariation_le_of_contDiff`: the bound `|ε(w)|(Ω) ≤ ∫_Ω |∇w|`.
* `memBD_of_contDiff`: a `C¹` field with compact support has bounded deformation.
* `deformationVariation_add_le`, `bdNorm_add_le`: the total deformation and the norm are
  subadditive. -/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- **Integration by parts** for `C¹` functions on `ℝ^d`, one of them with compact support. -/
theorem integral_mul_coordDeriv_eq_neg {f g : E d → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (j : Fin d) :
    ∫ x, f x * coordDeriv g j x = -∫ x, coordDeriv f j x * g x := by
  have h1 : Integrable (fun x => f x * fderiv ℝ g x (EuclideanSpace.single j 1)) := by
    refine Continuous.integrable_of_hasCompactSupport
      (hf.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)) ?_
    exact (hc.fderiv_apply ℝ _).mul_left
  have h2 : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single j 1) * g x) := by
    refine Continuous.integrable_of_hasCompactSupport
      (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous) ?_
    exact hc.mul_left
  have h3 : Integrable (fun x => f x * g x) :=
    Continuous.integrable_of_hasCompactSupport (hf.continuous.mul hg.continuous) hc.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (v := EuclideanSpace.single j 1) h2 h1 h3 (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)

section Field

variable {Ω : Set (E d)} {w : E d → E d}

theorem coordDeriv_eq_zero_of_notMem_tsupport {f : E d → ℝ} {x : E d} (h : x ∉ tsupport f)
    (j : Fin d) : coordDeriv f j x = 0 := by
  have : fderiv ℝ f x = 0 := by
    by_contra hne
    exact h (support_fderiv_subset ℝ hne)
  simp [coordDeriv, this]

theorem contDiff_component (hw : ContDiff ℝ 1 w) (i : Fin d) :
    ContDiff ℝ 1 (fun x => w x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw

theorem hasCompactSupport_component (hc : HasCompactSupport w) (i : Fin d) :
    HasCompactSupport (fun x => w x i) :=
  hc.comp_left (g := fun v : E d => v i) rfl

theorem continuous_coordDeriv_component (hw : ContDiff ℝ 1 w) (i j : Fin d) :
    Continuous (coordDeriv (fun y => w y i) j) :=
  continuous_coordDeriv_of_contDiff (contDiff_component hw i) j

/-- The weak gradient of a `C¹` field with compact support. -/
theorem integral_component_mul_coordDeriv_eq (hw : ContDiff ℝ 1 w)
    (φ : SmoothTest d Ω) (i j : Fin d) :
    (∫ x in Ω, w x i * coordDeriv φ.val j x) =
      -∫ x in Ω, coordDeriv (fun y => w y i) j x * φ.val x := by
  have hφ : ContDiff ℝ 1 φ.val := φ.contDiff_one
  have h0 : ∀ x ∉ Ω, φ.val x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (φ.inside h))
  have h0' : ∀ x ∉ Ω, coordDeriv φ.val j x = 0 := fun x hx =>
    coordDeriv_eq_zero_of_notMem_tsupport (fun h => hx (φ.inside h)) j
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [h0' x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [h0 x hx])]
  exact integral_mul_coordDeriv_eq_neg (contDiff_component hw i) hφ φ.compact j

/-- **`C¹` fields with compact support have bounded deformation**, with
`|ε(w)|(Ω) ≤ ∫_Ω |∇w|` (Frobenius norm). -/
theorem deformationVariation_le_of_contDiff (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    deformationVariation Ω w ≤
      ∫⁻ x in Ω, ENNReal.ofReal
        (√(∑ i, ∑ j, (coordDeriv (fun y => w y i) j x) ^ 2)) := by
  refine deformationVariation_le_lintegral_grad
    ((hw.continuous.integrable_of_hasCompactSupport hc).restrict) (fun i j => ?_)
    (fun φ i j => integral_component_mul_coordDeriv_eq hw φ i j)
  refine Integrable.restrict ?_
  refine Continuous.integrable_of_hasCompactSupport (continuous_coordDeriv_component hw i j) ?_
  exact (hasCompactSupport_component hc i).fderiv_apply ℝ _

/-- The integrand of the bound is integrable. -/
theorem integrable_gradNorm (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    Integrable (fun x => √(∑ i, ∑ j, (coordDeriv (fun y => w y i) j x) ^ 2)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (continuous_coordDeriv_component hw i j).pow 2)
  · refine hc.mono' ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxt
    apply hx
    have : ∀ i j, coordDeriv (fun y => w y i) j x = 0 := fun i j =>
      coordDeriv_eq_zero_of_notMem_tsupport (fun h => hxt
        ((tsupport_comp_subset (g := fun v : E d => v i) rfl w) h)) j
    simp [this]

/-- A `C¹` field with compact support has bounded deformation. -/
theorem memBD_of_contDiff (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) : MemBD Ω w := by
  refine ⟨(hw.continuous.integrable_of_hasCompactSupport hc).restrict, ?_⟩
  refine lt_of_le_of_lt (deformationVariation_le_of_contDiff hw hc) ?_
  exact ((integrable_gradNorm hw hc).restrict (s := Ω)).lintegral_lt_top

end Field

section Algebra

variable {Ω : Set (E d)}

theorem le_deformationVariation (Φ : SymUnitTensorField d Ω) (u : E d → E d) :
    ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) ≤
      deformationVariation Ω u :=
  le_iSup (fun Φ : SymUnitTensorField d Ω =>
    ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x)) Φ

theorem deformationVariation_zero : deformationVariation Ω (fun _ : E d => (0 : E d)) = 0 := by
  refine le_antisymm (iSup_le fun Φ => ?_) bot_le
  simp

/-- The total deformation is subadditive. -/
theorem deformationVariation_add_le {u v : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hv : Integrable v (volume.restrict Ω)) :
    deformationVariation Ω (fun x => u x + v x) ≤
      deformationVariation Ω u + deformationVariation Ω v := by
  refine iSup_le fun Φ => ?_
  have hiu : Integrable (fun x => ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x)
      (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_pairing_term hu Φ i j
  have hiv : Integrable (fun x => ∑ i, ∑ j, v x i * coordDeriv (Φ.val i j) j x)
      (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_pairing_term hv Φ i j
  have h : (∫ x in Ω, ∑ i, ∑ j, (u x + v x) i * coordDeriv (Φ.val i j) j x) =
      (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) +
        ∫ x in Ω, ∑ i, ∑ j, v x i * coordDeriv (Φ.val i j) j x := by
    rw [← integral_add hiu hiv]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [add_mul, Finset.sum_add_distrib]
  rw [h]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (le_deformationVariation Φ u) (le_deformationVariation Φ v))

/-- The total deformation of a finite sum. -/
theorem deformationVariation_sum_le {ι : Type*} (s : Finset ι) {w : ι → E d → E d}
    (hw : ∀ k ∈ s, Integrable (w k) (volume.restrict Ω)) :
    deformationVariation Ω (fun x => ∑ k ∈ s, w k x) ≤ ∑ k ∈ s, deformationVariation Ω (w k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deformationVariation_zero]
  | insert a s ha ih =>
    have h1 := ih (fun k hk => hw k (Finset.mem_insert_of_mem hk))
    have h2 : Integrable (fun x => ∑ k ∈ s, w k x) (volume.restrict Ω) := by
      simpa using integrable_finsetSum s fun k hk => hw k (Finset.mem_insert_of_mem hk)
    have h3 := deformationVariation_add_le (hw a (Finset.mem_insert_self a s)) h2
    simp only [Finset.sum_insert ha]
    exact h3.trans (add_le_add_right h1 _)

/-- The BD norm of a finite sum. -/
theorem bdNorm_sum_le {ι : Type*} (s : Finset ι) {w : ι → E d → E d}
    (hw : ∀ k ∈ s, Integrable (w k) (volume.restrict Ω)) :
    bdNorm Ω (fun x => ∑ k ∈ s, w k x) ≤ ∑ k ∈ s, bdNorm Ω (w k) := by
  unfold bdNorm
  have h1 : eLpNorm (fun x => ∑ k ∈ s, w k x) 1 (volume.restrict Ω) ≤
      ∑ k ∈ s, eLpNorm (w k) 1 (volume.restrict Ω) := by
    have := eLpNorm_sum_le (μ := volume.restrict Ω) (p := 1) (s := s) (f := w) le_rfl
    simpa [Finset.sum_fn] using this
  calc _ ≤ _ := add_le_add h1 (deformationVariation_sum_le s hw)
    _ = _ := by rw [Finset.sum_add_distrib]

end Algebra

end

end AnalysisBase.BoundedVariation
