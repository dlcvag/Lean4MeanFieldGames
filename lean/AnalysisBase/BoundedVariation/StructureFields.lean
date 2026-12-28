/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Compactly supported fields on an open set and on its ambient space

For an open set `U ⊆ ℝᵈ`, the continuous fields with compact support in `U` are the elements of
`C_c(↥U, ℝᵈ)` (restriction) and the continuous fields `φ : ℝᵈ → ℝᵈ` with compact support and
`tsupport φ ⊆ U` (extension by zero). This file proves the two maps are inverse to each other,
which is how Theorem 5.1 of Evans–Gariepy (printed p. 195), stated on `ℝⁿ`, is read on the locally
compact space `↥U`, where the Riesz theorem applies.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal CompactlySupported

namespace AnalysisBase.BoundedVariation

section Fields

variable {d : ℕ} {U : Set (E d)}

/-- The restriction to `↥U` of a continuous field with compact support inside `U`. -/
noncomputable def restrictCc (φ : E d → E d) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) : C_c(↥U, E d) where
  toFun x := φ x.1
  continuous_toFun := hc.comp continuous_subtype_val
  hasCompactSupport' := by
    refine HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport φ) ?_ (fun x hx => ?_)
    · rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 hs]
      exact hk
    · exact image_eq_zero_of_notMem_tsupport hx

@[simp] theorem restrictCc_apply (φ : E d → E d) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (x : ↥U) : restrictCc φ hc hk hs x = φ x.1 := rfl

/-- The extension by zero to `ℝᵈ` of a compactly supported field on `↥U`. -/
noncomputable def extZero (g : C_c(↥U, E d)) : E d → E d :=
  Function.extend Subtype.val (fun x : ↥U => g x) 0

theorem extZero_of_mem (g : C_c(↥U, E d)) {x : E d} (hx : x ∈ U) :
    extZero g x = g ⟨x, hx⟩ := by
  unfold extZero
  exact Subtype.val_injective.extend_apply (fun x : ↥U => g x) 0 ⟨x, hx⟩

theorem extZero_of_notMem (g : C_c(↥U, E d)) {x : E d} (hx : x ∉ U) : extZero g x = 0 := by
  unfold extZero
  rw [Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2)]
  rfl

theorem hasCompactSupport_extZero (g : C_c(↥U, E d)) : HasCompactSupport (extZero g) :=
  g.hasCompactSupport.extend_zero continuous_subtype_val

theorem tsupport_extZero_subset (g : C_c(↥U, E d)) : tsupport (extZero g) ⊆ U := by
  refine (g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans ?_
  exact Subtype.coe_image_subset _ _

theorem continuous_extZero (hU : IsOpen U) (g : C_c(↥U, E d)) : Continuous (extZero g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have hemb : Topology.IsOpenEmbedding (Subtype.val : ↥U → E d) := hU.isOpenEmbedding_subtypeVal
    have : ContinuousAt (extZero g) (⟨x, hx⟩ : ↥U).1 := by
      rw [← hemb.continuousAt_iff]
      have : (extZero g ∘ Subtype.val) = fun a : ↥U => g a := by
        funext a; exact extZero_of_mem g a.2
      rw [this]
      exact g.continuous.continuousAt
    exact this
  · have hxK : x ∉ Subtype.val '' tsupport (g : ↥U → E d) := by
      rintro ⟨a, -, rfl⟩; exact hx a.2
    have hKc : IsClosed (Subtype.val '' tsupport (g : ↥U → E d)) :=
      (g.hasCompactSupport.isCompact.image continuous_subtype_val).isClosed
    have hev : (fun _ : E d => (0 : E d)) =ᶠ[nhds x] extZero g := by
      filter_upwards [hKc.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hyU : y ∈ U
      · rw [extZero_of_mem g hyU]
        exact (image_eq_zero_of_notMem_tsupport (fun h => hy ⟨_, h, rfl⟩)).symm
      · exact (extZero_of_notMem g hyU).symm
    exact continuousAt_const.congr hev

theorem extZero_restrictCc (φ : E d → E d) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) : extZero (restrictCc φ hc hk hs) = φ := by
  funext x
  by_cases hx : x ∈ U
  · rw [extZero_of_mem _ hx]; rfl
  · rw [extZero_of_notMem _ hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))).symm

theorem restrictCc_extZero (hU : IsOpen U) (g : C_c(↥U, E d)) :
    restrictCc (extZero g) (continuous_extZero hU g) (hasCompactSupport_extZero g)
      (tsupport_extZero_subset g) = g := by
  apply DFunLike.ext
  intro x
  rw [restrictCc_apply]
  exact extZero_of_mem g x.2

theorem tsupport_comp_val_subset {f : E d → E d} :
    tsupport (fun x : ↥U => f x.1) ⊆ Subtype.val ⁻¹' tsupport f :=
  closure_minimal (fun x hx => subset_tsupport f hx) (isClosed_tsupport f |>.preimage
    continuous_subtype_val)

theorem norm_extZero_le (g : C_c(↥U, E d)) {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, ‖g x‖ ≤ M) (x : E d) :
    ‖extZero g x‖ ≤ M := by
  by_cases hx : x ∈ U
  · rw [extZero_of_mem g hx]; exact h _
  · rw [extZero_of_notMem g hx, norm_zero]; exact hM

end Fields

end AnalysisBase.BoundedVariation
