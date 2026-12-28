/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Affine constraints and their conjugates

The subspace-annihilator formula is Brezis, §1.4, Example 2, p. 14, combined with the
translation and affine-perturbation identities of Ekeland–Temam, I §4, p. 17. The closedness
result uses continuity of the affine functional. These are the abstract ingredients for
Gomes–Ricciardi (2026), `final_version.tex`, lines 1132–1146 and 1211–1254.
-/

open Set
open scoped Classical

namespace AnalysisBase.Convex

/-- The conjugate of an affine functional restricted to an affine subspace. -/
theorem affine_constraint_conjugate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (x₀ : E)
    (ℓ p : StrongDual ℝ E) (c : ℝ) :
    AnalysisBase.Convex.conjugate
      (fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤) p =
      if ∀ v ∈ S, p v = ℓ v then (((p - ℓ) x₀ - c : ℝ) : EReal) else ⊤ := by
  classical
  unfold conjugate
  by_cases h : ∀ v ∈ S, p v = ℓ v
  · rw [ite_eq_left h]
    apply le_antisymm
    · apply iSup_le
      intro x
      by_cases hx : x - x₀ ∈ S
      · have heq := h (x - x₀) hx
        simp only [map_sub] at heq
        dsimp only
        rw [ite_eq_left hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        simp only [sub_apply]
        linarith
      · simp [hx, EReal.sub_top]
    · simpa only [sub_self, S.zero_mem, ite_true, ← EReal.coe_sub,
        sub_apply, sub_add_eq_sub_sub] using
        (le_iSup (fun x : E => (p x : EReal) -
          (if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤)) x₀)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨v, hv, hne⟩ := h
    apply (EReal.eq_top_iff_forall_lt _).2
    intro y
    let t := (y + 1 - (p x₀ - ℓ x₀ - c)) / (p v - ℓ v)
    have ht : t * (p v - ℓ v) = y + 1 - (p x₀ - ℓ x₀ - c) :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    have hx : x₀ + t • v - x₀ ∈ S := by
      simpa using S.smul_mem t hv
    have heq : p (x₀ + t • v) - (ℓ (x₀ + t • v) + c) = y + 1 := by
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [ht]
    apply lt_of_lt_of_le (b := ((y + 1 : ℝ) : EReal))
    · exact EReal.coe_lt_coe_iff.mpr (by linarith)
    · have hle := le_iSup (fun x : E => (p x : EReal) -
          (if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤)) (x₀ + t • v)
      simpa only [ite_eq_left hx, ← EReal.coe_sub, heq] using hle

/-- A closed affine constraint with a continuous affine cost is proper, closed, and convex. -/
theorem affine_constraint_proper_closed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    (x₀ : E) (ℓ : StrongDual ℝ E) (c : ℝ) :
    let f : E → EReal :=
      fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤
    AnalysisBase.Convex.IsProper f ∧ LowerSemicontinuous f ∧
      ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal) := by
  classical
  let f : E → EReal :=
    fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤
  change IsProper f ∧ LowerSemicontinuous f ∧ _
  have hdom : {x | f x < ⊤} = {x | x - x₀ ∈ S} := by
    ext x
    by_cases hx : x - x₀ ∈ S <;>
      simp only [mem_ofPred_eq, f, hx, ite_true, ite_false, EReal.coe_lt_top,
        lt_self_iff_false]
  have hclosed : IsClosed {x : E | x - x₀ ∈ S} :=
    hS.preimage (continuous_id.sub continuous_const)
  have hconv : Convex ℝ {x : E | x - x₀ ∈ S} := by
    intro x hx y hy a b ha hb hab
    change a • x + b • y - x₀ ∈ S
    have heq : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
      rw [smul_sub, smul_sub]
      rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [heq]
    exact S.add_mem (S.smul_mem a hx) (S.smul_mem b hy)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, x₀, ?_⟩
    · intro x
      dsimp [f]
      split_ifs <;> simp
    · simp [f]
  · apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro t
    by_cases ht : t = ⊤
    · simp [ht]
    · have heq : f ⁻¹' Iic t = {x | x - x₀ ∈ S} ∩
          (fun x => ((ℓ x + c : ℝ) : EReal)) ⁻¹' Iic t := by
        ext x
        by_cases hx : x - x₀ ∈ S <;> simp [f, hx, ht]
      rw [heq]
      exact hclosed.inter (isClosed_Iic.preimage
        (continuous_coe_real_ereal.comp (ℓ.continuous.add continuous_const)))
  · rw [hdom]
    apply ((ℓ.toLinearMap.convexOn hconv).add_const c).congr
    intro x hx
    change x - x₀ ∈ S at hx
    change ℓ x + c = (if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤).toReal
    rw [ite_eq_left hx, EReal.toReal_coe]

end AnalysisBase.Convex
