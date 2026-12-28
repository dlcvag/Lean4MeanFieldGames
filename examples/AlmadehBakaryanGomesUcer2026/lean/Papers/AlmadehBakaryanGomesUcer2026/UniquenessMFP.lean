/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.LinkingConverse
import Papers.AlmadehBakaryanGomesUcer2026.UniquenessAssociated

/-!
# Uniqueness for the ranking planning problem (Corollary 1.3)

This module proves Corollary 1.3 (`uniq. main prob.`, line 362) of Almadeh, Bakaryan, Gomes, and
Üçer, *Ranking Mean-Field Planning Games*, by the paper's proof (lines 661-662): it follows from
Theorem 1.2 and the Linking Lemma. The steps, one lemma each:

1. `IsClassicalMFP` is invariant under subtracting a constant from `u`
   (`uniqMFP_isClassicalMFP_sub_const`), so each value function may be normalized to vanish at
   `(0, 0)`.
2. The Linking Lemma (ii) gives a potential for each normalized pair, and Theorem 1.2 makes the
   two potentials agree on `Ω̄`.
3. `m = φ_x` and `u = reconstructU φ` depend only on `φ` on `Ω̄`
   (`uniqMFP_partialX_congr`, `uniqMFP_partialT_congr`, `uniqMFP_reconstructU_congr`), so
   the densities agree and the value functions differ by `u₁ (0, 0) - u₂ (0, 0)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace RankingMFPChallenge

/-- `f_x` on `Ω̄` depends only on the values of `f` on `Ω̄`. -/
theorem uniqMFP_partialX_congr (T : ℝ) {f g : SpaceTime → ℝ} (hfg : EqOn f g (closedRect T))
    {z : SpaceTime} (hz : z ∈ closedRect T) : partialX T f z = partialX T g z := by
  unfold partialX
  rw [fderivWithin_congr hfg (hfg hz)]

/-- `f_t` on `Ω̄` depends only on the values of `f` on `Ω̄`. -/
theorem uniqMFP_partialT_congr (T : ℝ) {f g : SpaceTime → ℝ} (hfg : EqOn f g (closedRect T))
    {z : SpaceTime} (hz : z ∈ closedRect T) : partialT T f z = partialT T g z := by
  unfold partialT
  rw [fderivWithin_congr hfg (hfg hz)]

/-- Subtracting a constant from `u` does not change `u_x`. -/
theorem uniqMFP_partialX_sub_const (T : ℝ) (u : SpaceTime → ℝ) (c : ℝ) (z : SpaceTime) :
    partialX T (fun w => u w - c) z = partialX T u z := by
  unfold partialX
  rw [fderivWithin_sub_const]

/-- Subtracting a constant from `u` does not change `u_t`. -/
theorem uniqMFP_partialT_sub_const (T : ℝ) (u : SpaceTime → ℝ) (c : ℝ) (z : SpaceTime) :
    partialT T (fun w => u w - c) z = partialT T u z := by
  unfold partialT
  rw [fderivWithin_sub_const]

/-- Step 1 of the proof of Corollary 1.3 (line 661): if `(u, m)` is a classical solution of the
ranking problem, so is `(u - c, m)`, for every constant `c`. -/
theorem uniqMFP_isClassicalMFP_sub_const {T : ℝ} {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ}
    {u m : SpaceTime → ℝ} (h : IsClassicalMFP T H DpH m₀ mT u m) (c : ℝ) :
    IsClassicalMFP T H DpH m₀ mT (fun w => u w - c) m where
  contDiffOn_u := h.contDiffOn_u.sub contDiffOn_const
  contDiffOn_m := h.contDiffOn_m
  nonneg := h.nonneg
  hamilton_jacobi := fun z hz => by
    simp only [uniqMFP_partialX_sub_const, uniqMFP_partialT_sub_const]
    exact h.hamilton_jacobi z hz
  transport := fun z hz => by
    simp only [uniqMFP_partialX_sub_const]
    exact h.transport z hz
  initial := h.initial
  terminal := h.terminal
  zero_flux := fun t ht => by
    simp only [uniqMFP_partialX_sub_const]
    exact h.zero_flux t ht

/-- The reconstructed value function depends only on the potential on `Ω̄`. -/
theorem uniqMFP_reconstructU_congr {T : ℝ} (H : ℝ → ℝ → ℝ) {f g : SpaceTime → ℝ}
    (hfg : EqOn f g (closedRect T)) {z : SpaceTime} (hz : z ∈ closedRect T) :
    reconstructU T H f z = reconstructU T H g z := by
  obtain ⟨⟨ht0, htT⟩, ⟨hx0, hx1⟩⟩ := hz
  have hFj : ∀ y ∈ uIcc (0 : ℝ) z.2, FjAlong T H f (z.1, y) = FjAlong T H g (z.1, y) := by
    intro y hy
    rw [uIcc_of_le hx0] at hy
    have hm : (z.1, y) ∈ closedRect T := ⟨⟨ht0, htT⟩, hy.1, hy.2.trans hx1⟩
    unfold FjAlong
    rw [uniqMFP_partialT_congr T hfg hm, uniqMFP_partialX_congr T hfg hm]
  have hFm : ∀ s ∈ uIcc (0 : ℝ) z.1, FmAlong T H f (s, 0) = FmAlong T H g (s, 0) := by
    intro s hs
    rw [uIcc_of_le ht0] at hs
    have hm : (s, 0) ∈ closedRect T := ⟨⟨hs.1, hs.2.trans htT⟩, le_rfl, zero_le_one⟩
    unfold FmAlong
    rw [uniqMFP_partialT_congr T hfg hm, uniqMFP_partialX_congr T hfg hm]
  unfold reconstructU
  rw [intervalIntegral.integral_congr hFj, intervalIntegral.integral_congr hFm]

/-- Paper Corollary 1.3 (`uniq. main prob.`, line 362): under Assumptions 1 and 2, two classical
solutions of the ranking problem with positive densities have the same density, and their
value functions differ by a constant. Proved from Theorem 1.2 and the Linking Lemma, as in the
paper (lines 661-662). -/
theorem Theorems.uniqueness_mfp (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (u₁ m₁ u₂ m₂ : SpaceTime → ℝ)
    (h₁ : IsClassicalMFP T H DpH m₀ mT u₁ m₁) (h₂ : IsClassicalMFP T H DpH m₀ mT u₂ m₂)
    (hpos₁ : ∀ z ∈ closedRect T, 0 < m₁ z) (hpos₂ : ∀ z ∈ closedRect T, 0 < m₂ z) :
    EqOn m₁ m₂ (closedRect T) ∧ ∃ c : ℝ, ∀ z ∈ closedRect T, u₁ z = u₂ z + c := by
  obtain ⟨φ₁, hφ₁, hm₁, hu₁⟩ := Theorems.linking_mfp_to_potential T hT H DpH m₀ mT hH hdata
    (fun w => u₁ w - u₁ (0, 0)) m₁ (uniqMFP_isClassicalMFP_sub_const h₁ _) hpos₁ (by simp)
  obtain ⟨φ₂, hφ₂, hm₂, hu₂⟩ := Theorems.linking_mfp_to_potential T hT H DpH m₀ mT hH hdata
    (fun w => u₂ w - u₂ (0, 0)) m₂ (uniqMFP_isClassicalMFP_sub_const h₂ _) hpos₂ (by simp)
  have hφ : EqOn φ₁ φ₂ (closedRect T) :=
    Theorems.uniqueness_associated T hT H DpH m₀ mT hH hdata φ₁ φ₂ hφ₁ hφ₂
  refine ⟨fun z hz => ?_, u₁ (0, 0) - u₂ (0, 0), fun z hz => ?_⟩
  · rw [hm₁ z hz, hm₂ z hz]
    exact uniqMFP_partialX_congr T hφ hz
  · have h1 := hu₁ z hz
    have h2 := hu₂ z hz
    rw [uniqMFP_reconstructU_congr H hφ hz] at h1
    linarith

end RankingMFPChallenge
end
