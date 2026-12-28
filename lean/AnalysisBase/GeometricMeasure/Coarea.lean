/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaCase2
import AnalysisBase.GeometricMeasure.CoareaHausdorffBound

/-!
# The coarea formula for Lipschitz maps

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.10 (pp. 134 to 139): for `f : ℝ^n → ℝ^m` Lipschitz, `n ≥ m`, and `A ⊆ ℝ^n` measurable,
`∫_A Jf dx = ∫_{ℝ^m} H^{n-m}(A ∩ f⁻¹{y}) dy`.

This file assembles the proof. Following the book, `ℝ^n` is split, up to the null set where `f` is
not differentiable (Rademacher), into `{Jf > 0}` (Case 1, `coarea_case1`) and `{Jf = 0}` (Case 2,
`coarea_case2`). The formula for a null measurable set follows from that for a measurable set with
the same measure (Lemma 3.5 gives the slice integrals).

The Remark of p. 132 (`exists_measurable_slice_bound_hausdorff`) enters Case 2 as the hypothesis
`HausdorffSliceBound`. The formula is proved under it as `coarea_formula_of_hausdorffSliceBound`,
and `coarea_formula` is that with the Remark supplied.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Module
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

section Assembly

variable {m k : ℕ} {f : 𝔼(m + k) → 𝔼 m} {K : ℝ≥0}

/-- Additivity of the slice integral over two disjoint measurable sets, in the form with `k`. -/
theorem lintegral_slice_union (hf : LipschitzWith K f) {X Y : Set 𝔼(m + k)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hd : Disjoint X Y) :
    ∫⁻ y : 𝔼 m, μHE[k] ((X ∪ Y) ∩ f ⁻¹' {y}) =
      (∫⁻ y : 𝔼 m, μHE[k] (X ∩ f ⁻¹' {y})) + ∫⁻ y : 𝔼 m, μHE[k] (Y ∩ f ⁻¹' {y}) := by
  have := lintegral_slice_iUnion (m := m) (n := m + k) (Nat.le_add_right m k) hf
    (A := fun b : Bool => cond b X Y) (fun b => by cases b <;> simpa)
    (by rw [pairwise_disjoint_on_bool] ; exact hd)
  have hu : (⋃ b : Bool, cond b X Y) = X ∪ Y := by
    ext x; simp [or_comm]
  simp only [Nat.add_sub_cancel_left, hu, tsum_bool, Bool.cond_true, Bool.cond_false] at this
  rw [this, add_comm]

/-- The coarea formula for a measurable set, assuming the Remark of p. 132. -/
theorem coarea_measurable (hR : HausdorffSliceBound) (hf : LipschitzWith K f)
    {A : Set 𝔼(m + k)} (hA : MeasurableSet A) :
    ∫⁻ x in A, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) =
      ∫⁻ y : 𝔼 m, μHE[k] (A ∩ f ⁻¹' {y}) := by
  set J : 𝔼(m + k) → ℝ := fun x => jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) with hJ
  have hJm : Measurable J := measurable_jacGE_fderiv f
  set Dd : Set 𝔼(m + k) := {x | DifferentiableAt ℝ f x} with hDd
  have hDm : MeasurableSet Dd := measurableSet_of_differentiableAt ℝ f
  have hDnull : volume Dd ᶜ = 0 := by
    have := hf.ae_differentiableAt (μ := volume)
    rwa [ae_iff] at this
  set A1 := A ∩ Dd ∩ {x | 0 < J x} with hA1
  set A2 := A ∩ Dd ∩ {x | J x = 0} with hA2
  set A0 := A ∩ Dd ᶜ with hA0
  have hA1m : MeasurableSet A1 := (hA.inter hDm).inter (measurableSet_lt measurable_const hJm)
  have hA2m : MeasurableSet A2 := (hA.inter hDm).inter (hJm (measurableSet_singleton 0))
  have hA0m : MeasurableSet A0 := hA.inter hDm.compl
  have hA0n : volume A0 = 0 := measure_mono_null inter_subset_right hDnull
  have hJnn : ∀ x, 0 ≤ J x := fun x => Real.sqrt_nonneg _
  -- the splitting `A = A1 ∪ A2 ∪ A0`
  have hsplit : A = (A1 ∪ A2) ∪ A0 := by
    ext x
    simp only [hA1, hA2, hA0, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    constructor
    · intro hx
      by_cases hd : DifferentiableAt ℝ f x
      · rcases (hJnn x).lt_or_eq with h | h
        · exact Or.inl (Or.inl ⟨⟨hx, hd⟩, h⟩)
        · exact Or.inl (Or.inr ⟨⟨hx, hd⟩, h.symm⟩)
      · exact Or.inr ⟨hx, hd⟩
    · rintro ((⟨⟨hx, -⟩, -⟩ | ⟨⟨hx, -⟩, -⟩) | ⟨hx, -⟩) <;> exact hx
  have hd12 : Disjoint A1 A2 := by
    refine disjoint_left.2 fun x hx1 hx2 => ?_
    have h1 : 0 < J x := hx1.2
    have h2 : J x = 0 := hx2.2
    exact (h1.ne' h2)
  have hd120 : Disjoint (A1 ∪ A2) A0 := by
    refine disjoint_left.2 fun x hx hx0 => ?_
    have : x ∈ Dd := by rcases hx with hx | hx <;> exact hx.1.2
    exact hx0.2 this
  have hLHS : ∫⁻ x in A, ENNReal.ofReal (J x) =
      (∫⁻ x in A1, ENNReal.ofReal (J x)) + ∫⁻ x in A2, ENNReal.ofReal (J x) := by
    conv_lhs => rw [hsplit]
    rw [lintegral_union hA0m hd120, lintegral_union hA2m hd12,
      setLIntegral_measure_zero _ _ hA0n, add_zero]
  have hRHS : ∫⁻ y : 𝔼 m, μHE[k] (A ∩ f ⁻¹' {y}) =
      (∫⁻ y : 𝔼 m, μHE[k] (A1 ∩ f ⁻¹' {y})) + ∫⁻ y : 𝔼 m, μHE[k] (A2 ∩ f ⁻¹' {y}) := by
    conv_lhs => rw [hsplit]
    rw [lintegral_slice_union hf (hA1m.union hA2m) hA0m hd120,
      lintegral_slice_union hf hA1m hA2m hd12]
    have h0 := lintegral_slice_eq_zero_of_volume_eq_zero (m := m) (n := m + k)
      (Nat.le_add_right m k) hf hA0n
    rw [Nat.add_sub_cancel_left] at h0
    rw [h0, add_zero]
  rw [hLHS, hRHS]
  congr 1
  · exact coarea_case1 hf hA1m fun x hx => ⟨hx.1.2, hx.2⟩
  · have hz : ∫⁻ x in A2, ENNReal.ofReal (J x) = 0 := by
      rw [setLIntegral_congr_fun hA2m (g := fun _ => 0) (fun x hx => by
        have : J x = 0 := hx.2
        simp [this])]
      simp
    rw [hz, coarea_case2 hR hf hA2m fun x hx => ⟨hx.1.2, hx.2⟩]

end Assembly

/-- **The coarea formula** (Evans–Gariepy, Theorem 3.10), assuming the Remark of p. 132 in the form
`HausdorffSliceBound`: the statement of the challenge `coarea_formula`. -/
theorem coarea_formula_of_hausdorffSliceBound (hR : HausdorffSliceBound) {n m : ℕ} (hmn : m ≤ n)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ x in A, ENNReal.ofReal (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)))) ∂volume =
      ∫⁻ y : 𝔼 m, μHE[n - m] (A ∩ f ⁻¹' {y}) ∂volume := by
  obtain ⟨W, hAW, hWm, hWA⟩ := hA.exists_measurable_superset_ae_eq
  rw [setLIntegral_congr hWA.symm, lintegral_slice_congr_ae hmn hf hWA.symm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  exact coarea_measurable hR hf hWm


/-- **The coarea formula** (Evans–Gariepy, Theorem 3.10, p. 134): for `f : ℝ^n → ℝ^m` Lipschitz,
`n ≥ m`, and every `ℒⁿ`-measurable `A ⊆ ℝ^n`,
`∫_A Jf dx = ∫_{ℝ^m} H^{n-m}(A ∩ f⁻¹{y}) dy`, both sides in `[0, ∞]`. -/
theorem coarea_formula {n m : ℕ} (hmn : m ≤ n)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ x in A, ENNReal.ofReal (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)))) ∂volume =
      ∫⁻ y : 𝔼 m, μHE[n - m] (A ∩ f ⁻¹' {y}) ∂volume :=
  coarea_formula_of_hausdorffSliceBound
    (fun hf A => exists_measurable_slice_bound_hausdorff hf A) hmn hf hA

end AnalysisBase.GeometricMeasure
