/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationStrip
import AnalysisBase.BoundedVariation.DeformationStripChart

/-! # Uniform smallness of bounded deformation fields near the boundary

Step 4 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, last part.

* `strip_norm_le`: in one chart, `∫_{B(x₀, r/4) ∩ {0 < h < δ}} |u| ≤ C (n+1) (δ/(κ s) ‖u‖₁ +
  2 s |ε(u)|(Ω))`, summing `strip_direction_le` over the directions.
* `bd_boundary_strip`: for a bounded open set with Lipschitz boundary and `ε > 0` there is `η > 0`
  with `∫_{Ω ∩ {dist(·, ∂Ω) < η}} |u| ≤ ε ‖u‖_{BD}` for every `u ∈ BD(Ω)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- **The strip estimate in one chart.** -/
theorem strip_norm_le {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hV : deformationVariation Ω u < ⊤)
    {h : E d → ℝ} (hh : Continuous h) {x₀ : E d} {r : ℝ}
    (hchart : ∀ y ∈ ball x₀ r, (y ∈ Ω ↔ 0 < h y))
    {ι : Type} [Fintype ι] {ξ : ι → E d} (hξ : ∀ o, ‖ξ o‖ = 1) {κ : ℝ} (hκ : 0 < κ)
    (hdir : ∀ o, ∀ y : E d, ∀ s : ℝ, 0 ≤ s → h y + κ * s ≤ h (y + s • ξ o))
    {C : ℝ} (hC : 0 ≤ C) (hspan : ∀ v, ‖v‖ ≤ C * ∑ o, |⟪ξ o, v⟫|)
    {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hsr : 4 * s ≤ r) :
    ∫ x in ball x₀ (r / 4) ∩ {y | 0 < h y ∧ h y < δ}, ‖u x‖ ≤
      C * Fintype.card ι * (δ / (κ * s) * (∫ x in Ω, ‖u x‖) +
        2 * s * (deformationVariation Ω u).toReal) := by
  set A : Set (E d) := ball x₀ (r / 4) ∩ {y | 0 < h y ∧ h y < δ} with hA
  have hAo : IsOpen A := isOpen_ball.inter
    ((isOpen_lt continuous_const hh).inter (isOpen_lt hh continuous_const))
  have hAΩ : A ⊆ Ω := fun y hy => (hchart y (ball_subset_ball (by linarith) hy.1)).2 hy.2.1
  have huA : Integrable u (volume.restrict A) := hu.mono_measure (Measure.restrict_mono hAΩ le_rfl)
  set B : ℝ := δ / (κ * s) * (∫ x in Ω, ‖u x‖) + 2 * s * (deformationVariation Ω u).toReal
  have hi : ∀ o, Integrable (fun x => |⟪ξ o, u x⟫|) (volume.restrict A) := fun o =>
    ((innerSL ℝ (ξ o)).integrable_comp huA).abs
  calc ∫ x in A, ‖u x‖ ≤ ∫ x in A, C * ∑ o, |⟪ξ o, u x⟫| :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
          ((integrable_finsetSum _ fun o _ => hi o).const_mul C) (ae_of_all _ fun x => hspan _)
    _ = C * ∑ o, ∫ x in A, |⟪ξ o, u x⟫| := by
        rw [integral_const_mul, integral_finsetSum _ fun o _ => hi o]
    _ ≤ C * ∑ _o : ι, B := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ =>
        strip_direction_le hΩ hu hV hh hchart (hξ o) hκ (hdir o) hδ hs hsr) hC
    _ = C * Fintype.card ι * B := by simp [mul_assoc]

/-- **The strip estimate in one chart, with `s = √δ`.** -/
theorem strip_norm_le_sqrt {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hV : deformationVariation Ω u < ⊤)
    {h : E d → ℝ} (hh : Continuous h) {x₀ : E d} {r : ℝ}
    (hchart : ∀ y ∈ ball x₀ r, (y ∈ Ω ↔ 0 < h y))
    {ι : Type} [Fintype ι] {ξ : ι → E d} (hξ : ∀ o, ‖ξ o‖ = 1) {κ : ℝ} (hκ : 0 < κ)
    (hdir : ∀ o, ∀ y : E d, ∀ s : ℝ, 0 ≤ s → h y + κ * s ≤ h (y + s • ξ o))
    {C : ℝ} (hC : 0 ≤ C) (hspan : ∀ v, ‖v‖ ≤ C * ∑ o, |⟪ξ o, v⟫|)
    {δ : ℝ} (hδ : 0 < δ) (hsr : 4 * Real.sqrt δ ≤ r) :
    ∫ x in ball x₀ (r / 4) ∩ {y | 0 < h y ∧ h y < δ}, ‖u x‖ ≤
      C * Fintype.card ι * (1 / κ + 2) * Real.sqrt δ *
        ((∫ x in Ω, ‖u x‖) + (deformationVariation Ω u).toReal) := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have := strip_norm_le hΩ hu hV hh hchart hξ hκ hdir hC hspan hδ hs hsr
  refine this.trans ?_
  set L : ℝ := ∫ x in Ω, ‖u x‖
  set V : ℝ := (deformationVariation Ω u).toReal
  have hL : 0 ≤ L := integral_nonneg fun x => norm_nonneg _
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
  have e : δ / (κ * Real.sqrt δ) = Real.sqrt δ / κ := by
    rw [div_eq_div_iff (by positivity) hκ.ne']
    linear_combination (-κ) * hsq
  rw [e]
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have key : Real.sqrt δ / κ * L + 2 * Real.sqrt δ * V ≤ (1 / κ + 2) * Real.sqrt δ * (L + V) := by
    have h1 : Real.sqrt δ / κ * L = (1 / κ) * Real.sqrt δ * L := by ring
    rw [h1]
    have h2 : 0 ≤ (1 / κ) * Real.sqrt δ * V := by positivity
    have h3 : 0 ≤ 2 * Real.sqrt δ * L := by positivity
    nlinarith
  calc C * Fintype.card ι * (Real.sqrt δ / κ * L + 2 * Real.sqrt δ * V)
      ≤ C * Fintype.card ι * ((1 / κ + 2) * Real.sqrt δ * (L + V)) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg hC hcard)
    _ = C * Fintype.card ι * (1 / κ + 2) * Real.sqrt δ * (L + V) := by ring

/-- A nonnegative integrand over a set covered by finitely many measurable sets. -/
theorem setIntegral_le_sum_of_subset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {S : Set α} (hS : MeasurableSet S) (t : Finset ι)
    {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) (hSA : S ⊆ ⋃ i ∈ t, A i)
    (hfi : ∀ i ∈ t, IntegrableOn f (A i) μ) :
    ∫ x in S, f x ∂μ ≤ ∑ i ∈ t, ∫ x in A i, f x ∂μ := by
  classical
  have hsum : Integrable (fun x => ∑ i ∈ t, (A i).indicator f x) μ :=
    integrable_finsetSum _ fun i hi => (integrable_indicator_iff (hA i)).2 (hfi i hi)
  rw [← integral_indicator hS]
  calc ∫ x, S.indicator f x ∂μ ≤ ∫ x, ∑ i ∈ t, (A i).indicator f x ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => Set.indicator_nonneg
          (fun y _ => hf y) x) hsum (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ S
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hSA hx)
          rw [Set.indicator_of_mem hx]
          calc f x = (A i).indicator f x := (Set.indicator_of_mem hxi f).symm
            _ ≤ ∑ j ∈ t, (A j).indicator f x := Finset.single_le_sum
                (f := fun j => (A j).indicator f x) (fun j _ => Set.indicator_nonneg
                  (fun y _ => hf y) x) hi
        · rw [Set.indicator_of_notMem hx]
          exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun y _ => hf y) x
    _ = ∑ i ∈ t, ∫ x in A i, f x ∂μ := by
        rw [integral_finsetSum _ fun i hi => (integrable_indicator_iff (hA i)).2 (hfi i hi)]
        exact Finset.sum_congr rfl fun i _ => integral_indicator (hA i)

end AnalysisBase.BoundedVariation
