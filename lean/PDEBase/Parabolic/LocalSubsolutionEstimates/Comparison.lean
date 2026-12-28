/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.SecondOrderTest
import PDEBase.Parabolic.LocalSubsolutionEstimates.Basic

/-!
# A comparison principle on a parabolic cylinder over a ball

A function `Z` that is continuous on `[T₁, T₂] × closedBall 0 ρ`, differentiable in time and `C²` in
space in the interior, with `∂ₜ Z - Δ Z ≥ 0` there, and nonnegative on the parabolic boundary, is
nonnegative.  No continuity of the derivatives is assumed.

## Main declarations

* `PDEBase.Parabolic.LocalSubsolutionEstimates.laplacian_nonneg_of_isLocalMin`: the Laplacian is
  nonnegative at a local minimum of a `C²` function.
* `PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_comparison`: the comparison principle.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Gradient Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- At a local minimum of a function that is `C²` at the point, the Laplacian is nonnegative. -/
lemma laplacian_nonneg_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f y) (hmin : IsLocalMin f y) :
    0 ≤ Laplacian.laplacian f y := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hneg : ContDiffAt ℝ 2 (fun z ↦ -f z) y := hf.neg
  have hmax : IsLocalMax (fun z ↦ -f z) y := hmin.neg
  rw [laplacian_eq_sum_fderiv_fderiv hfd]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := PDEBase.hessian_apply_self_nonpos_of_isLocalMax hneg hmax (EuclideanSpace.single i 1)
  have h1 : fderiv ℝ (fun z ↦ -f z) = fun z ↦ -fderiv ℝ f z := by
    ext z : 1
    exact fderiv_fun_neg
  rw [h1] at h
  have h2 : fderiv ℝ (fun z ↦ -fderiv ℝ f z) y = -fderiv ℝ (fderiv ℝ f) y := fderiv_fun_neg
  rw [h2] at h
  simpa using h

/-- **Comparison principle on a cylinder over a ball.** If `Z` is continuous on
`[T₁, T₂] × closedBall 0 ρ`, differentiable in time and `C²` in space in the interior with
`∂ₜ Z - Δ Z ≥ 0`, and nonnegative on the parabolic boundary (the bottom and the lateral side),
then `Z ≥ 0`. -/
theorem parabolic_comparison {n : ℕ} {ρ T₁ T₂ : ℝ} (hρ : 0 < ρ) (hT : T₁ < T₂)
    {Z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry Z)
      (Icc T₁ T₂ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ))
    (hreg : ∀ t ∈ Ioo T₁ T₂, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      DifferentiableAt ℝ (fun σ ↦ Z σ y) t ∧ ContDiffAt ℝ 2 (Z t) y ∧
        0 ≤ deriv (fun σ ↦ Z σ y) t - Laplacian.laplacian (Z t) y)
    (hinit : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, 0 ≤ Z T₁ y)
    (hlat : ∀ t ∈ Icc T₁ T₂, ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ = ρ → 0 ≤ Z t y) :
    ∀ t ∈ Icc T₁ T₂, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, 0 ≤ Z t y := by
  have key : ∀ T' ∈ Ioo T₁ T₂, ∀ ε > 0, ∀ p ∈ Icc T₁ T' ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, 0 ≤ Z p.1 p.2 + ε * (p.1 - T₁) := by
    intro T' hT' ε hε
    set K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc T₁ T' ×ˢ closedBall 0 ρ with hK
    have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hKsub : K ⊆ Icc T₁ T₂ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ :=
      prod_mono (Icc_subset_Icc_right hT'.2.le) subset_rfl
    have hZc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Z p.1 p.2 + ε * (p.1 - T₁)) K :=
      (hcont.mono hKsub).add (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))
    have hKne : K.Nonempty := ⟨(T₁, 0), ⟨le_rfl, hT'.1.le⟩, mem_closedBall_self hρ.le⟩
    obtain ⟨p, hpK, hpmin⟩ := hKc.exists_isMinOn hKne hZc
    intro q hq
    by_contra hneg
    push_neg at hneg
    have hp_neg : Z p.1 p.2 + ε * (p.1 - T₁) < 0 :=
      lt_of_le_of_lt (isMinOn_iff.mp hpmin q hq) hneg
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hpK
    have hpt : T₁ < p.1 := by
      rcases hp1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 := hinit p.2 hp3
        rw [← h] at hp_neg
        simp at hp_neg
        linarith
    have hyρ : ‖p.2‖ < ρ := by
      have h := mem_closedBall_zero_iff.mp hp3
      rcases h.lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 := hlat p.1 ⟨hp1, hp2.trans hT'.2.le⟩ p.2 h
        nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hp1)]
    have hp_open : p.1 ∈ Ioo T₁ T₂ := ⟨hpt, hp2.trans_lt hT'.2⟩
    have hyball : p.2 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
      simpa using hyρ
    obtain ⟨hdiff, hcd, hpde⟩ := hreg p.1 hp_open p.2 hyball
    have hmin_sp : IsLocalMin (Z p.1) p.2 := by
      filter_upwards [isOpen_ball.mem_nhds hyball] with y hy
      have hyK : (p.1, y) ∈ K := ⟨⟨hp1, hp2⟩, ball_subset_closedBall hy⟩
      have h := isMinOn_iff.mp hpmin _ hyK
      simp only at h
      linarith
    have hlap : 0 ≤ Laplacian.laplacian (Z p.1) p.2 := laplacian_nonneg_of_isLocalMin hcd hmin_sp
    have hψ : HasDerivAt (fun s ↦ Z s p.2 + ε * (s - T₁))
        (deriv (fun σ ↦ Z σ p.2) p.1 + ε * 1) p.1 :=
      hdiff.hasDerivAt.add (((hasDerivAt_id' p.1).sub_const T₁).const_mul ε)
    have hψle : deriv (fun σ ↦ Z σ p.2) p.1 + ε * 1 ≤ 0 := by
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hψ).mono_left
        (nhdsWithin_mono p.1 (fun y hy ↦ ne_of_lt (mem_Iio.mp hy)) :
          𝓝[<] p.1 ≤ 𝓝[≠] p.1)
      refine le_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsLT hpt] with y hy
      have hyK : (y, p.2) ∈ K := ⟨⟨hy.1.le, hy.2.le.trans hp2⟩, hp3⟩
      have h := isMinOn_iff.mp hpmin _ hyK
      simp only at h
      rw [slope_def_field]
      have hneg : y - p.1 < 0 := sub_neg.mpr hy.2
      exact div_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
    linarith
  intro t ht y hy
  rcases ht.1.lt_or_eq with ht1 | ht1
  · rcases ht.2.lt_or_eq with ht2 | ht2
    · by_contra hneg
      push_neg at hneg
      have hpos : 0 < t - T₁ := sub_pos.mpr ht1
      have h := key t ⟨ht1, ht2⟩ (-Z t y / (2 * (t - T₁))) (by
        have : 0 < -Z t y := by linarith
        positivity) (t, y) ⟨⟨ht.1, le_rfl⟩, hy⟩
      simp only at h
      have : -Z t y / (2 * (t - T₁)) * (t - T₁) = -Z t y / 2 := by field_simp
      rw [this] at h
      linarith
    · have hcw : ContinuousWithinAt (fun s ↦ Z s y) (Icc T₁ T₂) T₂ :=
        (hcont (T₂, y) ⟨⟨hT.le, le_rfl⟩, hy⟩).comp (f := fun s ↦ (s, y))
          (continuousWithinAt_id.prodMk continuousWithinAt_const) (fun s hs ↦ ⟨hs, hy⟩)
      have hcl : T₂ ∈ closure (Ioo T₁ T₂) := by
        rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩
      have := ContinuousWithinAt.closure_le (f := fun _ : ℝ ↦ (0 : ℝ)) (g := fun s ↦ Z s y)
        hcl continuousWithinAt_const (hcw.mono Ioo_subset_Icc_self) (fun s hs ↦ by
          by_contra hneg
          push_neg at hneg
          have hpos : 0 < s - T₁ := sub_pos.mpr hs.1
          have h := key s hs (-Z s y / (2 * (s - T₁))) (by
            have : 0 < -Z s y := by linarith
            positivity) (s, y) ⟨⟨hs.1.le, le_rfl⟩, hy⟩
          simp only at h
          have h2 : -Z s y / (2 * (s - T₁)) * (s - T₁) = -Z s y / 2 := by field_simp
          rw [h2] at h
          linarith)
      rw [ht2]
      exact this
  · rw [← ht1]
    exact hinit y hy

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
