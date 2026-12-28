/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.CauchyLipschitz

/-!
# Trajectories of a Controlled ODE

This file formalizes Lemma 2.2 (`chapter2-HJ.tex`, lines 76–86; proof at lines 91–106) from
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in the setting of Section 2.1
(`chapter2-HJ.tex`, lines 44–72).

## Main results

* `intervalIntegrable_controlled_rhs`: under the Section 2.1 assumptions (`V` compact metric space,
  `b` continuous and bounded, `v` measurable, `y` continuous on `[0, ∞)`), `τ ↦ b (y τ) (v τ)` is
  `IntervalIntegrable` on `[0, t]` for every `t ≥ 0`.
* `controlledODE_lipschitz_time`: Lemma 2.2(a), trajectories are `C`-Lipschitz in time on `[0, ∞)`.
* `controlledODE_gronwall_initial`: Lemma 2.2(b), two trajectories with the same control satisfy
  `‖yx t - yz t‖ ≤ exp (C * t) * ‖x - z‖` for all `t ≥ 0`.
* `controlledODE_unique`: uniqueness corollary of Lemma 2.2(b).
-/

open MeasureTheory Set
open scoped Topology

namespace PDEBase.Control

/-- Under Tran's Section 2.1 assumptions (`chapter2-HJ.tex`, lines 51–64), if `V` is a compact
metric space with Borel σ-algebra, `b` is continuous and bounded by `C`, `v : ℝ → V` is measurable,
and `y` is continuous on `[0, ∞)`, then `τ ↦ b (y τ) (v τ)` is `IntervalIntegrable` on `[0, t]`
for every `t ≥ 0`. -/
theorem intervalIntegrable_controlled_rhs {n : ℕ} {V : Type*}
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    {v : ℝ → V} (hv : Measurable v)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy_cont : ContinuousOn y (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => b (y τ) (v τ)) MeasureTheory.volume 0 t := by
  refine ⟨?_, ?_⟩
  · have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := fun τ hτ => le_of_lt hτ.1
    have hy_aem : AEMeasurable y (MeasureTheory.volume.restrict (Set.Ioc 0 t)) :=
      ((hy_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc).aemeasurable
    have hv_aem : AEMeasurable v (MeasureTheory.volume.restrict (Set.Ioc 0 t)) :=
      hv.aemeasurable
    have hcomp_asm : AEStronglyMeasurable (fun τ => b (y τ) (v τ))
        (MeasureTheory.volume.restrict (Set.Ioc 0 t)) :=
      (hb_cont.measurable.comp_aemeasurable (hy_aem.prodMk hv_aem)).aestronglyMeasurable
    have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) t)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    exact Integrable.of_bound hcomp_asm C
      (Filter.Eventually.of_forall fun τ => hb_bound (y τ) (v τ))
  · rw [Set.Ioc_eq_empty (not_lt.mpr ht)]
    exact integrableOn_empty

/-- **Lemma 2.2(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 76–79; proof at line 92):
For any trajectory `y` satisfying `y t = x + ∫ τ in 0..t, b (y τ) (v τ)` on `[0, ∞)` with
`‖b z a‖ ≤ C`, we have `‖y t - y s‖ ≤ C * |t - s|` for all `t, s ≥ 0`. -/
theorem controlledODE_lipschitz_time {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    {v : ℝ → V} {x : EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => b (y τ) (v τ)) MeasureTheory.volume 0 t)
    (hy_eq : ∀ t, 0 ≤ t → y t = x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖y t - y s‖ ≤ C * |t - s| := by
  have hsub : y t - y s = ∫ τ in s..t, b (y τ) (v τ) := by
    rw [hy_eq t ht, hy_eq s hs, add_sub_add_left_eq_sub]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hy_int s hs) ((hy_int s hs).symm.trans (hy_int t ht))
    exact (eq_sub_of_add_eq' hadj).symm
  rw [hsub]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => hb_bound (y τ) (v τ)

/-- **Lemma 2.2(b)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 80–86; proof at lines 95–106):
For any two trajectories `yx`, `yz` with the same control `v` starting at `x`, `z` respectively,
where `b` is bounded by `C ≥ 0` and `C`-Lipschitz in space, we have
`‖yx t - yz t‖ ≤ Real.exp (C * t) * ‖x - z‖` for all `t ≥ 0`. -/
theorem controlledODE_gronwall_initial {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C)
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    {v : ℝ → V} {x z : EuclideanSpace ℝ (Fin n)}
    {yx yz : ℝ → EuclideanSpace ℝ (Fin n)}
    (hyx_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => b (yx τ) (v τ)) MeasureTheory.volume 0 t)
    (hyz_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => b (yz τ) (v τ)) MeasureTheory.volume 0 t)
    (hyx_eq : ∀ t, 0 ≤ t → yx t = x + ∫ τ in (0 : ℝ)..t, b (yx τ) (v τ))
    (hyz_eq : ∀ t, 0 ≤ t → yz t = z + ∫ τ in (0 : ℝ)..t, b (yz τ) (v τ))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖yx t - yz t‖ ≤ Real.exp (C * t) * ‖x - z‖ := by
  let φ : ℝ → ℝ := fun s => ‖yx s - yz s‖
  have hC_nn : 0 ≤ C := hC
  -- Continuity of φ on [0, t] from part (a)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := by
    have hlip_x : ∀ s₁ ∈ Set.Icc (0 : ℝ) t, ∀ s₂ ∈ Set.Icc (0 : ℝ) t,
        dist (yx s₁) (yx s₂) ≤ C * dist s₁ s₂ := by
      intro s₁ hs₁ s₂ hs₂
      rw [dist_eq_norm, Real.dist_eq]
      exact controlledODE_lipschitz_time hb_bound hyx_int hyx_eq hs₁.1 hs₂.1
    have hlip_z : ∀ s₁ ∈ Set.Icc (0 : ℝ) t, ∀ s₂ ∈ Set.Icc (0 : ℝ) t,
        dist (yz s₁) (yz s₂) ≤ C * dist s₁ s₂ := by
      intro s₁ hs₁ s₂ hs₂
      rw [dist_eq_norm, Real.dist_eq]
      exact controlledODE_lipschitz_time hb_bound hyz_int hyz_eq hs₁.1 hs₂.1
    have hcont_x : ContinuousOn yx (Set.Icc 0 t) := by
      rw [Metric.continuousOn_iff]
      intro s₁ hs₁ ε hε
      refine ⟨ε / (C + 1), by positivity, fun s₂ hs₂ hdist => ?_⟩
      have h1 := hlip_x s₂ hs₂ s₁ hs₁
      have h2 : C * dist s₂ s₁ ≤ C * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le hC_nn
      have h3 : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < C + 1)]
        nlinarith
      linarith
    have hcont_z : ContinuousOn yz (Set.Icc 0 t) := by
      rw [Metric.continuousOn_iff]
      intro s₁ hs₁ ε hε
      refine ⟨ε / (C + 1), by positivity, fun s₂ hs₂ hdist => ?_⟩
      have h1 := hlip_z s₂ hs₂ s₁ hs₁
      have h2 : C * dist s₂ s₁ ≤ C * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le hC_nn
      have h3 : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < C + 1)]
        nlinarith
      linarith
    exact (hcont_x.sub hcont_z).norm
  -- Integral Grönwall inequality: φ r ≤ ‖x - z‖ + C * ∫ s in 0..r, φ s
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) t, φ r ≤ ‖x - z‖ + C * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hdiff : yx r - yz r =
        (x - z) + ∫ s in (0 : ℝ)..r, (b (yx s) (v s) - b (yz s) (v s)) := by
      rw [hyx_eq r hr.1, hyz_eq r hr.1,
        intervalIntegral.integral_sub (hyx_int r hr.1) (hyz_int r hr.1)]
      abel
    have hnorm_le : φ r ≤
        ‖x - z‖ + ∫ s in (0 : ℝ)..r, ‖b (yx s) (v s) - b (yz s) (v s)‖ := by
      dsimp only [φ]
      rw [hdiff]
      exact (norm_add_le _ _).trans
        (add_le_add_right (intervalIntegral.norm_integral_le_integral_norm hr.1) _)
    have hint_diff : IntervalIntegrable (fun s => ‖b (yx s) (v s) - b (yz s) (v s)‖)
        MeasureTheory.volume 0 r :=
      ((hyx_int r hr.1).sub (hyz_int r hr.1)).norm
    have hint_φ : IntervalIntegrable (fun s => C * φ s) MeasureTheory.volume 0 r :=
      ((hφ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hr)).intervalIntegrable).const_mul C
    have hmono : (∫ s in (0 : ℝ)..r, ‖b (yx s) (v s) - b (yz s) (v s)‖) ≤
        ∫ s in (0 : ℝ)..r, C * φ s :=
      intervalIntegral.integral_mono_on hr.1 hint_diff hint_φ fun s _ =>
        hb_lip (yx s) (yz s) (v s)
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  have hres := AnalysisBase.TimeSpaces.gronwall_integral_le hC hφ_cont hgron t ⟨ht, le_rfl⟩
  simpa [φ, mul_comm] using hres

/-- Uniqueness corollary of Lemma 2.2(b): two trajectories with the same control `v` and the same
initial point `x` agree for all `t ≥ 0`. -/
theorem controlledODE_unique {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C)
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    {v : ℝ → V} {x : EuclideanSpace ℝ (Fin n)}
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy₁_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => b (y₁ τ) (v τ)) MeasureTheory.volume 0 t)
    (hy₂_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => b (y₂ τ) (v τ)) MeasureTheory.volume 0 t)
    (hy₁_eq : ∀ t, 0 ≤ t → y₁ t = x + ∫ τ in (0 : ℝ)..t, b (y₁ τ) (v τ))
    (hy₂_eq : ∀ t, 0 ≤ t → y₂ t = x + ∫ τ in (0 : ℝ)..t, b (y₂ τ) (v τ))
    {t : ℝ} (ht : 0 ≤ t) :
    y₁ t = y₂ t := by
  have h := controlledODE_gronwall_initial hC hb_bound hb_lip hy₁_int hy₂_int hy₁_eq hy₂_eq ht
  simp only [sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end PDEBase.Control
