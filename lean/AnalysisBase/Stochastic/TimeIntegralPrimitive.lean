/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegrationByPartsDeterministic

/-! # Functions of time given by an integral over `[0, t]`

For `S(t) = v + ∫_0^t g ds`, `t ≥ 0`, with the time integral taken for `timeVolume 0 t` (Lebesgue
measure on `[0, t]`, as a measure on the nonnegative reals): `S` is continuous when `g` is
integrable on bounded intervals, and `S' = g` on `[0, ∞)` when `g` is continuous. The second is the
fundamental theorem of calculus. Used for the Riccati equation of the Kalman–Bucy filter
(Øksendal, *Stochastic Differential Equations*, Theorem 6.2.8).

## Main results

* `AnalysisBase.Stochastic.continuous_of_eq_add_integral_timeVolume`.
* `AnalysisBase.Stochastic.hasDerivWithinAt_of_eq_add_integral_timeVolume`. -/

open MeasureTheory Set

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The image of `timeVolume 0 t` in `ℝ` is Lebesgue measure on `[0, t]`. (Part of the proof of
`integral_timeVolume_eq_integral_Icc`; a copy of the private `map_coe_timeVolume_rep` of
`AnalysisBase.Stochastic.LinearFilteringRepresentation`.) -/
private lemma map_coe_timeVolume_prim (t : ℝ≥0) :
    (timeVolume 0 t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Icc (0 : ℝ) t) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Icc (0 : ℝ) t = Icc 0 t := by
    ext s
    simp
  rw [timeVolume, ← hpre, ← he.restrict_map, he.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 fun x (hx : x ∈ Icc (0 : ℝ) t) ↦ mem_Ici.2 hx.1]

/-- The integral over `[0, t]` for `timeVolume 0 t` is the interval integral over `[0, t]` of
`x ↦ g x.toNNReal`. -/
private lemma integral_timeVolume_eq_intervalIntegral (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s, g s ∂(timeVolume 0 t) = ∫ x in (0 : ℝ)..t, g x.toNNReal := by
  have h2 := integral_timeVolume_eq_integral_Icc 0 t fun y ↦ g y.toNNReal
  simp only [Real.toNNReal_coe, NNReal.coe_zero] at h2
  rw [h2, integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le t.2).symm

/-- **An integral over `[0, t]` is continuous in `t`**: if `g` is integrable on `[0, t]` for every
`t` and `S(t) = v + ∫_0^t g ds`, then `S` is continuous on `[0, ∞)`. -/
theorem continuous_of_eq_add_integral_timeVolume {S g : ℝ≥0 → ℝ} {v : ℝ}
    (hg : ∀ t : ℝ≥0, Integrable g (timeVolume 0 t))
    (hS : ∀ t : ℝ≥0, S t = v + ∫ s, g s ∂(timeVolume 0 t)) : Continuous S := by
  set g' : ℝ → ℝ := fun x ↦ g x.toNNReal with hg'
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hI : ∀ T : ℝ≥0, IntegrableOn g' (Icc (0 : ℝ) T) volume := by
    intro T
    rw [IntegrableOn, ← map_coe_timeVolume_prim, he.integrable_map_iff]
    exact (hg T).congr (ae_of_all _ fun s ↦ by simp [hg'])
  have hJ : ∀ T : ℝ≥0, IntegrableOn g' (Icc (-(T : ℝ)) T) volume := by
    intro T
    have h0 : IntegrableOn g' (Icc (-(T : ℝ)) 0) volume := by
      have : EqOn g' (fun _ ↦ g 0) (Icc (-(T : ℝ)) 0) := fun x hx ↦ by
        simp [hg', Real.toNNReal_of_nonpos hx.2]
      exact (integrableOn_const (by simp)).congr_fun this.symm measurableSet_Icc
    exact (h0.union (hI T)).mono_set (by
      intro x hx
      rcases le_total x 0 with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨h, hx.2⟩)
  have hii : ∀ a b : ℝ, IntervalIntegrable g' volume a b := by
    intro a b
    set T : ℝ≥0 := (max |a| |b|).toNNReal
    have hT : (T : ℝ) = max |a| |b| := Real.coe_toNNReal _ (by positivity)
    have hsub : uIcc a b ⊆ Icc (-(T : ℝ)) T := by
      intro x hx
      have h1 : |x| ≤ max |a| |b| := by
        rw [abs_le]
        rcases mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · constructor <;>
            nlinarith [le_max_left |a| |b|, le_max_right |a| |b|, neg_abs_le a, le_abs_self a,
              neg_abs_le b, le_abs_self b]
        · constructor <;>
            nlinarith [le_max_left |a| |b|, le_max_right |a| |b|, neg_abs_le a, le_abs_self a,
              neg_abs_le b, le_abs_self b]
      rw [hT]
      exact abs_le.1 h1
    exact intervalIntegrable_iff.2 ((hJ T).mono_set (uIoc_subset_uIcc.trans hsub))
  have hcont : Continuous fun r : ℝ ↦ v + ∫ x in (0 : ℝ)..r, g' x :=
    continuous_const.add (intervalIntegral.continuous_primitive hii 0)
  have : S = (fun r : ℝ ↦ v + ∫ x in (0 : ℝ)..r, g' x) ∘ ((↑) : ℝ≥0 → ℝ) := by
    ext t
    simp [hS t, integral_timeVolume_eq_intervalIntegral, hg']
  rw [this]
  exact hcont.comp NNReal.continuous_coe

/-- **The fundamental theorem of calculus in time**: if `g` is continuous on `[0, ∞)` and
`S(t) = v + ∫_0^t g ds` for every `t ≥ 0`, then `S' = g` on `[0, ∞)`, with the right derivative at
`0`. The derivative is that of `r ↦ S(max(r, 0))` within `[0, ∞)`. -/
theorem hasDerivWithinAt_of_eq_add_integral_timeVolume {S g : ℝ≥0 → ℝ} {v : ℝ}
    (hg : Continuous g) (hS : ∀ t : ℝ≥0, S t = v + ∫ s, g s ∂(timeVolume 0 t)) (t : ℝ≥0) :
    HasDerivWithinAt (fun r : ℝ ↦ S r.toNNReal) (g t) (Ici 0) (t : ℝ) := by
  have hg' : Continuous fun x : ℝ ↦ g x.toNNReal := hg.comp continuous_real_toNNReal
  have hd : HasDerivAt (fun r : ℝ ↦ v + ∫ x in (0 : ℝ)..r, g x.toNNReal) (g t) t := by
    have := ((hg'.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add v
    simpa using this
  refine hd.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
  · have hr0 : (0 : ℝ) ≤ r := hr
    rw [hS, integral_timeVolume_eq_intervalIntegral]
    simp [Real.coe_toNNReal r hr0]
  · simp [hS, integral_timeVolume_eq_intervalIntegral]

end AnalysisBase.Stochastic
