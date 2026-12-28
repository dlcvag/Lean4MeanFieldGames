/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # Averaging a translated integral over a range of shifts

Step 4 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, third part. Two elementary facts
used to estimate the integral over a boundary strip.

* `lintegral_lintegral_translate_le`: if every line `y - tξ`, `t ∈ [a, b]`, meets the measurable
  set `A` in a set of times of measure at most `D`, then
  `∫_a^b ∫_A F(x + tξ) dx dt ≤ D ∫ F`.
* `volume_strip_times_le`: if the height `h` increases at rate at least `κ` along `ξ`, the set of
  times `t` with `0 < h(y - tξ) < δ` has measure at most `δ / κ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The measure of the set of times at which a line meets a strip is at most `δ / κ`, when the
height increases at rate at least `κ` along the line. -/
theorem volume_strip_times_le {h : E d → ℝ} {ξ : E d} {κ δ : ℝ} (hκ : 0 < κ)
    (hdir : ∀ y : E d, ∀ s : ℝ, 0 ≤ s → h y + κ * s ≤ h (y + s • ξ)) (y : E d) :
    volume {t : ℝ | 0 < h (y - t • ξ) ∧ h (y - t • ξ) < δ} ≤ ENNReal.ofReal (δ / κ) := by
  refine (Real.volume_le_diam _).trans (ediam_le fun a ha b hb => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : ∀ a b : ℝ, a ≤ b → 0 < h (y - b • ξ) → h (y - a • ξ) < δ → b - a ≤ δ / κ :=
    fun a b hab h1 h2 => by
      have := hdir (y - b • ξ) (b - a) (by linarith)
      have e : y - b • ξ + (b - a) • ξ = y - a • ξ := by
        rw [sub_smul]; abel
      rw [e] at this
      rw [le_div_iff₀ hκ]
      nlinarith
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (by linarith)]
    have := key a b hab hb.1 ha.2
    linarith [div_nonneg (by linarith [ha.1, ha.2, hdir (y - b • ξ) 0 le_rfl,
      hb.1] : (0 : ℝ) ≤ δ) hκ.le]
  · rw [abs_of_nonneg (by linarith)]
    exact key b a hab ha.1 hb.2

/-- **Averaging a translated integral.** If for every `y` the times `t ∈ [a, b]` with
`y - tξ ∈ A` have measure at most `D`, then
`∫_a^b ∫_A F(x + tξ) dx dt ≤ D ∫ F`. -/
theorem lintegral_lintegral_translate_le {A : Set (E d)} (hA : MeasurableSet A)
    {F : E d → ℝ≥0∞} (hF : AEMeasurable F volume) (ξ : E d) {a b D : ℝ}
    (hD : ∀ y : E d, volume {t : ℝ | t ∈ Icc a b ∧ y - t • ξ ∈ A} ≤ ENNReal.ofReal D) :
    ∫⁻ t in Icc a b, ∫⁻ x in A, F (x + t • ξ) ≤ ENNReal.ofReal D * ∫⁻ y, F y := by
  set T : Set (ℝ × E d) := {p | p.2 - p.1 • ξ ∈ A} with hT
  have hTm : MeasurableSet T :=
    hA.preimage (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable
  have e1 : ∀ t : ℝ, ∫⁻ x in A, F (x + t • ξ) = ∫⁻ y, T.indicator (fun p => F p.2) (t, y) := by
    intro t
    rw [← lintegral_indicator hA]
    have := lintegral_add_right_eq_self (μ := (volume : Measure (E d)))
      (fun y => T.indicator (fun p => F p.2) (t, y)) (t • ξ)
    rw [← this]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · have hm : (t, x + t • ξ) ∈ T := by simpa [hT] using hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hm]
    · have hm : (t, x + t • ξ) ∉ T := by simpa [hT] using hx
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hm]
  simp_rw [e1]
  have hmeas : AEMeasurable (Function.uncurry fun (t : ℝ) (y : E d) =>
      T.indicator (fun p => F p.2) (t, y)) ((volume.restrict (Icc a b)).prod volume) := by
    have : AEMeasurable (fun p : ℝ × E d => F p.2) ((volume.restrict (Icc a b)).prod volume) :=
      hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact this.indicator hTm
  rw [lintegral_lintegral_swap hmeas]
  have e2 : ∀ y : E d, ∫⁻ t in Icc a b, T.indicator (fun p => F p.2) (t, y) ≤
      F y * ENNReal.ofReal D := fun y => by
    have hS : MeasurableSet {t : ℝ | y - t • ξ ∈ A} :=
      hA.preimage (continuous_const.sub (continuous_id.smul continuous_const)).measurable
    have : ∀ t : ℝ, T.indicator (fun p => F p.2) (t, y) =
        {t : ℝ | y - t • ξ ∈ A}.indicator (fun _ => F y) t := fun t => by
      by_cases ht : y - t • ξ ∈ A <;> simp [hT, ht, Set.indicator]
    simp_rw [this]
    rw [lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul' le_rfl ?_
    refine le_trans (measure_mono ?_) (hD y)
    intro t ht
    exact ⟨ht.2, ht.1⟩
  calc ∫⁻ y, ∫⁻ t in Icc a b, T.indicator (fun p => F p.2) (t, y)
      ≤ ∫⁻ y, F y * ENNReal.ofReal D := lintegral_mono e2
    _ = ENNReal.ofReal D * ∫⁻ y, F y := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end AnalysisBase.BoundedVariation
