/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationShift
import AnalysisBase.BoundedVariation.DeformationStripAverage

/-! # The mass of a field of bounded deformation in a boundary strip, one direction

Step 4 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, fourth part. Near a boundary
point `Ω` is, in a ball `B(x₀, r)`, the set `{h > 0}` for a continuous height `h` which increases
at rate at least `κ` along a unit vector `ξ`. For `u` of bounded deformation on `Ω`, the component
`⟪ξ, u⟫` has little mass in the strip `{0 < h < δ}`:

`∫_{B(x₀, r/4) ∩ {0 < h < δ}} |⟪ξ, u⟫| ≤ (δ / (κ s)) ∫_Ω |u| + 2 s |ε(u)|(Ω)`

for `0 < s` with `4 s ≤ r`. Averaging the shifts by `t ∈ [s, 2s]` and using `integral_shift_le`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- **The strip estimate in one direction.** -/
theorem strip_direction_le {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hV : deformationVariation Ω u < ⊤)
    {h : E d → ℝ} (hh : Continuous h) {x₀ : E d} {r : ℝ}
    (hchart : ∀ y ∈ ball x₀ r, (y ∈ Ω ↔ 0 < h y))
    {ξ : E d} (hξ : ‖ξ‖ = 1) {κ : ℝ} (hκ : 0 < κ)
    (hdir : ∀ y : E d, ∀ s : ℝ, 0 ≤ s → h y + κ * s ≤ h (y + s • ξ))
    {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hsr : 4 * s ≤ r) :
    ∫ x in ball x₀ (r / 4) ∩ {y | 0 < h y ∧ h y < δ}, |⟪ξ, u x⟫| ≤
      δ / (κ * s) * (∫ x in Ω, ‖u x‖) + 2 * s * (deformationVariation Ω u).toReal := by
  set A : Set (E d) := ball x₀ (r / 4) ∩ {y | 0 < h y ∧ h y < δ} with hA
  have hAo : IsOpen A := isOpen_ball.inter
    ((isOpen_lt continuous_const hh).inter (isOpen_lt hh continuous_const))
  have hAb : Bornology.IsBounded A := (isBounded_ball).subset inter_subset_left
  set V := (deformationVariation Ω u).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  -- the segments stay in `Ω`
  have hAΩ : ∀ t ∈ Icc s (2 * s), ∀ x ∈ A, ∀ s' ∈ Icc (0 : ℝ) t, x + s' • ξ ∈ Ω := by
    intro t ht x hx s' hs'
    have hxb : dist x x₀ < r / 4 := hx.1
    have hb : x + s' • ξ ∈ ball x₀ r := by
      rw [dist_eq_norm] at hxb
      rw [mem_ball, dist_eq_norm]
      calc ‖x + s' • ξ - x₀‖ = ‖(x - x₀) + s' • ξ‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖s' • ξ‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + s' := by rw [norm_smul, hξ, Real.norm_eq_abs, abs_of_nonneg hs'.1]; ring
        _ < r := by linarith [hs'.2, ht.2]
    exact (hchart _ hb).2 (by have := hdir x s' hs'.1; have := hx.2.1; nlinarith [hs'.1])
  -- the objects
  set ũ : E d → E d := Ω.indicator u with hũ
  have hũi : Integrable ũ := (integrable_indicator_iff hΩ.measurableSet).2 hu
  set f : E d → ℝ := fun x => ⟪ξ, ũ x⟫ with hf
  have hfi : Integrable f := (innerSL ℝ ξ).integrable_comp hũi
  set F : E d → ℝ≥0∞ := fun y => ENNReal.ofReal |f y| with hF
  have hFm : AEMeasurable F volume := hfi.aestronglyMeasurable.aemeasurable.abs.ennreal_ofReal
  have hff : ∀ x ∈ Ω, f x = ⟪ξ, u x⟫ := fun x hx => by simp [hf, hũ, Set.indicator_of_mem hx]
  set m : ℝ≥0∞ := ∫⁻ x in A, F x with hm
  -- for each shift, `m ≤ a t + 2 s V`
  have hshift : ∀ t ∈ Icc s (2 * s), m ≤ (∫⁻ x in A, F (x + t • ξ)) +
      ENNReal.ofReal (2 * s * V) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hs ht.1
    set G : E d → ℝ := fun x => f (x + t • ξ) - f x with hG
    have hGi : Integrable G :=
      ((measurePreserving_add_right volume (t • ξ)).integrable_comp_of_integrable hfi).sub hfi
    have hint : ∫ x in A, |G x| ≤ t * V := by
      have := integral_shift_le hΩ hu hV hξ ht0 hAo hAb (hAΩ t ht)
      refine le_of_eq_of_le (setIntegral_congr_fun hAo.measurableSet fun x hx => ?_) this
      have h0 : x ∈ Ω := by simpa using hAΩ t ht x hx 0 ⟨le_rfl, ht0.le⟩
      have h1 : x + t • ξ ∈ Ω := hAΩ t ht x hx t ⟨ht0.le, le_rfl⟩
      simp only [hG, hff _ h0, hff _ h1]
    have hGl : ∫⁻ x in A, ENNReal.ofReal |G x| ≤ ENNReal.ofReal (2 * s * V) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hGi.abs.integrableOn
        (ae_of_all _ fun x => abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (hint.trans ?_)
      nlinarith [ht.2]
    calc m ≤ ∫⁻ x in A, (F (x + t • ξ) + ENNReal.ofReal |G x|) := by
          refine lintegral_mono fun x => ?_
          simp only [hF, hG]
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
          calc |f x| = |f (x + t • ξ) - (f (x + t • ξ) - f x)| := by ring_nf
            _ ≤ |f (x + t • ξ)| + |f (x + t • ξ) - f x| := by
                simpa [sub_sub_cancel] using abs_sub (f (x + t • ξ)) (f (x + t • ξ) - f x)
      _ = (∫⁻ x in A, F (x + t • ξ)) + ∫⁻ x in A, ENNReal.ofReal |G x| :=
          lintegral_add_right' _ (hGi.abs.aemeasurable.ennreal_ofReal.restrict)
      _ ≤ _ := add_le_add le_rfl hGl
  -- the averaging
  have hD : ∀ y : E d, volume {t : ℝ | t ∈ Icc s (2 * s) ∧ y - t • ξ ∈ A} ≤
      ENNReal.ofReal (δ / κ) := fun y =>
    le_trans (measure_mono fun t ht =>
      show 0 < h (y - t • ξ) ∧ h (y - t • ξ) < δ from ht.2.2)
      (volume_strip_times_le hκ hdir y)
  have havg := lintegral_lintegral_translate_le hAo.measurableSet hFm ξ (a := s) (b := 2 * s)
    (D := δ / κ) hD
  have hmain : m * ENNReal.ofReal s ≤
      ENNReal.ofReal (δ / κ) * (∫⁻ y, F y) + ENNReal.ofReal (2 * s * V) * ENNReal.ofReal s := by
    calc m * ENNReal.ofReal s = ∫⁻ t in Icc s (2 * s), m := by
          rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
      _ ≤ ∫⁻ t in Icc s (2 * s), ((∫⁻ x in A, F (x + t • ξ)) + ENNReal.ofReal (2 * s * V)) :=
          setLIntegral_mono' measurableSet_Icc hshift
      _ = (∫⁻ t in Icc s (2 * s), ∫⁻ x in A, F (x + t • ξ)) +
            ENNReal.ofReal (2 * s * V) * ENNReal.ofReal s := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc]
          congr 3; ring
      _ ≤ ENNReal.ofReal (δ / κ) * (∫⁻ y, F y) +
            ENNReal.ofReal (2 * s * V) * ENNReal.ofReal s := add_le_add havg (le_refl _)
  -- convert to real numbers
  have hfA : Integrable f (volume.restrict A) := hfi.integrableOn
  have hmR : m = ENNReal.ofReal (∫ x in A, |f x|) := by
    rw [hm, ofReal_integral_eq_lintegral_ofReal hfA.abs (ae_of_all _ fun x => abs_nonneg _)]
  have hLR : (∫⁻ y, F y) ≤ ENNReal.ofReal (∫ x in Ω, ‖u x‖) := by
    have hn : Integrable (fun x => ‖ũ x‖) := hũi.norm
    have e : ∫ x, ‖ũ x‖ = ∫ x in Ω, ‖u x‖ := by
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Ω <;> simp [hũ, hx]
    rw [← e, ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ fun x => norm_nonneg _)]
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    simp only [hf]
    have := abs_real_inner_le_norm ξ (ũ y)
    rwa [hξ, one_mul] at this
  set M : ℝ := ∫ x in A, |f x| with hM
  set L : ℝ := ∫ x in Ω, ‖u x‖ with hL
  have hL0 : 0 ≤ L := integral_nonneg fun x => norm_nonneg _
  have hM0 : 0 ≤ M := integral_nonneg fun x => abs_nonneg _
  have h1 : ENNReal.ofReal (M * s) ≤ ENNReal.ofReal (δ / κ * L + 2 * s * V * s) := by
    rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    rw [hmR] at hmain
    exact hmain.trans (add_le_add (mul_le_mul' le_rfl hLR) le_rfl)
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 : M ≤ δ / (κ * s) * L + 2 * s * V := by
    have : M * s ≤ (δ / (κ * s) * L + 2 * s * V) * s := by
      calc M * s ≤ δ / κ * L + 2 * s * V * s := h2
        _ = (δ / (κ * s) * L + 2 * s * V) * s := by field_simp
    exact le_of_mul_le_mul_right this hs
  have e : ∫ x in A, |⟪ξ, u x⟫| = M := by
    refine setIntegral_congr_fun hAo.measurableSet fun x hx => ?_
    have h0 : x ∈ Ω := by simpa using hAΩ s ⟨le_rfl, by linarith⟩ x hx 0 ⟨le_rfl, hs.le⟩
    simp only [hff x h0]
  rw [e]
  refine h3.trans (le_of_eq ?_)
  rw [hL]

end AnalysisBase.BoundedVariation
