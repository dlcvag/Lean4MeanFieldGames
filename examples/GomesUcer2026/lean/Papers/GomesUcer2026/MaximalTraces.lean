/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalDefs

/-!
# Time traces and the maximum, time traces and the order

Two facts about `HasTimeTraces` (averaged `L¹` traces at `t = 0` and `t = T`) used by the proof of
Theorem `maximal-u-exists`:

* `HasTimeTraces.sup`: the trace of `max(u, v)` is `max` of the traces ("the trace operator is
  compatible with Lipschitz compositions", `main.tex` 3236-3240, for `F = max`);
* `HasTimeTraces.le`: `u ≤ v` almost everywhere implies `a ≤ a'` and `b ≤ b'` almost everywhere
  ("preservation of the order under BV traces", `main.tex` 3205-3210).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Traces

variable {d : ℕ} {T : ℝ}
  {u v : ℝ × UnitAddTorus (Fin d) → ℝ} {a b a' b' : UnitAddTorus (Fin d) → ℝ}

/-- If `Φ ≤ |u - a| + |v - a'|` almost everywhere, the slice integrals of `Φ` over a time set `S`
inside `(0,T)` are bounded by those of `|u - a|` and `|v - a'|`. -/
theorem setIntegral_slice_le_of_ae_le
    {Φ : ℝ × UnitAddTorus (Fin d) → ℝ} (hΦ : Integrable Φ (cylinderMeasure d T))
    (hu : Integrable u (cylinderMeasure d T)) (hv : Integrable v (cylinderMeasure d T))
    (ha : Integrable a (torusMeasure d)) (ha' : Integrable a' (torusMeasure d))
    {S : Set ℝ} (hS : S ⊆ Ioo 0 T)
    (hbd : ∀ᵐ z ∂cylinderMeasure d T, Φ z ≤ |u z - a z.2| + |v z - a' z.2|) :
    ∫ t in S, ∫ x, Φ (t, x) ∂torusMeasure d ≤
      (∫ t in S, ∫ x, |u (t, x) - a x| ∂torusMeasure d) +
        ∫ t in S, ∫ x, |v (t, x) - a' x| ∂torusMeasure d := by
  have hau : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => a z.2) (cylinderMeasure d T) :=
    Integrable.comp_snd ha _
  have hav : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => a' z.2) (cylinderMeasure d T) :=
    Integrable.comp_snd ha' _
  have w1 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => |u z - a z.2|)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := (hu.sub hau).abs
  have w2 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => |v z - a' z.2|)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := (hv.sub hav).abs
  have w0 : Integrable Φ ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hΦ
  have hSS : volume.restrict S ≤ volume.restrict (Ioo 0 T) := Measure.restrict_mono hS le_rfl
  have G1 : Integrable (fun t => ∫ x, |u (t, x) - a x| ∂torusMeasure d) (volume.restrict S) :=
    w1.integral_prod_left.mono_measure hSS
  have G2 : Integrable (fun t => ∫ x, |v (t, x) - a' x| ∂torusMeasure d) (volume.restrict S) :=
    w2.integral_prod_left.mono_measure hSS
  have G0 : Integrable (fun t => ∫ x, Φ (t, x) ∂torusMeasure d) (volume.restrict S) :=
    w0.integral_prod_left.mono_measure hSS
  have s0 := w0.prod_right_ae
  have s1 := w1.prod_right_ae
  have s2 := w2.prod_right_ae
  have hbd' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂torusMeasure d,
      Φ (t, x) ≤ |u (t, x) - a x| + |v (t, x) - a' x| :=
    Measure.ae_ae_of_ae_prod hbd
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∫ x, Φ (t, x) ∂torusMeasure d ≤
        (∫ x, |u (t, x) - a x| ∂torusMeasure d) + ∫ x, |v (t, x) - a' x| ∂torusMeasure d := by
    filter_upwards [s0, s1, s2, hbd'] with t t0 t1 t2 t3
    rw [← integral_add t1 t2]
    exact integral_mono_ae t0 (t1.add t2) t3
  have hae' := ae_restrict_of_ae_restrict_of_subset hS hae
  calc ∫ t in S, ∫ x, Φ (t, x) ∂torusMeasure d
      ≤ ∫ t in S, ((∫ x, |u (t, x) - a x| ∂torusMeasure d) +
          ∫ x, |v (t, x) - a' x| ∂torusMeasure d) := integral_mono_ae G0 (G1.add G2) hae'
    _ = _ := integral_add G1 G2

theorem abs_max_sub_max_le (p q p' q' : ℝ) :
    |max p q - max p' q'| ≤ |p - p'| + |q - q'| :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The window version of the trace of a maximum. -/
theorem tendsto_window_sup (S : ℝ → Set ℝ) (hS : ∀ᶠ r in 𝓝[>] (0 : ℝ), S r ⊆ Ioo 0 T)
    (hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)
    (hu : Integrable u (cylinderMeasure d T)) (hv : Integrable v (cylinderMeasure d T))
    (ha : Integrable a (torusMeasure d)) (ha' : Integrable a' (torusMeasure d))
    (h₁ : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r, ∫ x, |u (t, x) - a x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0))
    (h₂ : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r, ∫ x, |v (t, x) - a' x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r,
      ∫ x, |max (u (t, x)) (v (t, x)) - max (a x) (a' x)| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0) := by
  have hau : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => a z.2) (cylinderMeasure d T) :=
    Integrable.comp_snd ha _
  have hav : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => a' z.2) (cylinderMeasure d T) :=
    Integrable.comp_snd ha' _
  have hΦ : Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      |max (u z) (v z) - max (a z.2) (a' z.2)|) (cylinderMeasure d T) :=
    ((hu.sup hv).sub (hau.sup hav)).abs
  have hlim := h₁.add h₂
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_add] using hlim) ?_ ?_
  · filter_upwards [hr] with r hr0
    exact mul_nonneg (inv_nonneg.mpr hr0.le)
      (integral_nonneg fun t => integral_nonneg fun x => abs_nonneg _)
  · filter_upwards [hS, hr] with r hSr hr0
    have := setIntegral_slice_le_of_ae_le (Φ := fun z : ℝ × UnitAddTorus (Fin d) =>
      |max (u z) (v z) - max (a z.2) (a' z.2)|) hΦ hu hv ha ha' hSr
      (Eventually.of_forall fun z => abs_max_sub_max_le _ _ _ _)
    calc r⁻¹ * ∫ t in S r, ∫ x, |max (u (t, x)) (v (t, x)) - max (a x) (a' x)| ∂torusMeasure d
        ≤ r⁻¹ * ((∫ t in S r, ∫ x, |u (t, x) - a x| ∂torusMeasure d) +
          ∫ t in S r, ∫ x, |v (t, x) - a' x| ∂torusMeasure d) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hr0.le)
      _ = _ := by ring

/-- **The trace of a maximum** (`main.tex` 3236-3240). -/
theorem HasTimeTraces.sup (h₁ : HasTimeTraces T u a b) (h₂ : HasTimeTraces T v a' b') :
    HasTimeTraces T (fun z => max (u z) (v z)) (fun x => max (a x) (a' x))
      (fun x => max (b x) (b' x)) := by
  obtain ⟨hT, hu, ha, hb, h0, hT0⟩ := h₁
  obtain ⟨-, hv, ha', hb', h0', hT0'⟩ := h₂
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  refine ⟨hT, hu.sup hv, ha.sup ha', hb.sup hb', ?_, ?_⟩
  · refine tendsto_window_sup (fun r => Ioo 0 r) ?_ hr hu hv ha ha'
      h0 h0'
    filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    exact Ioo_subset_Ioo le_rfl hr.2.le
  · refine tendsto_window_sup (fun r => Ioo (T - r) T) ?_ hr hu hv
      hb hb' hT0 hT0'
    filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    exact Ioo_subset_Ioo (by linarith [hr.2]) le_rfl

/-- The window version of the order. -/
theorem integral_pos_le_of_windows (S : ℝ → Set ℝ) (hS : ∀ᶠ r in 𝓝[>] (0 : ℝ), S r ⊆ Ioo 0 T)
    (hvol : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume.real (S r) = r)
    (hu : Integrable u (cylinderMeasure d T)) (hv : Integrable v (cylinderMeasure d T))
    (ha : Integrable a (torusMeasure d)) (ha' : Integrable a' (torusMeasure d))
    (huv : ∀ᵐ z ∂cylinderMeasure d T, u z ≤ v z)
    (h₁ : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r, ∫ x, |u (t, x) - a x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0))
    (h₂ : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r, ∫ x, |v (t, x) - a' x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0)) :
    ∫ x, max (a x - a' x) 0 ∂torusMeasure d ≤ 0 := by
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hΦ : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => max (a z.2 - a' z.2) 0)
      (cylinderMeasure d T) :=
    Integrable.comp_snd ((ha.sub ha').pos_part) _
  have hlim := h₁.add h₂
  rw [add_zero] at hlim
  refine ge_of_tendsto (by simpa only [mul_add] using hlim) ?_
  filter_upwards [hS, hvol, hr] with r hSr hv0 hr0
  have hbd : ∀ᵐ z ∂cylinderMeasure d T, max (a z.2 - a' z.2) 0 ≤
      |u z - a z.2| + |v z - a' z.2| := by
    filter_upwards [huv] with z hz
    refine max_le ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have := neg_abs_le (a z.2 - u z)
    have h1 := le_abs_self (a z.2 - u z)
    have h2 := le_abs_self (v z - a' z.2)
    rw [abs_sub_comm] at h1
    linarith [abs_sub_comm (v z) (a' z.2), le_abs_self (a z.2 - u z), abs_sub_comm (u z) (a z.2)]
  have := setIntegral_slice_le_of_ae_le (Φ := fun z : ℝ × UnitAddTorus (Fin d) =>
    max (a z.2 - a' z.2) 0) hΦ hu hv ha ha' hSr hbd
  have hconst : ∫ t in S r, ∫ x, max (a x - a' x) 0 ∂torusMeasure d =
      r * ∫ x, max (a x - a' x) 0 ∂torusMeasure d := by
    rw [setIntegral_const, hv0, smul_eq_mul]
  rw [hconst] at this
  calc ∫ x, max (a x - a' x) 0 ∂torusMeasure d
      = r⁻¹ * (r * ∫ x, max (a x - a' x) 0 ∂torusMeasure d) := by
        field_simp
    _ ≤ r⁻¹ * ((∫ t in S r, ∫ x, |u (t, x) - a x| ∂torusMeasure d) +
          ∫ t in S r, ∫ x, |v (t, x) - a' x| ∂torusMeasure d) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hr0.le)
    _ = _ := by ring

theorem ae_le_of_integral_pos_le {a a' : UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (torusMeasure d)) (ha' : Integrable a' (torusMeasure d))
    (h : ∫ x, max (a x - a' x) 0 ∂torusMeasure d ≤ 0) : ∀ᵐ x ∂torusMeasure d, a x ≤ a' x := by
  have hi : Integrable (fun x => max (a x - a' x) 0) (torusMeasure d) := (ha.sub ha').pos_part
  have h0 : ∫ x, max (a x - a' x) 0 ∂torusMeasure d = 0 :=
    le_antisymm h (integral_nonneg fun x => le_max_right _ _)
  have := (integral_eq_zero_iff_of_nonneg (fun x => le_max_right _ _) hi).1 h0
  filter_upwards [this] with x hx
  have hx' : max (a x - a' x) 0 = 0 := hx
  have := le_max_left (a x - a' x) 0
  linarith

/-- **Preservation of the order by BV traces** (`main.tex` 3205-3210): if `u ≤ v` almost
everywhere, then the traces at `t = 0` and at `t = T` satisfy `a ≤ a'` and `b ≤ b'` almost
everywhere. -/
theorem HasTimeTraces.le (h₁ : HasTimeTraces T u a b) (h₂ : HasTimeTraces T v a' b')
    (huv : ∀ᵐ z ∂cylinderMeasure d T, u z ≤ v z) :
    (∀ᵐ x ∂torusMeasure d, a x ≤ a' x) ∧ ∀ᵐ x ∂torusMeasure d, b x ≤ b' x := by
  obtain ⟨hT, hu, ha, hb, h0, hT0⟩ := h₁
  obtain ⟨-, hv, ha', hb', h0', hT0'⟩ := h₂
  refine ⟨ae_le_of_integral_pos_le ha ha' ?_, ae_le_of_integral_pos_le hb hb' ?_⟩
  · refine integral_pos_le_of_windows (fun r => Ioo 0 r) ?_ ?_ hu hv ha ha' huv h0 h0'
    · filter_upwards [Ioo_mem_nhdsGT hT] with r hr
      exact Ioo_subset_Ioo le_rfl hr.2.le
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simp [Real.volume_real_Ioo_of_le hr.le]
  · refine integral_pos_le_of_windows (fun r => Ioo (T - r) T) ?_ ?_ hu hv hb hb' huv hT0 hT0'
    · filter_upwards [Ioo_mem_nhdsGT hT] with r hr
      exact Ioo_subset_Ioo (by linarith [hr.2]) le_rfl
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      simp [Real.volume_real_Ioo_of_le (by linarith : T - r ≤ T)]

end Traces

end

end Papers.GomesUcer2026
