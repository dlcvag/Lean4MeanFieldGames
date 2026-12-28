/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderTimeGreen

/-!
# Uniqueness of one-sided interior traces on the periodic cylinder

`trace_unique_aux` (in `CylinderTimeGreen`) needs the averaging sets `J r` to lie in `(0,T)` for
every `r < T`, which fails for `J r = (s - r, s)` at an interior time `s`. Here the sets are only
required to lie in `(0,T)` for small `r`.

* `AnalysisBase.BoundedVariation.trace_unique_local`: two averaged `L¹` limits along sets `J r`
  agree almost everywhere.
* `AnalysisBase.BoundedVariation.leftTrace_unique`, `rightTrace_unique`: the averaged left (right)
  trace of `u` at `s ∈ (0,T)` is unique almost everywhere.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}

/-- Averaged `L¹` limits along measurable sets `J r ⊆ (0,T)` of measure `r` (for small `r`) are
unique almost everywhere. -/
theorem trace_unique_local (hu : Integrable u (cylinderMeasure d T))
    {f f' : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d))
    (hf' : Integrable f' (torusMeasure d)) (J : ℝ → Set ℝ)
    (hJ : ∀ᶠ r in 𝓝[>] (0 : ℝ), MeasurableSet (J r) ∧ J r ⊆ Ioo 0 T ∧ volume.real (J r) = r)
    (hav : Tendsto (fun r => r⁻¹ * ∫ t in J r, ∫ x, |u (t, x) - f x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0))
    (hav' : Tendsto (fun r => r⁻¹ * ∫ t in J r, ∫ x, |u (t, x) - f' x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0)) :
    f =ᵐ[torusMeasure d] f' := by
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hu
  have hsec : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => u (t, x)) (torusMeasure d) := hu'.prod_right_ae
  have hgint : ∀ c : UnitAddTorus (Fin d) → ℝ, Integrable c (torusMeasure d) →
      Integrable (fun t => ∫ x, |u (t, x) - c x| ∂torusMeasure d) (volume.restrict (Ioo 0 T)) := by
    intro c hc
    have h : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => |u z - c z.2|)
        ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) :=
      (hu'.sub (hc.comp_snd _)).abs
    exact h.integral_prod_left
  set X : ℝ := ∫ x, |f x - f' x| ∂torusMeasure d with hX
  have hX0 : 0 ≤ X := integral_nonneg fun x => abs_nonneg _
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), X ≤
      r⁻¹ * (∫ t in J r, ∫ x, |u (t, x) - f x| ∂torusMeasure d) +
        r⁻¹ * ∫ t in J r, ∫ x, |u (t, x) - f' x| ∂torusMeasure d := by
    filter_upwards [hJ, self_mem_nhdsWithin] with r ⟨hJm, hJs, hJv⟩ hr
    have hr0 : (0 : ℝ) < r := hr
    have hpt : ∀ᵐ t ∂(volume.restrict (J r)), X ≤
        (∫ x, |u (t, x) - f x| ∂torusMeasure d) + ∫ x, |u (t, x) - f' x| ∂torusMeasure d := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hJs hsec] with t hts
      have h1 : Integrable (fun x => |u (t, x) - f x|) (torusMeasure d) := (hts.sub hf).abs
      have h2 : Integrable (fun x => |u (t, x) - f' x|) (torusMeasure d) := (hts.sub hf').abs
      rw [← integral_add h1 h2]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (h1.add h2)
        (Eventually.of_forall fun x => ?_)
      have := abs_sub (u (t, x) - f' x) (u (t, x) - f x)
      have e : u (t, x) - f' x - (u (t, x) - f x) = f x - f' x := by ring
      rw [e] at this
      change |f x - f' x| ≤ |u (t, x) - f x| + |u (t, x) - f' x|
      rw [add_comm]
      exact this
    have hfin : volume (J r) ≠ ∞ := measure_ne_top_of_subset hJs (by simp [Real.volume_Ioo])
    have hsumI : IntegrableOn (fun t => (∫ x, |u (t, x) - f x| ∂torusMeasure d) +
        ∫ x, |u (t, x) - f' x| ∂torusMeasure d) (J r) :=
      (IntegrableOn.mono_set (hgint f hf) hJs).add (IntegrableOn.mono_set (hgint f' hf') hJs)
    have hI := setIntegral_mono_ae_restrict (integrableOn_const hfin) hsumI hpt
    rw [setIntegral_const, hJv, smul_eq_mul,
      integral_add (IntegrableOn.mono_set (hgint f hf) hJs)
        (IntegrableOn.mono_set (hgint f' hf') hJs)] at hI
    rw [← mul_add]
    rw [inv_mul_eq_div, le_div_iff₀ hr0, mul_comm]
    exact hI
  have hle : X ≤ 0 + 0 := ge_of_tendsto (hav.add hav') hbound
  have hX00 : X = 0 := le_antisymm (by linarith) hX0
  have hzero : (fun x => |f x - f' x|) =ᵐ[torusMeasure d] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) (hf.sub hf').abs).mp hX00
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- The averaged `L¹` left trace of `u` at an interior time `s ∈ (0,T)` is unique a.e. -/
theorem leftTrace_unique (hu : Integrable u (cylinderMeasure d T)) {s : ℝ} (hs : s ∈ Ioo 0 T)
    {f f' : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d))
    (hf' : Integrable f' (torusMeasure d))
    (hav : Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo (s - r) s, ∫ x, |u (t, x) - f x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0))
    (hav' : Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo (s - r) s, ∫ x, |u (t, x) - f' x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0)) :
    f =ᵐ[torusMeasure d] f' := by
  refine trace_unique_local hu hf hf' (fun r => Ioo (s - r) s) ?_ hav hav'
  filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
  exact ⟨measurableSet_Ioo, Ioo_subset_Ioo (by linarith [hr.2]) hs.2.le,
    by simp [measureReal_def, Real.volume_Ioo, hr.1.le]⟩

/-- The averaged `L¹` right trace of `u` at an interior time `s ∈ (0,T)` is unique a.e. -/
theorem rightTrace_unique (hu : Integrable u (cylinderMeasure d T)) {s : ℝ} (hs : s ∈ Ioo 0 T)
    {f f' : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d))
    (hf' : Integrable f' (torusMeasure d))
    (hav : Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo s (s + r), ∫ x, |u (t, x) - f x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0))
    (hav' : Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo s (s + r), ∫ x, |u (t, x) - f' x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0)) :
    f =ᵐ[torusMeasure d] f' := by
  refine trace_unique_local hu hf hf' (fun r => Ioo s (s + r)) ?_ hav hav'
  have : Ioo (0 : ℝ) (T - s) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith [hs.2])
  filter_upwards [this] with r hr
  exact ⟨measurableSet_Ioo, Ioo_subset_Ioo hs.1.le (by linarith [hr.2]),
    by simp [measureReal_def, Real.volume_Ioo, hr.1.le]⟩

end

end AnalysisBase.BoundedVariation
