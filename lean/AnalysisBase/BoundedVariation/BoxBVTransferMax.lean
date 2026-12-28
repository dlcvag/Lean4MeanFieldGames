/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPullbackBV
import AnalysisBase.BoundedVariation.BoxBVPeriodicTraces
import AnalysisBase.BoundedVariation.CylinderBVMax
import AnalysisBase.BoundedVariation.CylinderBVMaxLower
import AnalysisBase.BoundedVariation.CylinderBVMaxSpace

/-!
# Transfer to the box: the maximum of two `HasBoxBV` functions

The maximum of two functions with the box structure again has the box structure. The proof is the
transfer: extend both functions evenly (`hasAnisotropicBV_ext`, `hasTimeTraces_ext`), take the
maximum on the torus cylinder (`HasAnisotropicBV.max_exists`), and pull back to the box
(`hasBoxBV_pullBack`). The traces of the maximum are the maxima of the traces.

* `HasBoxBV.congr`: the structure only depends on the data up to null sets.
* `HasTimeTraces.max`: the averaged traces of a maximum on the torus cylinder.
* `HasBoxBV.exists_max`: the maximum of two `HasBoxBV` functions is `HasBoxBV`, with gradient
  `boxMaxGrad` (that of the larger function) and traces the maxima of the traces.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Congr

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u u' : ℝ × (Fin N → ℝ) → ℝ}
  {g g' : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 u0' uEnd uEnd' : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ}

/-- **The box structure only depends on the data up to null sets**: `u`, `g` almost everywhere
on the cylinder, the traces almost everywhere on the box. -/
theorem HasBoxBV.congr (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (hu : u =ᵐ[boxCylinderMeasure a b T] u')
    (hg : ∀ i, (fun z => g z i) =ᵐ[boxCylinderMeasure a b T] fun z => g' z i)
    (h0 : u0 =ᵐ[boxMeasure a b] u0') (hE : uEnd =ᵐ[boxMeasure a b] uEnd') :
    HasBoxBV a b T u' g' τ u0' uEnd' uLat := by
  refine ⟨h.integrable_u.congr hu, fun i => (h.integrable_g i).congr (hg i), h.carried,
    h.integrable_u0.congr h0, h.integrable_uEnd.congr hE, h.integrable_uLat, fun φ hφ => ?_,
    fun φ hφ i => ?_⟩
  · have := h.green_time φ hφ
    have e1 : ∫ z, u' z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T =
        ∫ z, u z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T :=
      integral_congr_ae (hu.mono fun z hz => by simp [hz])
    have e2 : ∫ x, uEnd' x * φ (T, x) ∂boxMeasure a b = ∫ x, uEnd x * φ (T, x) ∂boxMeasure a b :=
      integral_congr_ae (hE.mono fun z hz => by simp [hz])
    have e3 : ∫ x, u0' x * φ (0, x) ∂boxMeasure a b = ∫ x, u0 x * φ (0, x) ∂boxMeasure a b :=
      integral_congr_ae (h0.mono fun z hz => by simp [hz])
    rw [e1, e2, e3]; exact this
  · have := h.green_space φ hφ i
    have e1 : ∫ z, (u' z * fderiv ℝ φ z (0, Pi.single i 1) + g' z i * φ z)
        ∂boxCylinderMeasure a b T = ∫ z, (u z * fderiv ℝ φ z (0, Pi.single i 1) + g z i * φ z)
        ∂boxCylinderMeasure a b T :=
      integral_congr_ae ((hu.and (hg i)).mono fun z hz => by
        simp only [← hz.1, ← hz.2])
    rw [e1]; exact this

end Congr

section MaxTraces

variable {d : ℕ} {T : ℝ} {u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
  {a₁ a₂ b₁ b₂ : UnitAddTorus (Fin d) → ℝ}

theorem abs_max_sub_max_le (p q p' q' : ℝ) : |max p q - max p' q'| ≤ |p - p'| + |q - q'| := by
  have key : ∀ p q p' q' : ℝ, max p q - max p' q' ≤ |p - p'| + |q - q'| := fun p q p' q' => by
    refine sub_le_iff_le_add.2 (max_le ?_ ?_)
    · have := le_abs_self (p - p'); have := le_max_left p' q'; have := abs_nonneg (q - q')
      linarith
    · have := le_abs_self (q - q'); have := le_max_right p' q'; have := abs_nonneg (p - p')
      linarith
  rw [abs_le]
  refine ⟨?_, key p q p' q'⟩
  have := key p' q' p q
  rw [abs_sub_comm p' p, abs_sub_comm q' q] at this
  linarith

/-- The difference of an integrable function on the cylinder and a trace is integrable on the
product, with integrable slices. -/
theorem integrable_sub_trace {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {a : UnitAddTorus (Fin d) → ℝ} (hu : Integrable u (cylinderMeasure d T))
    (ha : Integrable a (torusMeasure d)) :
    Integrable (fun z : ℝ × UnitAddTorus (Fin d) => u z - a z.2)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := by
  have hcyl : cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d) := rfl
  rw [← hcyl]
  refine hu.sub ?_
  rw [hcyl]
  simpa using (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 T))).mul_prod ha

/-- The slab estimate for a maximum. -/
theorem slab_max_le (hu₁ : Integrable u₁ (cylinderMeasure d T))
    (hu₂ : Integrable u₂ (cylinderMeasure d T)) (ha₁ : Integrable a₁ (torusMeasure d))
    (ha₂ : Integrable a₂ (torusMeasure d)) {S : Set ℝ} (hS : S ⊆ Ioo 0 T) :
    ∫ t in S, ∫ x, |max (u₁ (t, x)) (u₂ (t, x)) - max (a₁ x) (a₂ x)| ∂torusMeasure d ≤
      (∫ t in S, ∫ x, |u₁ (t, x) - a₁ x| ∂torusMeasure d) +
        ∫ t in S, ∫ x, |u₂ (t, x) - a₂ x| ∂torusMeasure d := by
  have hI : ∀ (u : ℝ × UnitAddTorus (Fin d) → ℝ) (a : UnitAddTorus (Fin d) → ℝ),
      Integrable u (cylinderMeasure d T) → Integrable a (torusMeasure d) →
      Integrable (fun t => ∫ x, |u (t, x) - a x| ∂torusMeasure d) (volume.restrict S) :=
    fun u a hu ha => by
    have := (integrable_sub_trace hu ha).integral_norm_prod_left
    simp only [Real.norm_eq_abs] at this
    have h2 := this.restrict (s := S)
    rwa [Measure.restrict_restrict_of_subset hS] at h2
  have hP : ∀ (u : ℝ × UnitAddTorus (Fin d) → ℝ) (a : UnitAddTorus (Fin d) → ℝ),
      Integrable u (cylinderMeasure d T) → Integrable a (torusMeasure d) →
      ∀ᵐ t ∂(volume.restrict S), Integrable (fun x => |u (t, x) - a x|) (torusMeasure d) :=
    fun u a hu ha => by
    have := (integrable_sub_trace hu ha).prod_right_ae
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        Integrable (fun x => |u (t, x) - a x|) (torusMeasure d) :=
      this.mono fun t ht => ht.abs
    exact ae_restrict_of_ae_restrict_of_subset hS h2
  rw [← integral_add (hI u₁ a₁ hu₁ ha₁) (hI u₂ a₂ hu₂ ha₂)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg fun x =>
    abs_nonneg _) ((hI u₁ a₁ hu₁ ha₁).add (hI u₂ a₂ hu₂ ha₂)) ?_
  filter_upwards [hP u₁ a₁ hu₁ ha₁, hP u₂ a₂ hu₂ ha₂] with t h1 h2
  rw [← integral_add h1 h2]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
    (h1.add h2) (Eventually.of_forall fun x => ?_)
  exact abs_max_sub_max_le _ _ _ _

/-- **The averaged traces of a maximum are the maxima of the averaged traces.** -/
theorem HasTimeTraces.max (h₁ : HasTimeTraces T u₁ a₁ b₁) (h₂ : HasTimeTraces T u₂ a₂ b₂) :
    HasTimeTraces T (fun z => max (u₁ z) (u₂ z)) (fun x => max (a₁ x) (a₂ x))
      (fun x => max (b₁ x) (b₂ x)) := by
  obtain ⟨hT, hu₁, ha₁, hb₁, hal₁, hbl₁⟩ := h₁
  obtain ⟨-, hu₂, ha₂, hb₂, hal₂, hbl₂⟩ := h₂
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 T := Ioo_mem_nhdsGT hT
  refine ⟨hT, hu₁.sup hu₂, ha₁.sup ha₂, hb₁.sup hb₂, ?_, ?_⟩
  · have hsum := hal₁.add hal₂
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
    · filter_upwards [hev] with r hr
      exact mul_nonneg (inv_nonneg.2 hr.1.le) (integral_nonneg fun t => integral_nonneg fun x =>
        abs_nonneg _)
    · filter_upwards [hev] with r hr
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (slab_max_le hu₁ hu₂ ha₁ ha₂
        (Ioo_subset_Ioo le_rfl hr.2.le)) (inv_nonneg.2 hr.1.le)
  · have hsum := hbl₁.add hbl₂
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
    · filter_upwards [hev] with r hr
      exact mul_nonneg (inv_nonneg.2 hr.1.le) (integral_nonneg fun t => integral_nonneg fun x =>
        abs_nonneg _)
    · filter_upwards [hev] with r hr
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (slab_max_le hu₁ hu₂ hb₁ hb₂
        (Ioo_subset_Ioo (by linarith [hr.2]) le_rfl)) (inv_nonneg.2 hr.1.le)

end MaxTraces

section Max

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}
  {u₁ u₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ} {g₁ g₂ : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {τ₁ τ₂ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))}
  {u0₁ u0₂ uEnd₁ uEnd₂ : (Fin (n + 1) → ℝ) → ℝ} {uLat₁ uLat₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ}

/-- The gradient of the maximum on the box cylinder: `g₁` where `u₂ < u₁` and `g₂` elsewhere. -/
def boxMaxGrad (u₁ u₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (g₁ g₂ : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
  fun z i => if u₂ z < u₁ z then g₁ z i else g₂ z i

theorem boxCellSign_zero (i : Fin (n + 1)) : boxCellSign (0 : Fin (n + 1) → SignType) i = 1 := rfl

/-- **Pull back of a maximum.** If `τm'` is a time measure of `max (ũ₁, ũ₂)` on the torus cylinder
(the extensions of two `HasBoxBV` functions), the maximum is `HasBoxBV` on the box with the time
measure `boxPullSigned τm'`, gradient `boxMaxGrad` and the maxima of the traces. -/
theorem HasBoxBV.pull_max (hlt : ∀ i, a i < b i) (hT : 0 < T)
    (h₁ : HasBoxBV a b T u₁ g₁ τ₁ u0₁ uEnd₁ uLat₁) (h₂ : HasBoxBV a b T u₂ g₂ τ₂ u0₂ uEnd₂ uLat₂)
    {τm' : SignedMeasure (ℝ × UnitAddTorus (Fin (n + 1)))}
    (hmax : HasAnisotropicBV T (fun z => max (boxExt a b u₁ z) (boxExt a b u₂ z))
      (maxGrad (boxExt a b u₁) (boxExt a b u₂) (boxExtGrad a b g₁) (boxExtGrad a b g₂)) τm') :
    ∃ uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ,
      HasBoxBV a b T (fun z => max (u₁ z) (u₂ z)) (boxMaxGrad u₁ u₂ g₁ g₂)
        (boxPullSigned a b τm') (fun x => max (u0₁ x) (u0₂ x))
        (fun x => max (uEnd₁ x) (uEnd₂ x)) uLat := by
  have htr := (h₁.hasTimeTraces_ext hlt hT).max (h₂.hasTimeTraces_ext hlt hT)
  obtain ⟨lat, hB⟩ := hasBoxBV_pullBack hlt hmax htr
  refine ⟨lat, hB.congr ?_ (fun i => ?_) ?_ ?_⟩
  · exact ae_mem_cell _ fun z hz => by
      simp only [boxPullFun, boxExt_cell hlt _ zero_mem_rightSigns hz.2]
  · refine ae_mem_cell _ fun z hz => ?_
    simp only [boxPullGrad, boxMaxGrad, maxGrad_apply, boxExt_cell hlt _ zero_mem_rightSigns hz.2,
      boxExtGrad_cell hlt _ zero_mem_rightSigns hz.2, boxCellSign_zero]
    have hP : 2 * (b i - a i) ≠ 0 := by linarith [hlt i]
    have hba : b i - a i ≠ 0 := (sub_pos.2 (hlt i)).ne'
    split_ifs <;> field_simp
  · exact (ae_restrict_iff' (measurableSet_boxOpen a b)).2 (Eventually.of_forall fun y hy => by
      simp only [boxPullTrace, boxExtTrace_cell hlt _ zero_mem_rightSigns hy])
  · exact (ae_restrict_iff' (measurableSet_boxOpen a b)).2 (Eventually.of_forall fun y hy => by
      simp only [boxPullTrace, boxExtTrace_cell hlt _ zero_mem_rightSigns hy])

/-- **The maximum of two functions with the box structure has the box structure** (the box form
of `HasAnisotropicBV.max_exists`; `gap:maximum`). The gradient is `boxMaxGrad` and the traces are
the maxima of the traces. -/
theorem HasBoxBV.exists_max (hlt : ∀ i, a i < b i) (hT : 0 < T)
    (h₁ : HasBoxBV a b T u₁ g₁ τ₁ u0₁ uEnd₁ uLat₁) (h₂ : HasBoxBV a b T u₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    ∃ (τm : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))) (uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ),
      HasBoxBV a b T (fun z => max (u₁ z) (u₂ z)) (boxMaxGrad u₁ u₂ g₁ g₂) τm
        (fun x => max (u0₁ x) (u0₂ x)) (fun x => max (uEnd₁ x) (uEnd₂ x)) uLat := by
  obtain ⟨τm', hmax⟩ := HasAnisotropicBV.max_exists (h₁.hasAnisotropicBV_ext hlt hT)
    (h₂.hasAnisotropicBV_ext hlt hT)
  obtain ⟨lat, hB⟩ := HasBoxBV.pull_max hlt hT h₁ h₂ hmax
  exact ⟨_, lat, hB⟩

end Max

end

end AnalysisBase.BoundedVariation
