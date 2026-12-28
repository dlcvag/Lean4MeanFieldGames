/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderLinear
import AnalysisBase.BoundedVariation.CylinderSobolevBridge

/-!
# Time traces of the product with a continuous function of time

If `u` has averaged `L¹` time traces `a`, `b` at `t = 0` and `t = T` and `χ` is continuous, then
`χ(t) u` has traces `χ(0) a` and `χ(T) b`.

The proof of the averaged limit uses only continuity of `χ` at the face and
`‖u(t,·)‖₁ ≤ ‖u(t,·) - a‖₁ + ‖a‖₁`.

* `AnalysisBase.BoundedVariation.tendsto_average_of_dominated`: an averaged limit from a pointwise
  domination by a quantity whose average tends to zero.
* `AnalysisBase.BoundedVariation.HasTimeTraces.mulTime`.
-/

set_option autoImplicit false

open MeasureTheory Filter Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- **Averages from a domination.** Suppose `G ≤ (K + η) D + η A` on `S r` for `r` small, for every
`η > 0`, and the averages of `D` over `S r` tend to zero. Then the averages of `G` tend to zero. -/
theorem tendsto_average_of_dominated {S : ℝ → Set ℝ} {D G : ℝ → ℝ} {K A : ℝ} (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hD0 : ∀ t, 0 ≤ D t) (hG0 : ∀ t, 0 ≤ G t)
    (hS : ∀ r, 0 < r → volume.real (S r) = r) (hfin : ∀ r, 0 < r → volume (S r) < ⊤)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hDint : ∀ r, 0 < r → r < T₀ → IntegrableOn D (S r))
    (hDlim : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r, D t) (𝓝[>] 0) (𝓝 0))
    (hdom : ∀ η > 0, ∃ δ > 0, ∀ r, 0 < r → r < δ →
      ∀ᵐ t ∂volume.restrict (S r), G t ≤ (K + η) * D t + η * A) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r, G t) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := min 1 (ε / (2 * (K + 1 + A))) with hη
  have hKA : 0 < K + 1 + A := by linarith
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / (2 * (K + 1 + A)) := min_le_right _ _
  obtain ⟨δ₁, hδ₁, h₁⟩ := hdom η hηpos
  rw [Metric.tendsto_nhdsWithin_nhds] at hDlim
  obtain ⟨δ₂, hδ₂, h₂⟩ := hDlim η hηpos
  refine ⟨min (min δ₁ δ₂) T₀, lt_min (lt_min hδ₁ hδ₂) ?_, fun r hr hrδ => ?_⟩
  · exact hT₀
  have hr0 : 0 < r := hr
  have hrd : r < min (min δ₁ δ₂) T₀ := by simpa [Real.dist_eq, abs_of_pos hr0] using hrδ
  have hr1 : r < δ₁ := (hrd.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hr2 : dist r 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact (hrd.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hrT : r < T₀ := hrd.trans_le (min_le_right _ _)
  have hD := h₂ hr hr2
  rw [Real.dist_eq, sub_zero] at hD
  have hDnn : 0 ≤ r⁻¹ * ∫ t in S r, D t :=
    mul_nonneg (inv_nonneg.mpr hr0.le) (integral_nonneg hD0)
  rw [abs_of_nonneg hDnn] at hD
  have hint : ∫ t in S r, G t ≤ (K + η) * (∫ t in S r, D t) + η * A * r := by
    have hup : IntegrableOn (fun t => (K + η) * D t + η * A) (S r) :=
      ((hDint r hr0 hrT).const_mul _).add (integrableOn_const (hfin r hr0).ne)
    have := integral_mono_of_nonneg (μ := volume.restrict (S r)) (f := G)
      (g := fun t => (K + η) * D t + η * A) (Eventually.of_forall hG0) hup (h₁ r hr0 hr1)
    refine this.trans (le_of_eq ?_)
    have hfm : IsFiniteMeasure (volume.restrict (S r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin r hr0⟩
    rw [integral_add ((hDint r hr0 hrT).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul]
    have : (volume.restrict (S r)).real univ = r := by
      rw [Measure.real, Measure.restrict_apply_univ]
      exact hS r hr0
    rw [this]
    ring
  have hGnn : 0 ≤ r⁻¹ * ∫ t in S r, G t :=
    mul_nonneg (inv_nonneg.mpr hr0.le) (integral_nonneg hG0)
  have hfinal : r⁻¹ * ∫ t in S r, G t ≤ (K + η) * (r⁻¹ * ∫ t in S r, D t) + η * A := by
    calc r⁻¹ * ∫ t in S r, G t ≤ r⁻¹ * ((K + η) * (∫ t in S r, D t) + η * A * r) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hr0.le)
      _ = (K + η) * (r⁻¹ * ∫ t in S r, D t) + η * A := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hGnn]
  have h3 : (K + η) * (r⁻¹ * ∫ t in S r, D t) ≤ (K + 1) * η := by
    calc (K + η) * (r⁻¹ * ∫ t in S r, D t) ≤ (K + 1) * (r⁻¹ * ∫ t in S r, D t) :=
          mul_le_mul_of_nonneg_right (by linarith) hDnn
      _ ≤ (K + 1) * η := mul_le_mul_of_nonneg_left hD.le (by linarith)
  have h4 : η * (K + 1 + A) ≤ ε / 2 := by
    calc η * (K + 1 + A) ≤ ε / (2 * (K + 1 + A)) * (K + 1 + A) :=
          mul_le_mul_of_nonneg_right hη2 hKA.le
      _ = ε / 2 := by field_simp
  nlinarith [hfinal, h3, h4]

section Face

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ} {a : UnitAddTorus (Fin d) → ℝ}

/-- **The averaged trace of `χ(t) u` at one face.** -/
theorem trace_mul_face {χ : ℝ → ℝ} (hχ : Continuous χ) (hT : 0 < T)
    (hu : Integrable u (cylinderMeasure d T)) (ha : Integrable a (torusMeasure d))
    {S : ℝ → Set ℝ} {t0 : ℝ} (hSm : ∀ r, 0 < r → MeasurableSet (S r))
    (hS : ∀ r, 0 < r → volume.real (S r) = r)
    (hfin : ∀ r, 0 < r → volume (S r) < ⊤)
    (hsub : ∀ r, 0 < r → r < T → S r ⊆ Ioo 0 T)
    (hnear : ∀ r, 0 < r → ∀ t ∈ S r, |t - t0| < r)
    (hlim : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r, ∫ x, |u (t, x) - a x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in S r, ∫ x, |χ t * u (t, x) - χ t0 * a x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) := by
  have hau : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => a z.2) (cylinderMeasure d T) :=
    Integrable.comp_snd ha _
  have w1 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => |u z - a z.2|)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := (hu.sub hau).abs
  have F1 := w1.integral_prod_left
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hu
  have s1 := w1.prod_right_ae
  have s2 := hu'.prod_right_ae
  refine tendsto_average_of_dominated (K := |χ t0|) (A := ∫ x, |a x| ∂torusMeasure d)
    (D := fun t => ∫ x, |u (t, x) - a x| ∂torusMeasure d) (T₀ := T) (abs_nonneg _)
    (integral_nonneg fun x => abs_nonneg _) (fun t => integral_nonneg fun x => abs_nonneg _)
    (fun t => integral_nonneg fun x => abs_nonneg _) hS hfin hT ?_ hlim ?_
  · intro r hr hrT
    exact F1.mono_measure (Measure.restrict_mono (hsub r hr hrT) le_rfl)
  · intro η hη
    obtain ⟨δ, hδ, hδχ⟩ := Metric.continuous_iff.mp hχ t0 η hη
    refine ⟨min δ T, lt_min hδ hT, fun r hr hrδ => ?_⟩
    have hrδ' : r < δ := hrδ.trans_le (min_le_left _ _)
    have hrT : r < T := hrδ.trans_le (min_le_right _ _)
    have hae := ae_restrict_of_ae_restrict_of_subset (hsub r hr hrT) (s1.and s2)
    filter_upwards [hae, ae_restrict_mem (hSm r hr)] with t ht htS
    obtain ⟨ht1, ht2⟩ := ht
    have hct : |χ t - χ t0| ≤ η := by
      have := hδχ t (by rw [Real.dist_eq]; exact (hnear r hr t htS).trans hrδ')
      rw [Real.dist_eq] at this; exact this.le
    have hU : ∫ x, |u (t, x)| ∂torusMeasure d ≤
        (∫ x, |u (t, x) - a x| ∂torusMeasure d) + ∫ x, |a x| ∂torusMeasure d := by
      rw [← integral_add ht1 ha.abs]
      refine integral_mono ht2.abs (ht1.add ha.abs) (fun x => ?_)
      have := abs_sub_abs_le_abs_sub (u (t, x)) (a x)
      linarith
    have hG : ∫ x, |χ t * u (t, x) - χ t0 * a x| ∂torusMeasure d ≤
        |χ t0| * (∫ x, |u (t, x) - a x| ∂torusMeasure d) +
          |χ t - χ t0| * ∫ x, |u (t, x)| ∂torusMeasure d := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (ht1.const_mul _) (ht2.abs.const_mul _)]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
        ((ht1.const_mul _).add (ht2.abs.const_mul _)) (Eventually.of_forall fun x => ?_)
      have e : χ t * u (t, x) - χ t0 * a x =
          χ t0 * (u (t, x) - a x) + (χ t - χ t0) * u (t, x) := by ring
      show |χ t * u (t, x) - χ t0 * a x| ≤ _
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hct
      (integral_nonneg (μ := torusMeasure d) fun x => abs_nonneg (u (t, x)))
    have h2 := mul_le_mul_of_nonneg_left hU hη.le
    linarith

/-- **Time traces of `χ(t) u`.** If `u` has averaged traces `a`, `b` and `χ` is continuous, then
`χ(t) u` has averaged traces `χ(0) a` and `χ(T) b`. -/
theorem HasTimeTraces.mulTime {b : UnitAddTorus (Fin d) → ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ)
    (h : HasTimeTraces T u a b) :
    HasTimeTraces T (fun z => χ z.1 * u z) (fun x => χ 0 * a x) (fun x => χ T * b x) := by
  obtain ⟨hT, hu, ha, hb, h0, hT0⟩ := h
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hχ.continuousOn
  have hslab : ∀ᵐ z ∂cylinderMeasure d T, ‖χ z.1‖ ≤ L := by
    have := measure_eq_zero_iff_ae_notMem.mp (cylinderMeasure_compl_openCylinder d T)
    filter_upwards [this] with z hz
    have hz' : z ∈ openCylinder d T := not_not.mp hz
    exact hL _ ⟨hz'.1.1.le, hz'.1.2.le⟩
  refine ⟨hT, hu.bdd_mul (hχ.comp continuous_fst).aestronglyMeasurable hslab,
    ha.const_mul _, hb.const_mul _, ?_, ?_⟩
  · refine trace_mul_face (S := fun r => Ioo 0 r) (t0 := 0) hχ hT hu ha
      (fun r _ => measurableSet_Ioo)
      (fun r hr => by simp [Measure.real, Real.volume_Ioo, hr.le])
      (fun r _ => by simp [Real.volume_Ioo])
      (fun r hr hrT => Ioo_subset_Ioo le_rfl hrT.le)
      (fun r hr t ht => by rw [sub_zero, abs_of_pos ht.1]; exact ht.2) h0
  · refine trace_mul_face (S := fun r => Ioo (T - r) T) (t0 := T) hχ hT hu hb
      (fun r _ => measurableSet_Ioo)
      (fun r hr => by simp [Measure.real, Real.volume_Ioo, hr.le])
      (fun r _ => by simp [Real.volume_Ioo])
      (fun r hr hrT => Ioo_subset_Ioo (by linarith) le_rfl)
      (fun r hr t ht => by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]) hT0

end Face

end

end AnalysisBase.BoundedVariation
