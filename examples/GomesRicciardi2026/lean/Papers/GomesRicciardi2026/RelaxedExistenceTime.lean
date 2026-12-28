/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedSmooth

/-!
# Fundamental theorem of calculus in time for `C¹` pairs (packet P9, a priori bounds)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

The elementary identities behind the a priori bounds of `pro:ex_relax` (1866–1932):

* `C1Cyl.integral_dt_slice`: `∫_t^T v_t(s,x) ds = v(T,x) - v(t,x)`;
* `C1Cyl.integral_weight_dt`: `∫∫ ψ(x) v_t = ∫ ψ(x)(v(T,x) - v(0,x)) dx` for a bounded measurable
  weight `ψ` (the weight is the indicator of `A_n = {v^n(0) ≥ 0}` in the paper);
* `C1Cyl.integral_abs_val_le`: `∫∫ |v| ≤ T (∫ |v(T)| + ∫∫ |v_t|)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- **FTC along a vertical line**: `∫_t^T v_t(s,x) ds = v(T,x) - v(t,x)` for `x ∈ Ω`,
`0 ≤ t ≤ T`. -/
theorem C1Cyl.integral_dt_slice (hT : 0 < T) (v : C1Cyl a b T) {x : Point N}
    (hx : x ∈ boxOpen a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ s in Ioo t T, v.dt (s, x) = v.val (T, x) - v.val (t, x) := by
  have hxc : x ∈ Icc a b := by rw [← boxClosed_eq_Icc]; exact boxOpen_subset a b hx
  have hct : Continuous fun s : ℝ => ((s, x) : SpaceTime N) :=
    continuous_id.prodMk continuous_const
  have hmem : ∀ s ∈ Icc t T, ((s, x) : SpaceTime N) ∈ Icc 0 T ×ˢ Icc a b :=
    fun s hs => ⟨⟨ht.1.trans hs.1, hs.2⟩, hxc⟩
  have hF : ContinuousOn (fun s => v.val (s, x)) (Icc t T) :=
    v.continuousOn_val_Icc.comp hct.continuousOn hmem
  have hf' : ContinuousOn (fun s => v.dt (s, x)) (Icc t T) :=
    v.continuousOn_dt_Icc.comp hct.continuousOn hmem
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hF
    (fun s hs => v.hasDerivAt_time ⟨⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩, hx⟩)
    (hf'.intervalIntegrable_of_Icc ht.2)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2]
  exact h

/-- Integrability of the continuous `v_t` on the product `(0,T) × Ω`. -/
theorem C1Cyl.integrable_dt_prod (v : C1Cyl a b T) :
    Integrable v.dt ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
  AnalysisBase.Domains.integrable_slab_of_continuousOn a b (s := 0) (t := T)
    v.continuousOn_dt_Icc

/-- **Weighted time integral**: for a bounded measurable `ψ` on the box,
`∫∫ ψ(x) v_t dz = ∫ ψ(x) (v(T,x) - v(0,x)) dx`. -/
theorem C1Cyl.integral_weight_dt (hT : 0 < T) (v : C1Cyl a b T) {ψ : Point N → ℝ}
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∫ z, ψ z.2 * v.dt z ∂(cylMeasure a b T) =
      ∫ x, ψ x * (v.val (T, x) - v.val (0, x)) ∂(boxMeasure a b) := by
  have hcm : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  rw [hcm]
  have hI : Integrable (fun z : SpaceTime N => ψ z.2 * v.dt z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
    have := v.integrable_dt_prod.mul_bdd (c := B) (hψ.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB z.2)
    simpa [mul_comm] using this
  rw [integral_prod_symm _ hI]
  refine integral_congr_ae ?_
  filter_upwards [ae_boxOpen a b] with x hx
  have h0 := v.integral_dt_slice hT hx (t := 0) ⟨le_rfl, hT.le⟩
  simp only [integral_const_mul] at *
  rw [h0]

/-- **`L¹` bound of the values by the terminal values and the time derivative**:
`∫∫ |v| ≤ T (∫ |v(T)| + ∫∫ |v_t|)`. -/
theorem C1Cyl.integral_abs_val_le (hT : 0 < T) (v : C1Cyl a b T) :
    ∫ z, |v.val z| ∂(cylMeasure a b T) ≤
      T * ((∫ x, |v.val (T, x)| ∂(boxMeasure a b)) + ∫ z, |v.dt z| ∂(cylMeasure a b T)) := by
  have hcm : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  have hdtI : Integrable (fun z : SpaceTime N => |v.dt z|) (cylMeasure a b T) := by
    rw [hcm]; exact v.integrable_dt_prod.abs
  set Bf : Point N → ℝ := fun x => |v.val (T, x)| + ∫ s in Ioo 0 T, |v.dt (s, x)| with hBf
  have hvT : Integrable (fun x => |v.val (T, x)|) (boxMeasure a b) :=
    (AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      (v.continuousOn_val_Icc.comp (Continuous.prodMk_right T).continuousOn
        (fun x hx => ⟨⟨hT.le, le_rfl⟩, hx⟩))).abs
  have hint : Integrable (fun x => ∫ s in Ioo 0 T, |v.dt (s, x)|) (boxMeasure a b) := by
    have h := hdtI
    rw [hcm] at h
    exact h.integral_prod_right
  have hBfI : Integrable Bf (boxMeasure a b) := hvT.add hint
  -- pointwise bound
  have hpt : ∀ᵐ z ∂(cylMeasure a b T), |v.val z| ≤ Bf z.2 := by
    have hae : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
      ae_restrict_mem (measurableSet_cylinder a b T)
    filter_upwards [hae] with z hz
    have ht : z.1 ∈ Icc (0 : ℝ) T := ⟨hz.1.1.le, hz.1.2.le⟩
    have h1 := v.integral_dt_slice hT hz.2 ht
    have hvz : v.val z = v.val (T, z.2) - ∫ s in Ioo z.1 T, v.dt (s, z.2) := by
      rw [h1]; ring
    have hmono : ∫ s in Ioo z.1 T, |v.dt (s, z.2)| ≤ ∫ s in Ioo 0 T, |v.dt (s, z.2)| := by
      have hxc : z.2 ∈ Icc a b := by
        rw [← boxClosed_eq_Icc]; exact boxOpen_subset a b hz.2
      have hct : Continuous fun s : ℝ => ((s, z.2) : SpaceTime N) :=
        continuous_id.prodMk continuous_const
      have hcont : ContinuousOn (fun s => |v.dt (s, z.2)|) (Icc 0 T) :=
        (v.continuousOn_dt_Icc.comp hct.continuousOn
          (fun s hs => ⟨hs, hxc⟩)).abs
      refine setIntegral_mono_set ?_ ?_ ?_
      · exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      · exact Eventually.of_forall fun s => abs_nonneg _
      · exact (Ioo_subset_Ioo_left hz.1.1.le).eventuallyLE
    calc |v.val z| = |v.val (T, z.2) - ∫ s in Ioo z.1 T, v.dt (s, z.2)| := by rw [← hvz]
      _ ≤ |v.val (T, z.2)| + |∫ s in Ioo z.1 T, v.dt (s, z.2)| := abs_sub _ _
      _ ≤ |v.val (T, z.2)| + ∫ s in Ioo z.1 T, |v.dt (s, z.2)| := by
          gcongr; exact abs_integral_le_integral_abs
      _ ≤ Bf z.2 := by simp only [hBf]; linarith
  have hQ : Integrable (fun z => |v.val z|) (cylMeasure a b T) :=
    (AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      v.continuousOn_val_Icc).abs
  have hBQ : Integrable (fun z : SpaceTime N => Bf z.2) (cylMeasure a b T) := by
    rw [hcm]; exact hBfI.comp_snd _
  have h1 := integral_mono_ae hQ hBQ hpt
  have h2 : ∫ z, Bf z.2 ∂(cylMeasure a b T) = T * ∫ x, Bf x ∂(boxMeasure a b) := by
    rw [hcm, integral_fun_snd]
    simp [Measure.real, Real.volume_Ioo, hT.le]
  have h3 : ∫ x, Bf x ∂(boxMeasure a b) =
      (∫ x, |v.val (T, x)| ∂(boxMeasure a b)) + ∫ z, |v.dt z| ∂(cylMeasure a b T) := by
    simp only [hBf]
    rw [integral_add hvT hint, hcm]
    congr 1
    exact (integral_prod_symm (fun z : SpaceTime N => |v.dt z|) v.integrable_dt_prod.abs).symm
  rw [h2, h3] at h1
  exact h1

end GomesRicciardiChallenge
end
