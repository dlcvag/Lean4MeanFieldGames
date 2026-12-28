/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.ConjugateOptimizer

/-!
# Coupling primitives

The primitive and endpoint statements follow the Gomes–Ricciardi variational toolkit plan,
G3 (paper lines 445–449, 617–621, 637–640 and 650–655). The value of the coupling
at zero is immaterial to its integral.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace AnalysisBase.Convex

private theorem coupling_norm_bound (f : ℝ → ℝ) (q C M : ℝ)
    (hq : 1 < q) (hC : 0 < C)
    (hbound : ∀ m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧
      f m ≤ C * (m ^ (q - 1) + 1)) {m : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ‖f m‖ ≤ C * (M ^ (q - 1) + 1) := by
  rw [Real.norm_eq_abs, abs_le]
  have hp := Real.rpow_nonneg hm.le (q - 1)
  have hPM := Real.rpow_nonneg (hm.le.trans hmM) (q - 1)
  have hb := hbound m hm
  constructor
  · have : 0 ≤ C⁻¹ * m ^ (q - 1) := mul_nonneg (inv_nonneg.mpr hC.le) hp
    nlinarith
  · have hr := Real.rpow_le_rpow hm.le hmM (show 0 ≤ q - 1 by linarith)
    nlinarith

private theorem coupling_integrable (f : ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C) (hcont : ContinuousOn f (Ioi 0))
    (hbound : ∀ m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧
      f m ≤ C * (m ^ (q - 1) + 1)) (m : ℝ) (hm : 0 ≤ m) :
    IntervalIntegrable f volume 0 m := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hm]
  refine (integrableOn_const (C := C * (m ^ (q - 1) + 1)) measure_Ioo_lt_top.ne).mono' ?_ ?_
  · exact (hcont.mono (fun _ (hx : _ ∈ Ioo 0 m) => hx.1)).aestronglyMeasurable measurableSet_Ioo
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      coupling_norm_bound f q C m hq hC hbound hx.1 hx.2.le

/-- The finite right limit of a monotone coupling is the boundary derivative of its primitive. -/
theorem coupling_endpoint (f : ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn f (Ioi 0)) (hmono : MonotoneOn f (Ioi 0))
    (hbound : ∀ m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧
      f m ≤ C * (m ^ (q - 1) + 1)) :
    ∃ a : ℝ, Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds a) ∧
      ∀ m, 0 ≤ m →
        HasDerivWithinAt (fun n => ∫ s in (0 : ℝ)..n, f s)
          (if m = 0 then a else f m) (Ici 0) m := by
  have hb : BddBelow (f '' Ioo 0 1) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    have := (hbound m hm.1).1
    have : 0 ≤ C⁻¹ * m ^ (q - 1) :=
      mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hm.1.le _)
    linarith [(hbound m hm.1).1]
  have ht := MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr zero_lt_one)
    (hmono.mono (fun _ hx => hx.1)) hb
  refine ⟨sInf (f '' Ioo 0 1), ht, ?_⟩
  intro m hm
  by_cases hm0 : m = 0
  · subst m
    simp only [ite_true]
    exact intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
      (IntervalIntegrable.refl) (hcont.stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0) (ht.mono_left inf_le_left)
  · simp only [hm0, ite_false]
    have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    exact (intervalIntegral.integral_hasDerivAt_right
      (coupling_integrable f q C hq hC hcont hbound m hm)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi _ hmpos)
      (hcont.continuousAt (Ioi_mem_nhds hmpos))).hasDerivWithinAt


private theorem primitive_power_bounds (f : ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C) (hcont : ContinuousOn f (Ioi 0))
    (hbound : ∀ m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧
      f m ≤ C * (m ^ (q - 1) + 1)) (m : ℝ) (hm : 0 ≤ m) :
    C⁻¹ * (m ^ q / q) - C * m ≤ ∫ s in (0 : ℝ)..m, f s ∧
      (∫ s in (0 : ℝ)..m, f s) ≤ C * (m ^ q / q + m) := by
  have hi := coupling_integrable f q C hq hC hcont hbound m hm
  have hr : IntervalIntegrable (fun s : ℝ => s ^ (q - 1)) volume 0 m :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have he : (∫ s in (0 : ℝ)..m, s ^ (q - 1)) = m ^ q / q := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp [sub_add_cancel, Real.zero_rpow (by linarith : q ≠ 0)]
  constructor
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hm
      ((hr.const_mul C⁻¹).sub intervalIntegrable_const) hi
      (fun x hx => (hbound x hx.1).1)
    simpa [intervalIntegral.integral_sub, hr.const_mul C⁻¹,
      intervalIntegrable_const, intervalIntegral.integral_const_mul, he, mul_comm] using h
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hm hi
      ((hr.add intervalIntegrable_const).const_mul C)
      (fun x hx => (hbound x hx.1).2)
    simpa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
      hr, intervalIntegrable_const, he] using h

/-- Growth and strict convexity of the coupling primitive, with no value at zero assumed. -/
theorem coupling_primitive {Z : Type*} (f : Z → ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C)
    (hcont : ∀ z, ContinuousOn (f z) (Ioi 0))
    (hmono : ∀ z, StrictMonoOn (f z) (Ioi 0))
    (hbound : ∀ z m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧
      f z m ≤ C * (m ^ (q - 1) + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z,
      StrictConvexOn ℝ (Ici 0) (fun m => ∫ s in (0 : ℝ)..m, f z s) ∧
      ∀ m, 0 ≤ m →
        IntervalIntegrable (f z) volume 0 m ∧
        K⁻¹ * m ^ q - K ≤ ∫ s in (0 : ℝ)..m, f z s ∧
        (∫ s in (0 : ℝ)..m, f z s) ≤ K * (m ^ q + 1) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let B : ℝ := (2 * C ^ 2) ^ (q / (q - 1)) / (q / (q - 1)) / (2 * C)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K : ℝ := 2 * C * q + B + C / q + C + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hCq : 0 ≤ C / q := by positivity
  have h2Cq : 0 ≤ 2 * C * q := by positivity
  have hKB : B ≤ K := by dsimp [K]; linarith
  have hKq : 2 * C * q ≤ K := by dsimp [K]; linarith
  have hKC : C / q + C ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK, fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨a, _, hd⟩ := coupling_endpoint (f z) q C hq hC
      (hcont z) (hmono z).monotoneOn (hbound z)
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
      (fun m hm => (hd m hm).continuousWithinAt)
    rw [interior_Ici]
    intro x hx y hy hxy
    have hdx : deriv (fun m => ∫ s in (0 : ℝ)..m, f z s) x = f z x := by
      have hx0 : x ≠ 0 := ne_of_gt hx
      exact ((hd x hx.le).hasDerivAt (Ici_mem_nhds hx)).deriv.trans (ite_eq_right hx0)
    have hdy : deriv (fun m => ∫ s in (0 : ℝ)..m, f z s) y = f z y := by
      have hy0 : y ≠ 0 := ne_of_gt hy
      exact ((hd y hy.le).hasDerivAt (Ici_mem_nhds hy)).deriv.trans (ite_eq_right hy0)
    rw [hdx, hdy]
    exact hmono z hx hy hxy
  · intro m hm
    refine ⟨coupling_integrable (f z) q C hq hC (hcont z) (hbound z) m hm, ?_, ?_⟩
    all_goals have hp := Real.rpow_nonneg hm q
    · have hy := Real.young_inequality_of_nonneg hm
        (show 0 ≤ 2 * C ^ 2 by positivity) (Real.HolderConjugate.conjExponent hq)
      change m * (2 * C ^ 2) ≤ m ^ q / q +
        (2 * C ^ 2) ^ (q / (q - 1)) / (q / (q - 1)) at hy
      have hy' : C * m ≤ m ^ q / (2 * C * q) + B := by
        dsimp [B]
        have hydiv := div_le_div_of_nonneg_right hy (show 0 ≤ 2 * C by positivity)
        convert hydiv using 1 <;> field_simp
      have hInv : K⁻¹ ≤ (2 * C * q)⁻¹ := inv_anti₀ (by positivity) hKq
      have hl := (primitive_power_bounds (f z) q C hq hC (hcont z) (hbound z) m hm).1
      have he : C⁻¹ * (m ^ q / q) = 2 * (m ^ q / (2 * C * q)) := by
        field_simp
      have hi : K⁻¹ * m ^ q ≤ m ^ q / (2 * C * q) := by
        simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hInv hp
      rw [he] at hl
      linarith
    · have hmPow : m ≤ m ^ q + 1 := by
        by_cases hm1 : m ≤ 1
        · linarith
        · have := Real.self_le_rpow_of_one_le (le_of_not_ge hm1) hq.le
          linarith
      have hu := (primitive_power_bounds (f z) q C hq hC (hcont z) (hbound z) m hm).2
      have hqnonneg : 0 ≤ C / q := by positivity
      have hcoef := mul_le_mul_of_nonneg_right hKC hp
      have hmC := mul_le_mul_of_nonneg_left hmPow hC.le
      rw [mul_add] at hu
      have he : C * (m ^ q / q) = (C / q) * m ^ q := by ring
      rw [he] at hu
      nlinarith


/-- The integral primitive is jointly continuous despite a possible jump in f at m=0. -/
theorem continuous_coupling_primitive {Z : Type*} [TopologicalSpace Z]
    (f : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn (fun z : Z × ℝ => f z.1 z.2) (univ ×ˢ Ioi 0))
    (hbound : ∀ z m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧
      f z m ≤ C * (m ^ (q - 1) + 1)) :
    ContinuousOn (fun z : Z × ℝ => ∫ s in (0 : ℝ)..z.2, f z.1 s)
      (univ ×ˢ Ici 0) := by
  have hfc (z : Z) : ContinuousOn (f z) (Ioi 0) :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨mem_univ _, hx⟩)
  let G : ℝ → Z × ℝ → ℝ := fun ε z =>
    ∫ s in ε..max ε z.2, f z.1 (max ε s)
  have hGc (ε : ℝ) (hε : 0 < ε) : Continuous (G ε) := by
    have hc : Continuous (fun z : Z × ℝ => f z.1 (max ε z.2)) :=
      hcont.comp_continuous (continuous_fst.prodMk (continuous_const.max continuous_snd))
        (fun z => ⟨mem_univ _, hε.trans_le (le_max_left _ _)⟩)
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun z s => f z (max ε s)) (a₀ := ε) (μ := volume) hc).comp
      (continuous_fst.prodMk (continuous_const.max continuous_snd))
  have hdist (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (z : Z × ℝ)
      (hz : z ∈ univ ×ˢ Ici (0 : ℝ)) :
      dist (∫ s in (0 : ℝ)..z.2, f z.1 s) (G ε z) ≤ 2 * C * ε := by
    have hm : 0 ≤ z.2 := hz.2
    have ha : 0 ≤ min ε z.2 := le_min hε.le hm
    have hi (m : ℝ) (hm : 0 ≤ m) :=
      coupling_integrable (f z.1) q C hq hC (hfc z.1) (hbound z.1) m hm
    have he : (∫ s in min ε z.2..z.2, f z.1 s) = G ε z := by
      dsimp [G]
      by_cases hmε : z.2 ≤ ε
      · simp [min_eq_right hmε, max_eq_left hmε]
      · have hεm : ε ≤ z.2 := le_of_not_ge hmε
        rw [min_eq_left hεm, max_eq_right hεm]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hεm] at hx
        simp only [max_eq_right hx.1]
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (hi (min ε z.2) ha) ((hi (min ε z.2) ha).symm.trans (hi z.2 hm))
    rw [he] at hs
    rw [dist_eq_norm, ← hs, add_sub_cancel_right]
    have hn : ‖∫ s in (0 : ℝ)..min ε z.2, f z.1 s‖ ≤ 2 * C * min ε z.2 := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := min ε z.2) (C := 2 * C) (f := f z.1) (fun x hx => by
          rw [uIoc_of_le ha] at hx
          have hx1 : x ≤ 1 := hx.2.trans ((min_le_left _ _).trans hε1)
          have hh := coupling_norm_bound (f z.1) q C 1 hq hC (hbound z.1) hx.1 hx1
          norm_num at hh ⊢
          simpa [mul_comm] using hh)
      simpa [abs_of_nonneg ha] using hb
    exact hn.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hlim : TendstoUniformlyOn G
      (fun z : Z × ℝ => ∫ s in (0 : ℝ)..z.2, f z.1 s)
      (𝓝[>] (0 : ℝ)) (univ ×ˢ Ici 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * C * ε < δ := by
      have ht : Tendsto (fun ε : ℝ => 2 * C * ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul continuousWithinAt_id :
          Tendsto (fun ε : ℝ => (2 * C) * ε) (𝓝[>] 0) (𝓝 ((2 * C) * 0)))
      exact ht.eventually (Iio_mem_nhds hδ)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hb] with ε hε hb
    intro z hz
    exact (hdist ε hε.1 hε.2.le z hz).trans_lt hb
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ContinuousOn (G ε) (univ ×ˢ Ici 0) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hGc ε hε).continuousOn
  exact hlim.continuousOn he.frequently

/-- The half-line conjugate is finite and jointly continuous under uniform coercivity. -/
theorem continuous_halfLine_conjugate {Z : Type*} [TopologicalSpace Z]
    (F : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn (fun z : Z × ℝ => F z.1 z.2) (univ ×ˢ Ici 0))
    (hlower : ∀ z m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F z m) :
    (∀ z (s : ℝ), conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ) ≠ ⊤) ∧
    Continuous (fun z : Z × ℝ =>
      (conjugate (fun m => if 0 ≤ m then (F z.1 m : EReal) else ⊤)
        (z.2 • ContinuousLinearMap.id ℝ ℝ)).toReal) := by
  let φ : (Z × ℝ) → ℝ → ℝ := fun z m => z.2 * |m| - F z.1 |m|
  have hF : Continuous (fun z : (Z × ℝ) × ℝ => F z.1.1 |z.2|) :=
    hcont.comp_continuous (continuous_fst.fst.prodMk continuous_snd.abs)
      (fun z => by exact ⟨mem_univ _, abs_nonneg z.2⟩)
  have hc : Continuous (fun z : (Z × ℝ) × ℝ => φ z.1 z.2) :=
    (continuous_fst.snd.mul continuous_snd.abs).sub hF
  have hb : ∀ z m, φ z m ≤ |z.2| * ‖m‖ - C⁻¹ * ‖m‖ ^ q + C := by
    intro z m
    dsimp [φ]
    have hi := mul_le_mul_of_nonneg_right (le_abs_self z.2) (abs_nonneg m)
    have hl := hlower z.1 |m| (abs_nonneg m)
    linarith
  have heq : ∀ z : Z × ℝ,
      conjugate (fun m => if 0 ≤ m then (F z.1 m : EReal) else ⊤)
        (z.2 • ContinuousLinearMap.id ℝ ℝ) = (sSup (Set.range (φ z)) : ℝ) := by
    intro z
    obtain ⟨x, hx⟩ := exists_max_of_power_bound (φ z) q C |z.2| hq hC
      (hc.comp (continuous_const.prodMk continuous_id)) (hb z)
    have hs : sSup (Set.range (φ z)) = φ z x :=
      (show IsGreatest (Set.range (φ z)) (φ z x) from
        ⟨⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hx y⟩).csSup_eq
    rw [hs, conjugate]
    apply le_antisymm
    · apply iSup_le
      intro y
      by_cases hy : 0 ≤ y
      · simpa only [ite_eq_left hy, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, ← EReal.coe_sub,
          EReal.coe_le_coe_iff, φ, abs_of_nonneg hy] using hx y
      · simp [hy, EReal.sub_top]
    · exact le_iSup_of_le |x| (by simp [φ, abs_nonneg x])
  constructor
  · intro z s
    rw [heq (z, s)]
    exact EReal.coe_ne_top _
  · have hreal : (fun z : Z × ℝ =>
        (conjugate (fun m => if 0 ≤ m then (F z.1 m : EReal) else ⊤)
          (z.2 • ContinuousLinearMap.id ℝ ℝ)).toReal) =
        (fun z => sSup (Set.range (φ z))) := by
      funext z
      rw [heq z, EReal.toReal_coe]
    rw [hreal]
    exact continuous_sSup_of_power_bound φ (fun z => |z.2|) q C hq hC hc
      continuous_snd.abs hb


end AnalysisBase.Convex
