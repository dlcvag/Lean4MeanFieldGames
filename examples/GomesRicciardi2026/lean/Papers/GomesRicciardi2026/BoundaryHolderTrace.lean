/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryReflect
import Papers.GomesRicciardi2026.Instances
import AnalysisBase.BoundedVariation.BoxBVTimeTraces

/-!
# `BoundaryHolder`, steps (c) and (d): from the smooth estimates to the initial trace

Record: `docs/proposals/GR-BOUNDARY-HOLDER.md`. Pure real analysis,
independent of the Hamilton–Jacobi structure.

Let `u_n` be continuous functions converging to `v` in `L¹(Q_T)`, with the one-sided estimate
`u_n(s',x) ≤ u_n(s,x) + K s^κ` for `0 < s' < s < T` (eventually in `n`, for `x ∈ Ω`), and let `u₀`
be the initial trace of `v` (`HasBoxBV.tendsto_L1_initial`). Then
`u₀(x) ≤ v(s,x) + K s^κ` for almost every `(s,x)`.

The plan of the paper is to let `s' → 0` through the traces; here this is done by choosing, for each
`n`, a time `t ∈ (0,r]` with `‖u₀ - u_n(t)‖_{L¹(Ω)}` at most its average over `(0,r]` (a first
moment
argument), which is controlled by the `L¹` convergence and by the convergence to the trace.

* `integrable_continuous_slab`, `exists_good_time`: the good time;
* `initial_bound_of_approx`: the conclusion above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N}

theorem isFiniteMeasure_restrict_Ioc (s t : ℝ) : IsFiniteMeasure (volume.restrict (Ioc s t)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

theorem isFiniteMeasure_restrict_Ioo (s t : ℝ) : IsFiniteMeasure (volume.restrict (Ioo s t)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- A continuous function is integrable on `(s,t] × Ω`. -/
theorem integrable_continuous_slab {w : SpaceTime N → ℝ} (hw : Continuous w) (s t : ℝ) :
    Integrable w ((volume.restrict (Ioc s t)).prod (boxMeasure a b)) := by
  have h : (volume.restrict (Ioc s t)).prod (boxMeasure a b) =
      volume.restrict (Ioc s t ×ˢ boxOpen a b) := by
    rw [show boxMeasure a b = volume.restrict (boxOpen a b) from rfl, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  rw [h]
  exact (hw.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self (AnalysisBase.Domains.boxOpen_subset_Icc a b))

/-- **The good time**: a time `t ∈ (0,r]` with `‖u₀ - w(t,·)‖_{L¹(Ω)}` at most the average over
`(0,r]`
of `‖v(t) - u₀‖_{L¹}`, plus `r⁻¹ ‖w - v‖_{L¹(Q_T)}`. -/
theorem exists_good_time {r T : ℝ} (hr : 0 < r) (hrT : r < T) {v w : SpaceTime N → ℝ}
    {u0 : Point N → ℝ} (hv : Integrable v (cylMeasure a b T))
    (hu0 : Integrable u0 (boxMeasure a b)) (hw : Continuous w) :
    ∃ t ∈ Ioc 0 r, ∫ x, |u0 x - w (t, x)| ∂(boxMeasure a b) ≤
      r⁻¹ * (∫ t in Ioc 0 r, ∫ x, |v (t, x) - u0 x| ∂(boxMeasure a b)) +
        r⁻¹ * ∫ z, |w z - v z| ∂(cylMeasure a b T) := by
  have := isFiniteMeasure_restrict_Ioc 0 r
  have := isFiniteMeasure_restrict_Ioo 0 T
  set μr : Measure ℝ := volume.restrict (Ioc 0 r) with hμr
  set ν : Measure (Point N) := boxMeasure a b with hν
  have hcyl : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod ν := cylMeasure_eq_timeProd a b T
  have hQr : μr.prod ν ≤ cylMeasure a b T := by
    rw [hcyl]
    exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioo_right hrT) le_rfl) le_rfl
  have hvr : Integrable v (μr.prod ν) := hv.mono_measure hQr
  have hu0r : Integrable (fun z : SpaceTime N => u0 z.2) (μr.prod ν) := by
    have := (integrable_const (1 : ℝ) (μ := μr)).mul_prod hu0
    simpa using this
  have hwr : Integrable w (μr.prod ν) := integrable_continuous_slab hw 0 r
  have hwQ : Integrable w (cylMeasure a b T) := by
    refine (integrable_continuous_slab (a := a) (b := b) hw 0 T).mono_measure ?_
    rw [hcyl]
    exact Measure.prod_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl
  have I1 : Integrable (fun z : SpaceTime N => |u0 z.2 - w z|) (μr.prod ν) := (hu0r.sub hwr).abs
  have I2 : Integrable (fun z : SpaceTime N => |u0 z.2 - v z|) (μr.prod ν) := (hu0r.sub hvr).abs
  have I3 : Integrable (fun z : SpaceTime N => |w z - v z|) (μr.prod ν) := (hwr.sub hvr).abs
  have h1 : ∫ z, |u0 z.2 - w z| ∂(μr.prod ν) ≤
      ∫ z, |u0 z.2 - v z| ∂(μr.prod ν) + ∫ z, |w z - v z| ∂(μr.prod ν) := by
    rw [← integral_add I2 I3]
    refine integral_mono I1 (I2.add I3) fun z => ?_
    have := abs_sub_le (u0 z.2) (v z) (w z)
    rw [abs_sub_comm (v z) (w z)] at this
    linarith [abs_sub_comm (w z) (v z)]
  have h2 : ∫ z, |w z - v z| ∂(μr.prod ν) ≤ ∫ z, |w z - v z| ∂(cylMeasure a b T) :=
    integral_mono_measure hQr (Eventually.of_forall fun z => abs_nonneg _) (hwQ.sub hv).abs
  have hfub : ∀ (f : SpaceTime N → ℝ), Integrable f (μr.prod ν) →
      ∫ z, f z ∂(μr.prod ν) = ∫ t, ∫ x, f (t, x) ∂ν ∂μr := fun f hf => integral_prod _ hf
  have hA : Integrable (fun t => ∫ x, |u0 x - w (t, x)| ∂ν) μr := I1.integral_prod_left
  have hset : ∫ t in Ioc 0 r, ∫ x, |u0 x - w (t, x)| ∂ν ≤
      (∫ t in Ioc 0 r, ∫ x, |v (t, x) - u0 x| ∂ν) + ∫ z, |w z - v z| ∂(cylMeasure a b T) := by
    have e1 := hfub _ I1
    have e2 := hfub _ I2
    have e2' : ∫ t in Ioc 0 r, ∫ x, |v (t, x) - u0 x| ∂ν =
        ∫ z, |u0 z.2 - v z| ∂(μr.prod ν) := by
      rw [e2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [abs_sub_comm (v _) (u0 _)]
    rw [e2']
    change ∫ t, ∫ x, |u0 x - w (t, x)| ∂ν ∂μr ≤ _
    rw [← e1]
    exact h1.trans (add_le_add le_rfl h2)
  obtain ⟨t, ht, hle⟩ := exists_le_setAverage (μ := volume) (s := Ioc 0 r)
    (f := fun t => ∫ x, |u0 x - w (t, x)| ∂ν) (by simp [hr]) (by simp) hA
  refine ⟨t, ht, hle.trans ?_⟩
  have hav : ⨍ t in Ioc 0 r, ∫ x, |u0 x - w (t, x)| ∂ν =
      r⁻¹ * ∫ t in Ioc 0 r, ∫ x, |u0 x - w (t, x)| ∂ν := by
    rw [setAverage_eq]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hr.le]
  rw [hav, ← mul_add]
  exact mul_le_mul_of_nonneg_left hset (inv_nonneg.2 hr.le)

/-- A continuous function is integrable on the cylinder. -/
theorem integrable_continuous_cyl {w : SpaceTime N → ℝ} (hw : Continuous w) (T : ℝ) :
    Integrable w (cylMeasure a b T) := by
  have hcyl : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    cylMeasure_eq_timeProd a b T
  refine (integrable_continuous_slab (a := a) (b := b) hw 0 T).mono_measure ?_
  rw [hcyl]
  exact Measure.prod_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl

/-- **Steps (c) and (d)**: approximation by continuous functions satisfying the one-sided estimate
`u_n(s',x) ≤ u_n(s,x) + K s^κ` gives `u₀(x) ≤ v(s,x) + K s^κ` a.e., `u₀` the initial trace. -/
theorem initial_bound_of_approx {T : ℝ} (hT : 0 < T) {v : SpaceTime N → ℝ} {u0 : Point N → ℝ}
    (hv : Integrable v (cylMeasure a b T)) (hu0 : Integrable u0 (boxMeasure a b))
    (htr : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in Ioc 0 r, ∫ x, |v (t, x) - u0 x| ∂(boxMeasure a b))
      (𝓝[>] 0) (𝓝 0))
    {u : ℕ → SpaceTime N → ℝ} (hu : ∀ n, Continuous (u n))
    (hconv : Tendsto (fun n => eLpNorm (fun z => u n z - v z) 1 (cylMeasure a b T)) atTop (𝓝 0))
    {K κ : ℝ} (hκ : 0 < κ)
    (hn : ∀ᶠ n in atTop, ∀ s' s : ℝ, 0 < s' → s' < s → s < T → ∀ x ∈ boxOpen a b,
      u n (s', x) ≤ u n (s, x) + K * s ^ κ) :
    ∀ᵐ z ∂(cylMeasure a b T), u0 z.2 ≤ v z + K * z.1 ^ κ := by
  have := isFiniteMeasure_restrict_Ioo 0 T
  set ν : Measure (Point N) := boxMeasure a b with hν
  set Q : Measure (SpaceTime N) := cylMeasure a b T with hQ
  have hcyl : Q = (volume.restrict (Ioo 0 T)).prod ν := cylMeasure_eq_timeProd a b T
  have : IsFiniteMeasure Q := by rw [hcyl]; infer_instance
  have hae_cyl : ∀ᵐ z ∂Q, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  set e : ℕ → ℝ := fun n => ∫ z, |u n z - v z| ∂Q with he
  have hue : ∀ n, Integrable (u n) Q := fun n => integrable_continuous_cyl (hu n) T
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : ∀ n, e n = (eLpNorm (fun z => u n z - v z) 1 Q).toReal := fun n => by
      have hm : AEStronglyMeasurable (fun z => u n z - v z) Q :=
        ((hue n).sub hv).aestronglyMeasurable
      have h0 : e n = ∫ z, ‖u n z - v z‖ ∂Q := by simp [he, Real.norm_eq_abs]
      rw [h0, integral_norm_eq_lintegral_enorm hm, eLpNorm_one_eq_lintegral_enorm]
      exact hm
    have h2 : e = fun n => (eLpNorm (fun z => u n z - v z) 1 Q).toReal := funext h1
    rw [h2]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    simpa [Function.comp_def] using this
  have hu0Q : Integrable (fun z : SpaceTime N => u0 z.2) Q := by
    rw [hcyl]
    have := (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 T))).mul_prod hu0
    simpa using this
  have stepA : ∀ ρ : ℝ, 0 < ρ → ρ < T → ∀ᵐ z ∂Q, ρ < z.1 → u0 z.2 ≤ v z + K * z.1 ^ κ := by
    intro ρ hρ hρT
    set f : SpaceTime N → ℝ := fun z => max (u0 z.2 - v z - K * z.1 ^ κ) 0 with hf
    set Ψ : SpaceTime N → ℝ := {z : SpaceTime N | ρ < z.1}.indicator f with hΨ
    have hΨ0 : ∀ z, 0 ≤ Ψ z := fun z => by
      by_cases hz : ρ < z.1
      · simp [hΨ, hf, hz]
      · simp [hΨ, hz]
    have hmeasS : MeasurableSet {z : SpaceTime N | ρ < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    have hfm : AEStronglyMeasurable f Q := by
      have h1 : AEStronglyMeasurable (fun z : SpaceTime N => K * z.1 ^ κ) Q :=
        (continuous_const.mul (continuous_fst.rpow_const
          (fun _ => Or.inr hκ.le))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun z : SpaceTime N => u0 z.2 - v z - K * z.1 ^ κ) Q :=
        (hu0Q.aestronglyMeasurable.sub hv.aestronglyMeasurable).sub h1
      exact (h2.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    have hΨint : Integrable Ψ Q := by
      have hg : Integrable (fun z : SpaceTime N => |u0 z.2| + |v z| + |K| * T ^ κ) Q :=
        (hu0Q.abs.add hv.abs).add (integrable_const _)
      refine hg.mono' (hfm.indicator hmeasS) ?_
      filter_upwards [hae_cyl] with z hz
      have hz1 : z.1 ^ κ ≤ T ^ κ := Real.rpow_le_rpow hz.1.1.le hz.1.2.le hκ.le
      have hz0 : 0 ≤ z.1 ^ κ := Real.rpow_nonneg hz.1.1.le _
      have hKz : |K * z.1 ^ κ| ≤ |K| * T ^ κ := by
        rw [abs_mul, abs_of_nonneg hz0]
        exact mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (hΨ0 z)]
      by_cases hρz : ρ < z.1
      · simp only [hΨ, Set.indicator_of_mem (show z ∈ {z : SpaceTime N | ρ < z.1} from hρz), hf]
        refine max_le ?_ (by positivity)
        have h3 := abs_sub (u0 z.2 - v z) (K * z.1 ^ κ)
        have h4 := abs_sub (u0 z.2) (v z)
        linarith [le_abs_self (u0 z.2 - v z - K * z.1 ^ κ), abs_nonneg (v z)]
      · simp only [hΨ, Set.indicator_of_notMem (show z ∉ {z : SpaceTime N | ρ < z.1} from hρz)]
        positivity
    have hint0 : ∫ z, Ψ z ∂Q = 0 := by
      refine le_antisymm ?_ (integral_nonneg hΨ0)
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨r, hrΘ, hr0⟩ : ∃ r : ℝ, r⁻¹ * ∫ t in Ioc 0 r, ∫ x, |v (t, x) - u0 x| ∂ν <
          δ / T ∧ r ∈ Ioo 0 ρ :=
        (((htr.eventually (gt_mem_nhds (div_pos hδ hT))).and (Ioo_mem_nhdsGT hρ)).exists)
      have hrT : r < T := hr0.2.trans hρT
      set Θ : ℝ := r⁻¹ * ∫ t in Ioc 0 r, ∫ x, |v (t, x) - u0 x| ∂ν with hΘ
      have hbound : ∀ᶠ n in atTop, ∫ z, Ψ z ∂Q ≤ T * (Θ + r⁻¹ * e n) + e n := by
        filter_upwards [hn] with n hn'
        obtain ⟨t, ht, hA⟩ := exists_good_time hr0.1 hrT hv hu0 (hu n)
        have hslice : Integrable (fun x => |u0 x - u n (t, x)|) ν := by
          have hc : Continuous fun x : Point N => u n (t, x) :=
            (hu n).comp (Continuous.prodMk_right t)
          have : Integrable (fun x : Point N => u n (t, x)) ν :=
            (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
              (AnalysisBase.Domains.boxOpen_subset_Icc a b)
          exact (hu0.sub this).abs
        have hR1 : Integrable (fun z : SpaceTime N => |u0 z.2 - u n (t, z.2)|) Q := by
          rw [hcyl]
          have := (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 T))).mul_prod hslice
          simpa using this
        have hR2 : Integrable (fun z : SpaceTime N => |u n z - v z|) Q := ((hue n).sub hv).abs
        have hpt : ∀ᵐ z ∂Q, Ψ z ≤ |u0 z.2 - u n (t, z.2)| + |u n z - v z| := by
          filter_upwards [hae_cyl] with z hz
          rcases z with ⟨s, x⟩
          by_cases hρz : ρ < s
          · simp only [hΨ,
              Set.indicator_of_mem (show (s, x) ∈ {z : SpaceTime N | ρ < z.1} from hρz), hf]
            have h1 := hn' t s ht.1 (by linarith [ht.2, hr0.2]) hz.1.2 x hz.2
            refine max_le ?_ (by positivity)
            have h2 := le_abs_self (u0 x - u n (t, x))
            have h3 := le_abs_self (u n (s, x) - v (s, x))
            linarith
          · simp only [hΨ, Set.indicator_of_notMem
              (show (s, x) ∉ {z : SpaceTime N | ρ < z.1} from hρz)]
            positivity
        have h1 : ∫ z, Ψ z ∂Q ≤ ∫ z, (|u0 z.2 - u n (t, z.2)| + |u n z - v z|) ∂Q :=
          integral_mono_ae hΨint (hR1.add hR2) hpt
        rw [integral_add hR1 hR2] at h1
        have h2 : ∫ z, |u0 z.2 - u n (t, z.2)| ∂Q = T * ∫ x, |u0 x - u n (t, x)| ∂ν := by
          rw [hcyl]
          refine (integral_fun_snd (μ := volume.restrict (Ioo 0 T)) (ν := ν)
            (fun x => |u0 x - u n (t, x)|)).trans ?_
          simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le]
        rw [h2] at h1
        have h3 : T * ∫ x, |u0 x - u n (t, x)| ∂ν ≤ T * (Θ + r⁻¹ * e n) := by
          refine mul_le_mul_of_nonneg_left ?_ hT.le
          exact hA
        have h4 : ∫ z, |u n z - v z| ∂Q = e n := rfl
        linarith
      have hlim : Tendsto (fun n => T * (Θ + r⁻¹ * e n) + e n) atTop (𝓝 (T * (Θ + r⁻¹ * 0) + 0)) :=
        (((he0.const_mul r⁻¹).const_add Θ).const_mul T).add he0
      have hle := ge_of_tendsto hlim hbound
      have : T * Θ < δ := by
        have := mul_lt_mul_of_pos_left hrΘ hT
        rwa [mul_div_cancel₀ _ hT.ne'] at this
      simp only [mul_zero, add_zero] at hle
      linarith
    have hzero := (integral_eq_zero_iff_of_nonneg hΨ0 hΨint).1 hint0
    filter_upwards [hzero] with z hz hρz
    have h1 : max (u0 z.2 - v z - K * z.1 ^ κ) 0 = 0 := by
      simpa [hΨ, hf, hρz] using hz
    linarith [le_max_left (u0 z.2 - v z - K * z.1 ^ κ) 0]
  have hall : ∀ j : ℕ, ∀ᵐ z ∂Q, T / ((j : ℝ) + 2) < z.1 → u0 z.2 ≤ v z + K * z.1 ^ κ :=
    fun j => stepA _ (by positivity) (by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  filter_upwards [ae_all_iff.2 hall, hae_cyl] with z hz hzc
  obtain ⟨j, hj⟩ := exists_nat_gt (T / z.1)
  refine hz j ?_
  rw [div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hzc.1.1).1 hj
  nlinarith [hzc.1.1]

end GomesRicciardiChallenge

end
