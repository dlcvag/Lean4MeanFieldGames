/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic
import AnalysisBase.BoundedVariation.CylinderTimeSections

/-!
# Existence of time traces for functions with a measure time derivative

For `u ∈ L¹((0,T) × 𝕋ᵈ)` whose weak time derivative is a finite signed measure `τ` carried by
the open cylinder, the sections `u(t,·)` converge in `L¹(𝕋ᵈ)` as `t → 0+` and as `t → T-`. The
limits are the traces `a` and `b` of `HasTimeTraces`, with `‖a‖₁ + ‖b‖₁ ≤ (2/T)‖u‖₁ + 2|τ|(Q)`.

* `AnalysisBase.BoundedVariation.exists_L1_limit`: an abstract `L¹` Cauchy limit.
* `AnalysisBase.BoundedVariation.exists_trace_limit`: an `L¹` limit along a family of sections
  towards one end, with a rate.
* `AnalysisBase.BoundedVariation.exists_time_traces`: the traces, their averaged convergence and
  their `L¹` bound.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- A sequence in `L¹` with `‖f n - f m‖₁ ≤ δ n` for `n ≤ m`, `δ` antitone and null, has a limit
`a` with `‖f n - a‖₁ ≤ δ n`. -/
theorem exists_L1_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (hf : ∀ n, Integrable (f n) μ) (δ : ℕ → ℝ) (hδ : Antitone δ)
    (h0 : Tendsto δ atTop (𝓝 0))
    (h : ∀ n m, n ≤ m → ∫ x, |f n x - f m x| ∂μ ≤ δ n) :
    ∃ a : α → ℝ, Integrable a μ ∧ ∀ n, ∫ x, |f n x - a x| ∂μ ≤ δ n := by
  let U : ℕ → Lp ℝ 1 μ := fun n => (hf n).toL1 (f n)
  have hdist : ∀ (n : ℕ) (B : Lp ℝ 1 μ), dist (U n) B = ∫ x, |f n x - B x| ∂μ := by
    intro n B
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U n) B, (hf n).coeFn_toL1] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs]
  have hdist' : ∀ n m, dist (U n) (U m) = ∫ x, |f n x - f m x| ∂μ := by
    intro n m
    rw [hdist]
    refine integral_congr_ae ?_
    filter_upwards [(hf m).coeFn_toL1] with x h2
    rw [h2]
  have hC : CauchySeq U := by
    refine cauchySeq_of_le_tendsto_0 δ (fun n m N hn hm => ?_) h0
    rw [hdist']
    rcases le_total n m with hnm | hnm
    · exact (h n m hnm).trans (hδ hn)
    · have h1 := h m n hnm
      have h2 : ∫ x, |f n x - f m x| ∂μ = ∫ x, |f m x - f n x| ∂μ := by
        simp_rw [abs_sub_comm (f n _)]
      rw [h2]
      exact h1.trans (hδ hm)
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨A, L1.integrable_coeFn A, fun n => ?_⟩
  have hlim : Tendsto (fun m => dist (U n) (U m)) atTop (𝓝 (dist (U n) A)) :=
    tendsto_const_nhds.dist hA
  have hle : dist (U n) A ≤ δ n := by
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
    rw [hdist']
    exact h n m hm
  rw [← hdist]
  exact hle

/-- An `L¹` limit of sections towards an end of the time interval, with a rate. Here `ρ` is the
distance to the end and `Φ` a nondecreasing modulus tending to `0` at `0+` that controls the
`L¹` distance between two sections in terms of the larger distance to the end. -/
theorem exists_trace_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : ℝ → α → ℝ) (G : Set ℝ) (ρ Φ : ℝ → ℝ)
    (hint : ∀ t ∈ G, Integrable (w t) μ) (hρ : ∀ t ∈ G, 0 < ρ t)
    (hnonempty : ∀ r : ℝ, 0 < r → ∃ t ∈ G, ρ t < r)
    (hmono : Monotone Φ) (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0))
    (hpair : ∀ s ∈ G, ∀ t ∈ G, ∫ x, |w s x - w t x| ∂μ ≤ Φ (max (ρ s) (ρ t))) :
    ∃ a : α → ℝ, Integrable a μ ∧ ∀ t ∈ G, ∫ x, |w t x - a x| ∂μ ≤ Φ (ρ t) := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose s hsG hsρ using fun n : ℕ => hnonempty (1 / ((n : ℝ) + 1)) (hpos n)
  let δ : ℕ → ℝ := fun n => Φ (1 / ((n : ℝ) + 1))
  have hanti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro n m hnm
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hδ : Antitone δ := fun n m hnm => hmono (hanti hnm)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    refine hlim.comp ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => hpos n⟩
  obtain ⟨a, ha, hab⟩ := exists_L1_limit (fun n => w (s n)) (fun n => hint _ (hsG n)) δ hδ hδ0
    (fun n m hnm => by
      refine (hpair _ (hsG n) _ (hsG m)).trans (hmono ?_)
      exact max_le (hsρ n).le ((hsρ m).le.trans (hanti hnm)))
  refine ⟨a, ha, fun t ht => ?_⟩
  have hρt := hρ t ht
  have hev : ∀ᶠ n : ℕ in atTop, ∫ x, |w t x - a x| ∂μ ≤ Φ (ρ t) + δ n := by
    have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ρ t := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hρt)
      exact this
    filter_upwards [hsmall] with n hn
    have hd := hpair t ht (s n) (hsG n)
    have hmax : max (ρ t) (ρ (s n)) = ρ t := max_eq_left ((hsρ n).le.trans hn.le)
    rw [hmax] at hd
    have hi1 : Integrable (fun x => |w t x - w (s n) x|) μ :=
      ((hint t ht).sub (hint _ (hsG n))).abs
    have hi2 : Integrable (fun x => |w (s n) x - a x|) μ := ((hint _ (hsG n)).sub ha).abs
    calc ∫ x, |w t x - a x| ∂μ
        ≤ ∫ x, (|w t x - w (s n) x| + |w (s n) x - a x|) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            (hi1.add hi2) (Eventually.of_forall fun x => ?_)
          have := abs_sub_le (w t x) (w (s n) x) (a x)
          exact this
      _ = ∫ x, |w t x - w (s n) x| ∂μ + ∫ x, |w (s n) x - a x| ∂μ := integral_add hi1 hi2
      _ ≤ Φ (ρ t) + δ n := add_le_add hd (hab n)
  have hlimit : Tendsto (fun n : ℕ => Φ (ρ t) + δ n) atTop (𝓝 (Φ (ρ t))) := by
    simpa using tendsto_const_nhds.add hδ0
  exact ge_of_tendsto hlimit hev

/-- A Lebesgue-null set misses a point of every nonempty open interval. -/
theorem exists_mem_Ioo_not_mem_null {N : Set ℝ} (hN : volume N = 0) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ N := by
  by_contra h
  push_neg at h
  have h1 : volume (Ioo a b) ≤ volume N := measure_mono h
  rw [hN, Real.volume_Ioo] at h1
  have : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (by linarith)
  exact absurd h1 (not_le.mpr this)

section Traces

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- The `|τ|`-mass of a time strip, as a real number. -/
def timeStrip (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) (A : Set ℝ) : ℝ :=
  (τ.variation (Prod.fst ⁻¹' A)).toReal

theorem timeStrip_mono {A B : Set ℝ} (h : A ⊆ B) : timeStrip τ A ≤ timeStrip τ B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (preimage_mono h))

theorem timeStrip_le_total (A : Set ℝ) : timeStrip τ A ≤ (τ.variation univ).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

theorem timeStrip_nonneg (A : Set ℝ) : 0 ≤ timeStrip τ A := ENNReal.toReal_nonneg

theorem tendsto_timeStrip_zero (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) :
    Tendsto (fun r => timeStrip τ (Ioc 0 r)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := τ.variation)
    (s := fun r : ℝ => (Prod.fst ⁻¹' Ioc 0 r : Set (ℝ × UnitAddTorus (Fin d)))) (a := 0)
    (fun r _ => (measurable_fst measurableSet_Ioc).nullMeasurableSet)
    (fun i j _ hij => preimage_mono (Ioc_subset_Ioc_right hij))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hempty : (⋂ r > (0 : ℝ), (Prod.fst ⁻¹' Ioc 0 r : Set (ℝ × UnitAddTorus (Fin d)))) = ∅ := by
    ext z
    simp only [mem_iInter, mem_preimage, mem_Ioc, mem_empty_iff_false, iff_false]
    intro hz
    have h1 := hz 1 one_pos
    have h2 := hz (z.1 / 2) (by linarith [h1.1])
    linarith [h2.2, h1.1]
  rw [hempty, measure_empty] at h
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [timeStrip, Function.comp_def] using this

theorem tendsto_timeStrip_top
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0) :
    Tendsto (fun r => timeStrip τ (Ioc (T - r) T)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := τ.variation)
    (s := fun r : ℝ => (Prod.fst ⁻¹' Ioc (T - r) T : Set (ℝ × UnitAddTorus (Fin d)))) (a := 0)
    (fun r _ => (measurable_fst measurableSet_Ioc).nullMeasurableSet)
    (fun i j _ hij => preimage_mono (Ioc_subset_Ioc_left (by linarith)))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hnull : τ.variation (⋂ r > (0 : ℝ),
      (Prod.fst ⁻¹' Ioc (T - r) T : Set (ℝ × UnitAddTorus (Fin d)))) = 0 := by
    refine measure_mono_null ?_ hτ
    intro z hz hzc
    simp only [mem_iInter, mem_preimage, mem_Ioc] at hz
    have h1 : z.1 ≤ T := (hz 1 one_pos).2
    have h2 : T ≤ z.1 := by
      by_contra hlt
      push_neg at hlt
      have := (hz ((T - z.1) / 2) (by linarith)).1
      linarith
    exact hzc.1.2.ne (le_antisymm h1 h2)
  rw [hnull] at h
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [timeStrip, Function.comp_def] using this

theorem integral_abs_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f c : α → ℝ}
    (hf : Integrable f μ) (hc : Integrable c μ) :
    ∫ x, |c x| ∂μ ≤ (∫ x, |f x| ∂μ) + ∫ x, |f x - c x| ∂μ := by
  have hi2 : Integrable (fun x => |f x - c x|) μ := (hf.sub hc).abs
  rw [← integral_add hf.abs hi2]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
    (hf.abs.add hi2) (Eventually.of_forall fun x => ?_)
  have := abs_sub (f x) (f x - c x)
  simpa using this

/-- **Existence of time traces.** -/
theorem exists_time_traces (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) :
    ∃ a b : UnitAddTorus (Fin d) → ℝ, HasTimeTraces T u a b ∧
      (∫ x, |a x| ∂torusMeasure d) + (∫ x, |b x| ∂torusMeasure d) ≤
        (2 / T) * (∫ z, |u z| ∂cylinderMeasure d T) + 2 * (τ.variation univ).toReal := by
  obtain ⟨N, hN, hsec⟩ := section_l1_le hT hu hτ htime
  set G : Set ℝ := {t | t ∈ Ioo 0 T ∧ t ∉ N} with hG
  set V : ℝ := (τ.variation univ).toReal with hV
  have hGint : ∀ t ∈ G, Integrable (fun x => u (t, x)) (torusMeasure d) :=
    fun t ht => (hsec t ht.1 ht.2).1
  have hGpair : ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
      ∫ x, |u (t, x) - u (s, x)| ∂torusMeasure d ≤ timeStrip τ (Ioc s t) :=
    fun s hs t ht hst => (hsec t ht.1 ht.2).2 s hs.1 hs.2 hst
  have hGpair' : ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
      ∫ x, |u (s, x) - u (t, x)| ∂torusMeasure d ≤ timeStrip τ (Ioc s t) := by
    intro s hs t ht hst
    refine le_trans (le_of_eq ?_) (hGpair s hs t ht hst)
    simp_rw [abs_sub_comm (u (s, _))]
  have hNae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ N := by
    rw [ae_iff]; simpa using hN
  -- the trace at `0`
  obtain ⟨a, ha, haL⟩ := exists_trace_limit (fun t x => u (t, x)) G (fun t => t)
    (fun r => timeStrip τ (Ioc 0 r)) hGint (fun t ht => ht.1.1)
    (fun r hr => by
      obtain ⟨t, ht, htN⟩ := exists_mem_Ioo_not_mem_null hN (a := 0) (b := min r T)
        (lt_min hr hT)
      exact ⟨t, ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, htN⟩, ht.2.trans_le (min_le_left _ _)⟩)
    (fun r r' h => timeStrip_mono (Ioc_subset_Ioc_right h)) (tendsto_timeStrip_zero τ)
    (fun s hs t ht => by
      rcases le_total s t with hst | hst
      · rw [max_eq_right hst]
        exact (hGpair' s hs t ht hst).trans (timeStrip_mono (Ioc_subset_Ioc_left hs.1.1.le))
      · rw [max_eq_left hst]
        exact (hGpair t ht s hs hst).trans (timeStrip_mono (Ioc_subset_Ioc_left ht.1.1.le)))
  -- the trace at `T`
  obtain ⟨b, hb, hbL⟩ := exists_trace_limit (fun t x => u (t, x)) G (fun t => T - t)
    (fun r => timeStrip τ (Ioc (T - r) T)) hGint (fun t ht => sub_pos.mpr ht.1.2)
    (fun r hr => by
      obtain ⟨t, ht, htN⟩ := exists_mem_Ioo_not_mem_null hN (a := max 0 (T - r)) (b := T)
        (max_lt hT (by linarith))
      exact ⟨t, ⟨⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩, htN⟩, by
        have := (le_max_right _ _).trans_lt ht.1
        linarith⟩)
    (fun r r' h => timeStrip_mono (Ioc_subset_Ioc_left (by linarith))) (tendsto_timeStrip_top hτ)
    (fun s hs t ht => by
      rcases le_total s t with hst | hst
      · have h1 : max (T - s) (T - t) = T - s := max_eq_left (by linarith)
        rw [h1, sub_sub_cancel]
        exact (hGpair' s hs t ht hst).trans (timeStrip_mono (Ioc_subset_Ioc_right ht.1.2.le))
      · have h1 : max (T - s) (T - t) = T - t := max_eq_right (by linarith)
        rw [h1, sub_sub_cancel]
        exact (hGpair t ht s hs hst).trans (timeStrip_mono (Ioc_subset_Ioc_right hs.1.2.le)))
  have hint_nn : ∀ (c : UnitAddTorus (Fin d) → ℝ) (t : ℝ),
      0 ≤ ∫ x, |u (t, x) - c x| ∂torusMeasure d := fun c t => integral_nonneg fun x => abs_nonneg _
  -- averaged convergence at `0`
  have havg0 : Tendsto (fun r : ℝ =>
      r⁻¹ * ∫ t in Ioo 0 r, ∫ x, |u (t, x) - a x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) := by
    have hup : ∀ᶠ r : ℝ in 𝓝[>] 0,
        r⁻¹ * ∫ t in Ioo 0 r, ∫ x, |u (t, x) - a x| ∂torusMeasure d ≤
          timeStrip τ (Ioc 0 r) := by
      filter_upwards [Ioo_mem_nhdsGT hT] with r hr
      have hbound : ∀ᵐ t ∂(volume.restrict (Ioo 0 r)),
          ∫ x, |u (t, x) - a x| ∂torusMeasure d ≤ timeStrip τ (Ioc 0 r) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hNae] with t htr htN
        have htG : t ∈ G := ⟨⟨htr.1, htr.2.trans hr.2⟩, htN⟩
        exact (haL t htG).trans (timeStrip_mono (Ioc_subset_Ioc_right htr.2.le))
      have hI := integral_mono_of_nonneg (μ := volume.restrict (Ioo 0 r))
        (Eventually.of_forall fun t => hint_nn a t)
        (integrable_const (timeStrip τ (Ioc 0 r))) hbound
      rw [setIntegral_const] at hI
      have hvol : volume.real (Ioo 0 r) = r := by
        simp [measureReal_def, Real.volume_Ioo, hr.1.le]
      rw [hvol, smul_eq_mul] at hI
      calc r⁻¹ * ∫ t in Ioo 0 r, ∫ x, |u (t, x) - a x| ∂torusMeasure d
          ≤ r⁻¹ * (r * timeStrip τ (Ioc 0 r)) :=
            mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hr.1.le)
        _ = timeStrip τ (Ioc 0 r) := by field_simp [hr.1.ne']
    have hlow : ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 ≤ r⁻¹ * ∫ t in Ioo 0 r, ∫ x, |u (t, x) - a x| ∂torusMeasure d := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) (integral_nonneg fun t => hint_nn a t)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_timeStrip_zero τ) hlow hup
  -- averaged convergence at `T`
  have havgT : Tendsto (fun r : ℝ =>
      r⁻¹ * ∫ t in Ioo (T - r) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) := by
    have hup : ∀ᶠ r : ℝ in 𝓝[>] 0,
        r⁻¹ * ∫ t in Ioo (T - r) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d ≤
          timeStrip τ (Ioc (T - r) T) := by
      filter_upwards [Ioo_mem_nhdsGT hT] with r hr
      have hbound : ∀ᵐ t ∂(volume.restrict (Ioo (T - r) T)),
          ∫ x, |u (t, x) - b x| ∂torusMeasure d ≤ timeStrip τ (Ioc (T - r) T) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hNae] with t htr htN
        have htG : t ∈ G := ⟨⟨by linarith [htr.1, hr.2], htr.2⟩, htN⟩
        have h1 : ∫ x, |u (t, x) - b x| ∂torusMeasure d ≤ timeStrip τ (Ioc (T - (T - t)) T) :=
          hbL t htG
        rw [sub_sub_cancel] at h1
        exact h1.trans (timeStrip_mono (Ioc_subset_Ioc_left htr.1.le))
      have hI := integral_mono_of_nonneg (μ := volume.restrict (Ioo (T - r) T))
        (Eventually.of_forall fun t => hint_nn b t)
        (integrable_const (timeStrip τ (Ioc (T - r) T))) hbound
      rw [setIntegral_const] at hI
      have hvol : volume.real (Ioo (T - r) T) = r := by
        simp [measureReal_def, Real.volume_Ioo, hr.1.le]
      rw [hvol, smul_eq_mul] at hI
      calc r⁻¹ * ∫ t in Ioo (T - r) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d
          ≤ r⁻¹ * (r * timeStrip τ (Ioc (T - r) T)) :=
            mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hr.1.le)
        _ = timeStrip τ (Ioc (T - r) T) := by field_simp [hr.1.ne']
    have hlow : ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 ≤ r⁻¹ * ∫ t in Ioo (T - r) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) (integral_nonneg fun t => hint_nn b t)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_timeStrip_top hτ) hlow hup
  -- the `L¹` bound
  have hbd : ∀ c : UnitAddTorus (Fin d) → ℝ, Integrable c (torusMeasure d) →
      (∀ t ∈ G, ∫ x, |u (t, x) - c x| ∂torusMeasure d ≤ V) →
      T * ∫ x, |c x| ∂torusMeasure d ≤ (∫ z, |u z| ∂cylinderMeasure d T) + T * V := by
    intro c hc hcV
    have hu' : Integrable (fun z => |u z|)
        ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hu.abs
    have hJ : Integrable (fun t => ∫ x, |u (t, x)| ∂torusMeasure d)
        (volume.restrict (Ioo 0 T)) := hu'.integral_prod_left
    have hfub := cylinder_fubini (T := T) hu.abs
    have hmono : ∫ t in Ioo 0 T, (∫ x, |c x| ∂torusMeasure d) ≤
        ∫ t in Ioo 0 T, ((∫ x, |u (t, x)| ∂torusMeasure d) + V) := by
      refine integral_mono_ae (integrable_const _) (hJ.add (integrable_const V)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hNae] with t htm htN
      have htG : t ∈ G := ⟨htm, htN⟩
      exact (integral_abs_le_add (hGint t htG) hc).trans (add_le_add_right (hcV t htG) _)
    rw [setIntegral_const, integral_add hJ (integrable_const V), setIntegral_const,
      ← hfub] at hmono
    have hvol : volume.real (Ioo 0 T) = T := by
      simp [measureReal_def, Real.volume_Ioo, hT.le]
    rw [hvol, smul_eq_mul, smul_eq_mul] at hmono
    exact hmono
  have h1 := hbd a ha (fun t ht => (haL t ht).trans (timeStrip_le_total _))
  have h2 := hbd b hb (fun t ht => (hbL t ht).trans (timeStrip_le_total _))
  refine ⟨a, b, ⟨hT, hu, ha, hb, havg0, havgT⟩, ?_⟩
  have key : (∫ x, |a x| ∂torusMeasure d) + (∫ x, |b x| ∂torusMeasure d) ≤
      (2 * (∫ z, |u z| ∂cylinderMeasure d T) + 2 * (T * V)) / T := by
    rw [le_div_iff₀ hT]
    nlinarith [h1, h2]
  refine key.trans (le_of_eq ?_)
  field_simp

end Traces

end

end AnalysisBase.BoundedVariation
