/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfKernelLebesgueCylinder
import AnalysisBase.BoundedVariation.HalfMollifierTerminal
import AnalysisBase.BoundedVariation.TerminalExtension
import AnalysisBase.BoundedVariation.CylinderSobolevBridge

/-!
# The half mollification only sees the almost-everywhere class

The half mollification `halfMollify k f z = ∫ f̃(z + v) k(v) dv` depends on `f` only through its
class modulo null sets of `(volume.restrict I).prod (torusMeasure d)`, provided the kernel is
supported in the time window `I - z.1`. Consequences:

* `halfMollify_congr_ae`;
* `tendsto_eLpNorm_halfMollify_cylinder_aesm`: the `L^p` convergence
  `tendsto_eLpNorm_halfMollify_cylinder` for an almost-everywhere strongly measurable `f`
  (the paper's `main.tex` 2330-2332 for a function given up to a null set);
* `memLp_extendTerminal`: `υ*` is in `L^p((-2,T+2) × 𝕋ᵈ)` if `υ ∈ L^p` and `u_T` is bounded;
* `tendsto_torusMollify_L1`: `ζ̄_ξ * a → a` in `L¹(𝕋ᵈ)` for `a ∈ L¹(𝕋ᵈ)` (the term
  `υ(0,·) - ζ̄_ξ * υ(0,·)` of `main.tex` 2330-2337).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The map `(t, y) ↦ (t, [y])` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_liftMap (I : Set ℝ) :
    QuasiMeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, torusQuotient d p.2))
      ((volume.restrict I).prod volume) ((volume.restrict I).prod (torusMeasure d)) := by
  refine ⟨measurable_fst.prodMk ((torusQuotient_continuous d).measurable.comp measurable_snd), ?_⟩
  have hq := AnalysisBase.Domains.PeriodicYoung.quotient_quasiMeasurePreserving d
  have h : Measure.map (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, torusQuotient d p.2))
      ((volume.restrict I).prod volume) =
      (volume.restrict I).prod (Measure.map (torusQuotient d) volume) := by
    have := Measure.map_prod_map (volume.restrict I) (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (f := id) (g := torusQuotient d) measurable_id (torusQuotient_continuous d).measurable
    rw [Measure.map_id] at this
    exact this.symm ▸ rfl
  rw [h]
  exact Measure.AbsolutelyContinuous.prod (Measure.AbsolutelyContinuous.refl _)
    hq.absolutelyContinuous

/-- Functions that agree almost everywhere on `I × 𝕋ᵈ` have lifts that agree almost everywhere on
`I × ℝᵈ`. -/
theorem ae_periodicLift_eq {I : Set ℝ} {f f' : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : f =ᵐ[(volume.restrict I).prod (torusMeasure d)] f') :
    ∀ᵐ w ∂((volume.restrict I).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      periodicLift f w = periodicLift f' w :=
  QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving_liftMap I) h

/-- **The half mollification only depends on the almost-everywhere class** of `f` on `I × 𝕋ᵈ`,
if the kernel `k` is supported in the time window `{v | z.1 + v.1 ∈ I}`. -/
theorem halfMollify_congr_ae {I : Set ℝ} (hI : MeasurableSet I)
    {f f' : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : f =ᵐ[(volume.restrict I).prod (torusMeasure d)] f')
    (k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d))
    (hz : ∀ v, k v ≠ 0 → z.1 + v.1 ∈ I) : halfMollify k f z = halfMollify k f' z := by
  have h1 := ae_periodicLift_eq h
  have e : (volume.restrict I).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (I ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [e] at h1
  have h2 : ∀ᵐ w ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
      w ∈ I ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) → periodicLift f w = periodicLift f' w :=
    (ae_restrict_iff' (hI.prod MeasurableSet.univ)).1 h1
  have h3 := (measurePreserving_add_left (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    z).quasiMeasurePreserving.ae h2
  unfold halfMollify
  refine integral_congr_ae ?_
  filter_upwards [h3] with v hv
  by_cases hk : k v = 0
  · simp [hk]
  · have := hv ⟨hz v hk, mem_univ _⟩
    rw [this]

/-- **`L^p` convergence of half mollifications on the periodic cylinder** for an almost-everywhere
strongly measurable `f` (`tendsto_eLpNorm_halfMollify_cylinder` needs `Measurable f`). -/
theorem tendsto_eLpNorm_halfMollify_cylinder_aesm {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d)))
    {ι : Type*} {l : Filter ι} {k : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk0 : ∀ i v, 0 ≤ k i v) (hkc : ∀ i, Continuous (k i)) (hkcs : ∀ i, HasCompactSupport (k i))
    (hk1 : ∀ i, ∫ v, k i v = 1) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hsupp : ∀ i v, k i v ≠ 0 → ‖v‖ ≤ r i) :
    Tendsto (fun i => eLpNorm (fun q => halfMollify (k i) f (cylinderSection d q) - f q) p
      (cylinderMeasure d T)) l (𝓝 0) := by
  set I : Set ℝ := Ioo (-2) (T + 2) with hI
  set ν := (volume.restrict I).prod (torusMeasure d) with hν
  have hfm : AEStronglyMeasurable f ν := hf.aestronglyMeasurable
  set f' := hfm.mk f with hf'
  have hf'm : Measurable f' := hfm.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[ν] f' := hfm.ae_eq_mk
  have hf'L : MemLp f' p ν := hf.ae_eq hff'
  have main := tendsto_eLpNorm_halfMollify_cylinder hp1 hpt hf'm hf'L hk0 hkc hkcs hk1 hr hsupp
  have hsub : Ioo 0 T ⊆ I := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hac : cylinderMeasure d T ≪ ν :=
    Measure.AbsolutelyContinuous.prod (Measure.restrict_mono hsub le_rfl).absolutelyContinuous
      (Measure.AbsolutelyContinuous.refl _)
  have hae : f =ᵐ[cylinderMeasure d T] f' := hac.ae_eq hff'
  refine main.congr' ?_
  filter_upwards [hr.eventually (gt_mem_nhds one_pos)] with i hi
  refine eLpNorm_congr_ae ?_
  have ht : ∀ᵐ q ∂cylinderMeasure d T, q.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hae, ht] with q hq1 hq2
  have := halfMollify_congr_ae (I := I) measurableSet_Ioo hff' (k i) (cylinderSection d q)
    (fun v hv => by
      have h1 : ‖v‖ < 1 := lt_of_le_of_lt (hsupp i v hv) hi
      have h2 : ‖v.1‖ < 1 := lt_of_le_of_lt (norm_fst_le _) h1
      rw [Real.norm_eq_abs, abs_lt] at h2
      simp only [cylinderSection]
      exact ⟨by linarith [hq2.1, h2.1], by linarith [hq2.2, h2.2]⟩)
  simp only [this, hq1]

/-- The half mollification of a function of the space variable only is its torus mollification,
at every time. -/
theorem halfMollify_comp_snd {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ : ℝ}
    (hζt : Function.support ζt ⊆ Ioo 0 1) (hint : ∫ s, ζt s = 1) (hτ : 0 < τ)
    (a : UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    halfMollify (halfKernel ζt ζx τ ξ) (fun q : ℝ × UnitAddTorus (Fin d) => a q.2) (t, x) =
      torusMollify ζx ξ a x :=
  halfMollify_halfKernel_terminal hζt hint hτ a (fun _ _ => rfl) x

theorem integrable_comp_snd_strip {a : UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (torusMeasure d)) {I : Set ℝ} (hI : volume I ≠ ⊤) :
    Integrable (fun q : ℝ × UnitAddTorus (Fin d) => a q.2)
      ((volume.restrict I).prod (torusMeasure d)) := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I) := integrableOn_const hI
  simpa using h1.mul_prod ha

/-- The torus mollification is continuous on `ℝᵈ`. -/
theorem continuous_torusMollify {a : UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (torusMeasure d)) {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζt : ContDiff ℝ ∞ ζt) (hζx : ContDiff ℝ ∞ ζx) (hζts : Function.support ζt ⊆ Ioo 0 1)
    (hζxs : Function.support ζx ⊆ Metric.closedBall 0 1) (hζt1 : ∫ s, ζt s = 1) {ξ : ℝ}
    (hξ : 0 < ξ) : Continuous (torusMollify ζx ξ a) := by
  have hloc : LocallyIntegrable (periodicLift fun q : ℝ × UnitAddTorus (Fin d) => a q.2) volume :=
    locallyIntegrable_periodicLift fun R => integrable_comp_snd_strip ha measure_Icc_lt_top.ne
  have h := (contDiff_halfMollify (contDiff_halfKernel (τ := ξ) (ξ := ξ) hζt hζx)
    (hasCompactSupport_halfKernel hζts hζxs hξ hξ) hloc).continuous
  have h2 := h.comp (continuous_const.prodMk continuous_id : Continuous fun x :
    EuclideanSpace ℝ (Fin d) => ((0 : ℝ), x))
  refine h2.congr fun x => ?_
  exact halfMollify_comp_snd hζts hζt1 hξ a 0 x

/-- **`ζ̄_ξ * a → a` in `L¹(𝕋ᵈ)`** for `a ∈ L¹(𝕋ᵈ)` and `ξₙ → 0` (`main.tex` 2330-2337: the
last convergence of the proof of `lem:trace-approx`), from the `L¹` convergence of the half
mollification of `(t,x) ↦ a(x)`. -/
theorem tendsto_torusMollify_L1 {a : UnitAddTorus (Fin d) → ℝ} (ha : Integrable a (torusMeasure d))
    {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} (hζt : ContDiff ℝ ∞ ζt)
    (hζx : ContDiff ℝ ∞ ζx) (hζts : Function.support ζt ⊆ Ioo 0 1)
    (hζxs : Function.support ζx ⊆ Metric.closedBall 0 1) (hζt0 : ∀ s, 0 ≤ ζt s)
    (hζx0 : ∀ y, 0 ≤ ζx y) (hζt1 : ∫ s, ζt s = 1) (hζx1 : ∫ y, ζx y = 1)
    {ξ : ℕ → ℝ} (hξ0 : ∀ n, 0 < ξ n) (hξl : Tendsto ξ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |torusMollify ζx (ξ n) a (torusSection d x) - a x| ∂torusMeasure d)
      atTop (𝓝 0) := by
  set f : ℝ × UnitAddTorus (Fin d) → ℝ := fun q => a q.2 with hfdef
  have hfI : ∀ (I : Set ℝ), volume I ≠ ⊤ →
      Integrable f ((volume.restrict I).prod (torusMeasure d)) := fun I hI =>
    integrable_comp_snd_strip ha hI
  have hmem : MemLp f 1 ((volume.restrict (Ioo (-2) (1 + 2))).prod (torusMeasure d)) :=
    memLp_one_iff_integrable.2 (hfI _ measure_Ioo_lt_top.ne)
  have hmain := tendsto_eLpNorm_halfMollify_cylinder_aesm (p := 1) le_rfl ENNReal.one_ne_top
    (T := 1) hmem (l := atTop) (k := fun n => halfKernel ζt ζx (ξ n) (ξ n))
    (fun n v => halfKernel_nonneg hζt0 hζx0 (hξ0 n) (hξ0 n) v)
    (fun n => (contDiff_halfKernel hζt hζx).continuous)
    (fun n => hasCompactSupport_halfKernel hζts hζxs (hξ0 n) (hξ0 n))
    (fun n => integral_halfKernel hζt1 hζx1 (hξ0 n) (hξ0 n)) (r := fun n => ξ n + ξ n)
    (by simpa using hξl.add hξl)
    (fun n v hv => norm_le_of_halfKernel_ne_zero hζts hζxs (hξ0 n) (hξ0 n) hv)
  have hcont : ∀ n, Continuous (fun x => torusMollify ζx (ξ n) a x) := fun n =>
    continuous_torusMollify ha hζt hζx hζts hζxs hζt1 (hξ0 n)
  set g : ℕ → UnitAddTorus (Fin d) → ℝ := fun n x =>
    torusMollify ζx (ξ n) a (torusSection d x) - a x with hg
  have hgm : ∀ n, AEStronglyMeasurable (g n) (torusMeasure d) := fun n =>
    (((hcont n).measurable.comp (torusSection_measurable d)).aestronglyMeasurable).sub
      ha.aestronglyMeasurable
  have heq : ∀ n, eLpNorm (fun q => halfMollify (halfKernel ζt ζx (ξ n) (ξ n)) f
        (cylinderSection d q) - f q) 1 (cylinderMeasure d 1) =
      ∫⁻ x, ‖g n x‖ₑ ∂torusMeasure d := by
    intro n
    have hfun : (fun q : ℝ × UnitAddTorus (Fin d) =>
        halfMollify (halfKernel ζt ζx (ξ n) (ξ n)) f (cylinderSection d q) - f q) =
        fun q => g n q.2 := by
      funext q
      simp only [cylinderSection, hfdef, hg]
      rw [halfMollify_comp_snd hζts hζt1 (hξ0 n) a q.1 (torusSection d q.2)]
    rw [hfun, eLpNorm_one_eq_lintegral_enorm]
    have : (fun q : ℝ × UnitAddTorus (Fin d) => ‖g n q.2‖ₑ) =
        fun q => (1 : ℝ≥0∞) * ‖g n q.2‖ₑ := by
      funext q; rw [one_mul]
    rw [this, cylinderMeasure, lintegral_prod_mul aemeasurable_const (hgm n).aemeasurable.enorm]
    · simp [Real.volume_Ioo]
    · exact (hgm n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hlim : Tendsto (fun n => ∫⁻ x, ‖g n x‖ₑ ∂torusMeasure d) atTop (𝓝 0) := by
    simpa only [heq] using hmain
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simp only [Function.comp_def, ENNReal.toReal_zero] at this
  refine this.congr fun n => ?_
  rw [← integral_norm_eq_lintegral_enorm (hgm n)]
  simp only [hg, Real.norm_eq_abs]

/-- The extension `υ*` by the terminal value is in `L^p((-2,T+2) × 𝕋ᵈ)` when `υ ∈ L^p` on the
cylinder and `u_T` is essentially bounded. -/
theorem memLp_extendTerminal {p : ℝ≥0∞} {T : ℝ} (hT : 0 < T) {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : MemLp u p (cylinderMeasure d T)) {uT : UnitAddTorus (Fin d) → ℝ}
    (huT : MemLp uT ⊤ (torusMeasure d)) :
    MemLp (extendTerminal T u uT) p
      ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d)) := by
  set I : Set ℝ := Ioo (-2) (T + 2) with hI
  set ν := (volume.restrict I).prod (torusMeasure d) with hν
  set S : Set (ℝ × UnitAddTorus (Fin d)) := Ioo 0 T ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hsub : Ioo 0 T ⊆ I := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  haveI : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hres : ν.restrict S = cylinderMeasure d T := by
    rw [hν, hS, ← Measure.restrict_prod_eq_prod_univ (μ := volume.restrict I)
      (ν := torusMeasure d) (Ioo 0 T), Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 hsub]
    rfl
  have h1 : MemLp (S.indicator u) p ν := by
    rw [memLp_indicator_iff_restrict hSm.nullMeasurableSet, hres]
    exact hu
  obtain ⟨C, hC⟩ := exists_ae_bound_of_memLp_top huT
  have h2 : MemLp (fun z : ℝ × UnitAddTorus (Fin d) =>
      (Ici T).indicator (fun _ => (1 : ℝ)) z.1 * uT z.2) p ν := by
    refine MemLp.of_bound (C := C) ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact ((measurable_const.indicator measurableSet_Ici).comp
          measurable_fst).aestronglyMeasurable
      · exact huT.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
    · have := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict I)
        (ν := torusMeasure d)).ae hC
      filter_upwards [this] with z hz
      rw [norm_mul]
      have h0 : ‖(Ici T).indicator (fun _ => (1 : ℝ)) z.1‖ ≤ 1 := by
        by_cases h : z.1 ∈ Ici T <;> simp [h]
      calc _ ≤ 1 * C := mul_le_mul h0 hz (norm_nonneg _) zero_le_one
        _ = C := one_mul C
  refine (h1.add h2).ae_eq (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  by_cases hz0 : z.1 ≤ 0
  · have : z.1 < T := lt_of_le_of_lt hz0 hT
    simp [extendTerminal, hz0, hS, indicator, not_le.2 this]
  · by_cases hzT : z.1 < T
    · rw [extendTerminal_of_mem (not_le.1 hz0) hzT]
      simp [hS, indicator, not_le.1 hz0, hzT, not_le.2 hzT]
    · rw [extendTerminal_of_ge hT (not_lt.1 hzT)]
      simp [hS, indicator, hzT, not_lt.1 hzT]

end

end AnalysisBase.BoundedVariation
