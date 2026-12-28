/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevDensity
import AnalysisBase.Sobolev.BoxTrace
import AnalysisBase.Domains.BoxMeasureGreen

/-!
# The trace of `W^{1,p}(Ω)` on the boundary of a box

For a nondegenerate box `Ω = boxOpen a b ⊆ ℝ^{n+1}` and `1 ≤ p < ∞`, the restriction of smooth
functions to `∂Ω` extends to a bounded linear operator
`boxTrace : W^{1,p}(Ω) → L^p(∂Ω, σ)` (Evans, §5.5, Theorem 1; Brezis, Theorem 9.15), where `σ`
is the surface measure `surfaceMeasure a b`. The extension rests on the trace inequality of
`BoxTrace.box_c1_face_trace_le` for functions of class `C¹` and on the density of smooth functions
(`BoxSobolevDensity.exists_contDiff_approx`).

* `boxTrace a b p`: the operator, with `boxTrace_smooth` (agreement with the restriction for
  smooth functions, for `ψ` smooth on the whole space) and `norm_boxTrace_le`
  (`‖tr u‖_{L^p(σ)} ≤ C ‖u‖_{W^{1,p}}`).
* `boxTrace_green`: **Green's formula for Sobolev functions**
  `∫_Ω (u ∂ᵢφ + ∂ᵢu φ) = ∫_{∂Ω} tr(u) φ νᵢ dσ` for `u ∈ W^{1,p}(Ω)` and `φ` of class `C¹`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.BoxSobolev

noncomputable section

set_option linter.unusedSectionVars false

/-! ### Abstract extension by density -/

section Extension

variable {X Y S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] [AddCommGroup S] [Module ℝ S]

/-- A linear map `T : S → Y` bounded by `‖J s‖` for a linear `J : S → X` with dense range
factors through a bounded operator `L : X → Y`. -/
theorem exists_continuousLinearMap_extension (J : S →ₗ[ℝ] X) (hJ : DenseRange J)
    (T : S →ₗ[ℝ] Y) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ s, ‖T s‖ ≤ C * ‖J s‖) :
    ∃ L : X →L[ℝ] Y, (∀ s, L (J s) = T s) ∧ ∀ x, ‖L x‖ ≤ C * ‖x‖ := by
  refine ⟨T.extendOfNorm J, fun s => LinearMap.extendOfNorm_eq hJ ⟨C, hT⟩ s, fun x => ?_⟩
  refine hJ.induction_on x (isClosed_le (continuous_norm.comp (T.extendOfNorm J).continuous)
    (continuous_const.mul continuous_norm)) fun s => ?_
  rw [LinearMap.extendOfNorm_eq hJ ⟨C, hT⟩ s]
  exact hT s

end Extension

/-! ### Norms of measures: sums and face measures -/

section FaceNorms

/-- The `L^p` norm for a sum of two measures, `1 ≤ p < ∞`, of a continuous function. -/
theorem eLpNorm_add_measure_le_add {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : α → ℝ}
    (hf : Continuous f) (μ ν : Measure α) :
    eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have hm0 : AEStronglyMeasurable f (μ + ν) := hf.aestronglyMeasurable
  have hm1 : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable f ν := hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hm0,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hm1,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hm2, lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
    (by rw [div_le_one hq0]; exact hq)

/-- The `L^p` norm for a finite sum of measures. -/
theorem eLpNorm_sum_measure_le {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : α → ℝ}
    (hf : Continuous f) (s : Finset ι) (ν : ι → Measure α) :
    eLpNorm f p (∑ i ∈ s, ν i) ≤ ∑ i ∈ s, eLpNorm f p (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (eLpNorm_add_measure_le_add hp hp_top hf _ _).trans (add_le_add le_rfl ih)

variable {n : ℕ} (a b : Fin (n + 1) → ℝ)

theorem measurable_insertNth (i : Fin (n + 1)) (c : ℝ) :
    Measurable (fun y : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c y) := by
  have : (fun y : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c y) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm ∘ (Prod.mk c) := by
    funext y; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [this]
  exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurable.comp
    measurable_prodMk_left

/-- **A face measure is the image of Lebesgue measure on the face under the inclusion.** -/
theorem faceMeasure_eq_map (i : Fin (n + 1)) (c : ℝ) :
    faceMeasure a b i c = Measure.map (fun y : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c y)
      (volume.restrict (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) := by
  refine Measure.ext fun s hs => ?_
  have hmeas := measurable_insertNth i c
  haveI : IsFiniteMeasure (volume.restrict (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have h1 := integral_faceMeasure a b i c (s.indicator 1)
  rw [integral_indicator_one hs, measureReal_def] at h1
  have h2 : ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      s.indicator 1 (Fin.insertNth (α := fun _ => ℝ) i c y) =
      ((volume.restrict (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)))
        ((fun y : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c y) ⁻¹' s)).toReal := by
    have : (fun y => s.indicator (1 : (Fin (n + 1) → ℝ) → ℝ)
        (Fin.insertNth (α := fun _ => ℝ) i c y)) =
        ((fun y : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c y) ⁻¹' s).indicator 1 := by
      funext y; by_cases hy : Fin.insertNth (α := fun _ => ℝ) i c y ∈ s <;> simp [hy]
    rw [this, integral_indicator_one (hmeas hs), measureReal_def]
  rw [Measure.map_apply hmeas hs]
  have hfin : faceMeasure a b i c s ≠ ⊤ := measure_ne_top _ _
  have hfin2 : (volume.restrict (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)))
      ((fun y : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c y) ⁻¹' s) ≠ ⊤ :=
    measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hfin hfin2).1 (h1.trans h2)

/-- The `L^p` norm over a face is the `L^p` norm of the slice over the `n`-dimensional box. -/
theorem eLpNorm_faceMeasure (i : Fin (n + 1)) (c : ℝ) {p : ℝ≥0∞} {ψ : (Fin (n + 1) → ℝ) → ℝ}
    (hψ : Continuous ψ) :
    eLpNorm ψ p (faceMeasure a b i c) =
      eLpNorm (fun y : Fin n → ℝ => ψ (Fin.insertNth (α := fun _ => ℝ) i c y)) p
        (volume.restrict (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) := by
  rw [faceMeasure_eq_map,
    eLpNorm_map_measure (by rw [← faceMeasure_eq_map]; exact hψ.aestronglyMeasurable)
      (measurable_insertNth i c).aemeasurable]
  rfl

end FaceNorms

/-! ### Smooth functions and their Sobolev classes -/

section Smooth

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

/-- The vector space of functions of class `C^∞` on the whole space. -/
def smoothSub (n : ℕ) : Submodule ℝ ((Fin (n + 1) → ℝ) → ℝ) where
  carrier := {ψ | ContDiff ℝ ∞ ψ}
  add_mem' := fun {f g} (h1 : ContDiff ℝ ∞ f) (h2 : ContDiff ℝ ∞ g) =>
    (h1.add h2 : ContDiff ℝ ∞ (f + g))
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (0 : (Fin (n + 1) → ℝ) → ℝ))
  smul_mem' := fun c ψ (h : ContDiff ℝ ∞ ψ) => (h.const_smul c : ContDiff ℝ ∞ (c • ψ))

theorem mem_smoothSub_iff {ψ : (Fin (n + 1) → ℝ) → ℝ} : ψ ∈ smoothSub n ↔ ContDiff ℝ ∞ ψ :=
  Iff.rfl

theorem contDiff_smoothSub (ψ : smoothSub n) : ContDiff ℝ ∞ ψ.1 := mem_smoothSub_iff.1 ψ.2

theorem contDiffAt_smooth (ψ : smoothSub n) : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 ψ.1 x :=
  fun x _ => (contDiff_smoothSub ψ).contDiffAt.of_le (by simp)

/-- The Sobolev element of a smooth function, as a linear map. -/
def smoothToW (hlt : ∀ i, a i < b i) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    smoothSub n →ₗ[ℝ] BoxW1p a b p where
  toFun ψ := ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth ψ) p
  map_add' ψ φ := by
    apply value_injective
    apply Lp.ext
    filter_upwards [value_ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth (ψ + φ)) p,
      value_ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth ψ) p,
      value_ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth φ) p,
      Lp.coeFn_add (value (ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth ψ) p))
        (value (ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth φ) p))] with x h1 h2 h3 h4
    simp only [map_add, h4, Pi.add_apply, h2, h3] at h1 ⊢
    exact h1
  map_smul' c ψ := by
    apply value_injective
    apply Lp.ext
    filter_upwards [value_ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth (c • ψ)) p,
      value_ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth ψ) p,
      Lp.coeFn_smul c (value (ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth ψ) p))]
      with x h1 h2 h3
    simp only [map_smul, h3, Pi.smul_apply, h2, RingHom.id_apply] at h1 ⊢
    exact h1

theorem denseRange_smoothToW (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    DenseRange (smoothToW (a := a) (b := b) hlt p) := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  obtain ⟨ψ, hψ, h⟩ := exists_contDiff_approx hlt hp_top u hε
  exact ⟨⟨ψ, (mem_smoothSub_iff.2 hψ)⟩, by rw [dist_comm, dist_eq_norm]; exact h⟩

end Smooth

/-! ### The trace inequality for smooth functions -/

section Inequality

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

theorem memLp_surface_of_continuous (hle : a ≤ b) {p : ℝ≥0∞} {ψ : (Fin (n + 1) → ℝ) → ℝ}
    (hψ : Continuous ψ) : MemLp ψ p (surfaceMeasure a b) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hψ.continuousOn
  exact MemLp.of_bound hψ.aestronglyMeasurable C
    ((surfaceMeasure_ae_mem_Icc a b hle).mono fun x hx => hC x hx)

/-- The `L^p` norm of the value of a Sobolev element is at most its norm. -/
theorem eLpNorm_value_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : BoxW1p a b p) :
    eLpNorm (⇑(value u)) p (boxMeasure a b) ≤ ENNReal.ofReal ‖u‖ := by
  have h : eLpNorm (⇑(value u)) p (boxMeasure a b) = ENNReal.ofReal ‖value u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [h]
  exact ENNReal.ofReal_le_ofReal (norm_value_le u)

/-- The `L^p` norm of a weak derivative of a Sobolev element is at most its norm. -/
theorem eLpNorm_gradient_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : BoxW1p a b p) (i : Fin (n + 1)) :
    eLpNorm (⇑(gradient i u)) p (boxMeasure a b) ≤ ENNReal.ofReal ‖u‖ := by
  have h : eLpNorm (⇑(gradient i u)) p (boxMeasure a b) = ENNReal.ofReal ‖gradient i u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [h]
  exact ENNReal.ofReal_le_ofReal (norm_gradient_le u i)

/-- The trace constant: the sum over the faces of the constants of the face inequalities. -/
def traceConst (a b : Fin (n + 1) → ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i, 2 * (ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹ +
    ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹))

theorem traceConst_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    traceConst a b p ≠ ⊤ := by
  unfold traceConst
  refine ENNReal.sum_ne_top.2 fun i _ => ?_
  refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  · refine ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top
    have : p.toReal⁻¹ ≤ 1 := by
      have hp : 1 ≤ p := Fact.out
      have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      exact inv_le_one_of_one_le₀ this
    linarith

theorem eLpNorm_smooth_le_norm (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ψ : smoothSub n) :
    eLpNorm ψ.1 p (boxMeasure a b) ≤ ENNReal.ofReal ‖smoothToW hlt p ψ‖ := by
  have h2 : eLpNorm (⇑(value (smoothToW hlt p ψ))) p (boxMeasure a b) =
      eLpNorm ψ.1 p (boxMeasure a b) :=
    eLpNorm_congr_ae (value_ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth ψ) p)
  rw [← h2]
  exact eLpNorm_value_le (smoothToW hlt p ψ)

theorem eLpNorm_partial_smooth_le_norm (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ψ : smoothSub n) (i : Fin (n + 1)) :
    eLpNorm (fun x => fderiv ℝ ψ.1 x (Pi.single i 1)) p (boxMeasure a b) ≤
      ENNReal.ofReal ‖smoothToW hlt p ψ‖ := by
  have h2 : eLpNorm (⇑(gradient i (smoothToW hlt p ψ))) p (boxMeasure a b) =
      eLpNorm (fun x => fderiv ℝ ψ.1 x (Pi.single i 1)) p (boxMeasure a b) :=
    eLpNorm_congr_ae
      (gradient_ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth ψ) p i)
  rw [← h2]
  exact eLpNorm_gradient_le (smoothToW hlt p ψ) i

/-- **The trace inequality on all of `∂Ω`, for a `C¹` function**: if the `L^p(Ω)` norms of `u`
and of its `n + 1` partial derivatives are at most `m`, the `L^p(σ)` norm of `u` is at most
`traceConst a b p * m`. -/
theorem eLpNorm_surface_le_of_bounds (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) {m : ℝ≥0∞}
    (h0 : eLpNorm u p (boxMeasure a b) ≤ m)
    (h1 : ∀ i, eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p (boxMeasure a b) ≤ m) :
    eLpNorm u p (surfaceMeasure a b) ≤ traceConst a b p * m := by
  have hle : a ≤ b := fun i => (hlt i).le
  have hface : ∀ i, ∀ c ∈ Icc (a i) (b i), eLpNorm u p (faceMeasure a b i c) ≤
      (ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹ + ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹)) *
        m := by
    intro i c hc
    rw [eLpNorm_faceMeasure a b i c hu.continuous]
    refine (box_c1_face_trace_le hle i (hlt i) hp (fun x _ => hu.contDiffAt) hc).trans ?_
    rw [← boxMeasure_eq_restrict_Icc, add_mul]
    exact add_le_add (mul_le_mul_right h0 _) (mul_le_mul_right (h1 i) _)
  unfold surfaceMeasure
  refine (eLpNorm_sum_measure_le hp hp_top hu.continuous _ _).trans ?_
  unfold traceConst
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (eLpNorm_add_measure_le_add hp hp_top hu.continuous _ _).trans ?_
  have h1 := hface i (a i) ⟨le_rfl, (hlt i).le⟩
  have h2 := hface i (b i) ⟨(hlt i).le, le_rfl⟩
  calc _ ≤ _ + _ := add_le_add h1 h2
    _ = 2 * _ * m := by ring

/-- **The trace inequality for smooth functions on all of `∂Ω`.** -/
theorem eLpNorm_surface_smooth_le (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (ψ : smoothSub n) :
    eLpNorm ψ.1 p (surfaceMeasure a b) ≤
      traceConst a b p * ENNReal.ofReal ‖smoothToW hlt p ψ‖ :=
  eLpNorm_surface_le_of_bounds hlt Fact.out hp_top ((contDiff_smoothSub ψ).of_le (by simp))
    (eLpNorm_smooth_le_norm hlt ψ) (eLpNorm_partial_smooth_le_norm hlt ψ)

end Inequality

/-! ### The trace operator -/

section Trace

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

/-- The restriction to `∂Ω` of a smooth function, as an element of `L^p(σ)`. -/
def traceSmooth (hlt : ∀ i, a i < b i) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    smoothSub n →ₗ[ℝ] Lp ℝ p (surfaceMeasure a b) where
  toFun ψ := (memLp_surface_of_continuous (fun i => (hlt i).le)
    (contDiff_smoothSub ψ).continuous).toLp ψ.1
  map_add' ψ φ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
      (memLp_surface_of_continuous (a := a) (b := b) (p := p) (fun i => (hlt i).le)
        (contDiff_smoothSub (ψ + φ)).continuous),
      MemLp.coeFn_toLp (memLp_surface_of_continuous (a := a) (b := b) (p := p)
        (fun i => (hlt i).le) (contDiff_smoothSub ψ).continuous),
      MemLp.coeFn_toLp (memLp_surface_of_continuous (a := a) (b := b) (p := p)
        (fun i => (hlt i).le) (contDiff_smoothSub φ).continuous),
      Lp.coeFn_add
        ((memLp_surface_of_continuous (a := a) (b := b) (p := p) (fun i => (hlt i).le)
          (contDiff_smoothSub ψ).continuous).toLp ψ.1)
        ((memLp_surface_of_continuous (a := a) (b := b) (p := p) (fun i => (hlt i).le)
          (contDiff_smoothSub φ).continuous).toLp φ.1)] with x h1 h2 h3 h4
    rw [h4, Pi.add_apply, h2, h3]
    exact h1
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
      (memLp_surface_of_continuous (a := a) (b := b) (p := p) (fun i => (hlt i).le)
        (contDiff_smoothSub (c • ψ)).continuous),
      MemLp.coeFn_toLp (memLp_surface_of_continuous (a := a) (b := b) (p := p)
        (fun i => (hlt i).le) (contDiff_smoothSub ψ).continuous),
      Lp.coeFn_smul c
        ((memLp_surface_of_continuous (a := a) (b := b) (p := p) (fun i => (hlt i).le)
          (contDiff_smoothSub ψ).continuous).toLp ψ.1)] with x h1 h2 h3
    rw [RingHom.id_apply, h3, Pi.smul_apply, h2]
    exact h1

theorem traceSmooth_apply (hlt : ∀ i, a i < b i) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ψ : smoothSub n) :
    traceSmooth hlt p ψ =ᵐ[surfaceMeasure a b] ψ.1 :=
  MemLp.coeFn_toLp (memLp_surface_of_continuous (a := a) (b := b) (p := p) (fun i => (hlt i).le)
    (contDiff_smoothSub ψ).continuous)

theorem norm_traceSmooth_le (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (ψ : smoothSub n) :
    ‖traceSmooth hlt p ψ‖ ≤ (traceConst a b p).toReal * ‖smoothToW hlt p ψ‖ := by
  have h := eLpNorm_surface_smooth_le hlt hp_top ψ
  rw [Lp.norm_def, eLpNorm_congr_ae (traceSmooth_apply hlt p ψ)]
  have hK : traceConst a b p ≠ ⊤ := traceConst_ne_top hp_top
  calc (eLpNorm ψ.1 p (surfaceMeasure a b)).toReal
      ≤ (traceConst a b p * ENNReal.ofReal ‖smoothToW hlt p ψ‖).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) h
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- **The trace operator** `W^{1,p}(Ω) → L^p(∂Ω)` on a box, `1 ≤ p < ∞`: the bounded linear
extension of the restriction of smooth functions. -/
theorem exists_boxTrace (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ∃ L : BoxW1p a b p →L[ℝ] Lp ℝ p (surfaceMeasure a b),
      (∀ ψ : smoothSub n, L (smoothToW hlt p ψ) = traceSmooth hlt p ψ) ∧
        ∀ u, ‖L u‖ ≤ (traceConst a b p).toReal * ‖u‖ :=
  exists_continuousLinearMap_extension (smoothToW hlt p) (denseRange_smoothToW hlt hp_top)
    (traceSmooth hlt p) ENNReal.toReal_nonneg (norm_traceSmooth_le hlt hp_top)

/-- **The trace operator of `W^{1,p}(Ω)` on the boundary of a box.** -/
def boxTrace (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    BoxW1p a b p →L[ℝ] Lp ℝ p (surfaceMeasure a b) :=
  (exists_boxTrace hlt hp_top).choose

/-- The trace of the Sobolev element of a smooth function is its restriction to `∂Ω`. -/
theorem boxTrace_smooth (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (ψ : smoothSub n) :
    boxTrace hlt hp_top (smoothToW hlt p ψ) = traceSmooth hlt p ψ :=
  (exists_boxTrace hlt hp_top).choose_spec.1 ψ

/-- **The trace inequality**: `‖tr u‖_{L^p(∂Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`. -/
theorem norm_boxTrace_le (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : BoxW1p a b p) : ‖boxTrace hlt hp_top u‖ ≤ (traceConst a b p).toReal * ‖u‖ :=
  (exists_boxTrace hlt hp_top).choose_spec.2 u

end Trace


/-! ### Green's formula for Sobolev functions -/

section Green

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

/-- Integration against an essentially bounded function is a continuous linear functional on
`L^p` of a finite measure. -/
def lpPairingTop {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ψ : α → ℝ} (hψ : MemLp ψ ⊤ μ) : Lp ℝ p μ →L[ℝ] ℝ :=
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q).flip ((hψ.mono_exponent le_top).toLp ψ)

theorem lpPairingTop_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : α → ℝ} (hψ : MemLp ψ ⊤ μ) (u : Lp ℝ p μ) :
    lpPairingTop μ hψ u = ∫ x, u x * ψ x ∂μ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  unfold lpPairingTop
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae ((ae_eq_refl u).mul (MemLp.coeFn_toLp _))

theorem measurable_boxNormal (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Measurable (fun x => boxNormal a b x i) := by
  unfold boxNormal
  refine Measurable.sub ?_ ?_ <;>
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const

theorem abs_boxNormal_le (hlt : ∀ i, a i < b i) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    |boxNormal a b x i| ≤ 1 := by
  unfold boxNormal
  have h0 := hlt i
  have hne : b i ≠ a i := h0.ne'
  have hne' : a i ≠ b i := h0.ne
  by_cases h1 : x i = b i
  · have h2 : x i ≠ a i := by intro h; linarith
    simp [h1, h2, hne]
  · by_cases h2 : x i = a i
    · simp [h1, h2, hne']
    · simp [h1, h2]

/-- **Green's formula for a Sobolev function and a `C¹` function on a box**:
`∫_Ω (u ∂ᵢφ + ∂ᵢu φ) = ∫_{∂Ω} tr(u) φ νᵢ dσ`, `u ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, `φ ∈ C¹`. -/
theorem boxTrace_green (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : BoxW1p a b p) {φ : (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin (n + 1)) :
    (∫ x, value u x * fderiv ℝ φ x (Pi.single i 1) ∂boxMeasure a b) +
        (∫ x, gradient i u x * φ x ∂boxMeasure a b) =
      ∫ x, boxTrace hlt hp_top u x * (φ x * boxNormal a b x i) ∂surfaceMeasure a b := by
  have hle : a ≤ b := fun j => (hlt j).le
  have hφc : Continuous φ := hφ.continuous
  have hdφc : Continuous (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hm1 : MemLp φ ⊤ (boxMeasure a b) :=
    memLp_top_boxMeasure_of_continuousOn a b hφc.continuousOn
  have hm2 : MemLp (fun x => fderiv ℝ φ x (Pi.single i 1)) ⊤ (boxMeasure a b) :=
    memLp_top_boxMeasure_of_continuousOn a b hdφc.continuousOn
  have hm3 : MemLp (fun x => φ x * boxNormal a b x i) ⊤ (surfaceMeasure a b) := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hφc.continuousOn
    refine MemLp.of_bound (hφc.aestronglyMeasurable.mul
      (measurable_boxNormal a b i).aestronglyMeasurable) C ?_
    filter_upwards [surfaceMeasure_ae_mem_Icc a b hle] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |φ x| * |boxNormal a b x i| ≤ C * 1 :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using hC x hx) (abs_boxNormal_le hlt x i)
            (abs_nonneg _) ((norm_nonneg _).trans (hC x hx))
      _ = C := mul_one C
  let Λ₁ : BoxW1p a b p →L[ℝ] ℝ :=
    (testPairing hm2).comp value + (testPairing hm1).comp (gradient i)
  let Λ₂ : BoxW1p a b p →L[ℝ] ℝ := (lpPairingTop (surfaceMeasure a b) hm3).comp
    (boxTrace hlt hp_top)
  have hΛ₁ : ∀ v, Λ₁ v = (∫ x, value v x * fderiv ℝ φ x (Pi.single i 1) ∂boxMeasure a b) +
      (∫ x, gradient i v x * φ x ∂boxMeasure a b) := by
    intro v
    simp only [Λ₁, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      testPairing_apply]
  have hΛ₂ : ∀ v, Λ₂ v = ∫ x, boxTrace hlt hp_top v x * (φ x * boxNormal a b x i)
      ∂surfaceMeasure a b := by
    intro v
    simp only [Λ₂, ContinuousLinearMap.comp_apply, lpPairingTop_apply]
  rw [← hΛ₁, ← hΛ₂]
  refine (denseRange_smoothToW hlt hp_top).induction_on u (isClosed_eq Λ₁.continuous Λ₂.continuous)
    fun ψ => ?_
  rw [hΛ₁, hΛ₂, boxTrace_smooth]
  have hψ := contDiffAt_smooth (a := a) (b := b) ψ
  have hfun := value_ofContDiffAt (fun j => (hlt j).le) hψ p
  have hgrad := gradient_ofContDiffAt (fun j => (hlt j).le) hψ p i
  have e1 : ∫ x, value (smoothToW hlt p ψ) x * fderiv ℝ φ x (Pi.single i 1) ∂boxMeasure a b =
      ∫ x, ψ.1 x * fderiv ℝ φ x (Pi.single i 1) ∂boxMeasure a b :=
    integral_congr_ae (hfun.mono fun x hx => by simp [smoothToW, hx])
  have e2 : ∫ x, gradient i (smoothToW hlt p ψ) x * φ x ∂boxMeasure a b =
      ∫ x, φ x * fderiv ℝ ψ.1 x (Pi.single i 1) ∂boxMeasure a b :=
    integral_congr_ae (hgrad.mono fun x hx => by simp [smoothToW, hx, mul_comm])
  have e3 : ∫ x, traceSmooth hlt p ψ x * (φ x * boxNormal a b x i) ∂surfaceMeasure a b =
      ∫ x, (ψ.1 x * φ x) * boxNormal a b x i ∂surfaceMeasure a b :=
    integral_congr_ae ((traceSmooth_apply hlt p ψ).mono fun x hx => by simp [hx, mul_assoc])
  rw [e1, e2, e3]
  exact box_integration_by_parts_surface hlt hψ (fun x _ => hφ.contDiffAt) i

end Green

end

end AnalysisBase.Sobolev.BoxSobolev
