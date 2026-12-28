/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeakSobolev
import AnalysisBase.Sobolev.BoxSobolevDilation
import AnalysisBase.Domains.SignedDistance

/-!
# Dilation of a Sobolev function on an open set

For `x₀ ∈ E` and `0 < t`, the dilation `D_t x = x₀ + t • (x - x₀)` (`BoxSobolev.dil x₀ t`)
is a linear change of variables. If `u ∈ W^{1,p}(U)` then `u ∘ D_t` lies in `W^{1,p}(D_t⁻¹ U)`
with weak derivative `t • (g ∘ D_t)`.

* `map_restrict_preimage_dil`: how a dilation transports the restricted Haar measure.
* `locallyIntegrableOn_comp_dil`, `memLp_comp_dil_preimage`: integrability on `D_t⁻¹ U`.
* `HasWeakDerivOn.comp_dil`, `MemW1pOn.comp_dil`: the weak derivative of `u ∘ D_t`.
* `closure_subset_preimage_dil`: for `Ω` convex and open, `x₀ ∈ Ω` and `0 ≤ t < 1`,
  `closure Ω ⊆ D_t⁻¹ Ω`, so `u ∘ D_t` is defined on a neighbourhood of `closure Ω`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Set E} {u : E → ℝ} {g : E → E →L[ℝ] ℝ}

/-- **A dilation transports the restricted Haar measure**: the image of `μ` restricted to
`D⁻¹ S` under `D = dil c r` is `(r ^ d)⁻¹ • (μ restricted to S)`. -/
theorem map_restrict_preimage_dil (c : E) {r : ℝ} (hr : 0 < r) (S : Set E) :
    Measure.map (BoxSobolev.dil c r) (μ.restrict (BoxSobolev.dil c r ⁻¹' S)) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • μ.restrict S := by
  have hemb := BoxSobolev.measurableEmbedding_dil c hr.ne'
  rw [← hemb.restrict_map, BoxSobolev.map_dil c hr, Measure.restrict_smul]

/-- A function in `L^p(S)` composed with a dilation lies in `L^p(D⁻¹ S)`. -/
theorem memLp_comp_dil_preimage {α : Type*} [NormedAddCommGroup α] {p : ℝ≥0∞} (c : E) {r : ℝ}
    (hr : 0 < r) {S : Set E} {f : E → α} (hf : MemLp f p (μ.restrict S)) :
    MemLp (fun x => f (BoxSobolev.dil c r x)) p (μ.restrict (BoxSobolev.dil c r ⁻¹' S)) := by
  have hemb := BoxSobolev.measurableEmbedding_dil c hr.ne'
  have h2 : MemLp f p
      (Measure.map (BoxSobolev.dil c r) (μ.restrict (BoxSobolev.dil c r ⁻¹' S))) := by
    rw [map_restrict_preimage_dil c hr]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (hemb.memLp_map_measure_iff).1 h2

/-- A locally integrable function on `U`, composed with a dilation, is locally integrable on
`D⁻¹ U`. -/
theorem locallyIntegrableOn_comp_dil {α : Type*} [NormedAddCommGroup α] (c : E) {r : ℝ}
    (hr : 0 < r) (hU : IsOpen U) {f : E → α} (hf : LocallyIntegrableOn f U μ) :
    LocallyIntegrableOn (fun x => f (BoxSobolev.dil c r x)) (BoxSobolev.dil c r ⁻¹' U) μ := by
  have hemb := BoxSobolev.measurableEmbedding_dil c hr.ne'
  have hUt : IsOpen (BoxSobolev.dil c r ⁻¹' U) := hU.preimage (BoxSobolev.continuous_dil c r)
  rw [locallyIntegrableOn_iff hUt.isLocallyClosed]
  intro K hK hKc
  have hKc' : IsCompact (BoxSobolev.dil c r '' K) :=
    hKc.image (BoxSobolev.continuous_dil c r)
  have hsub : BoxSobolev.dil c r '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact hK hx
  have h1 : IntegrableOn f (BoxSobolev.dil c r '' K) μ :=
    hf.integrableOn_compact_subset hsub hKc'
  have hpre : BoxSobolev.dil c r ⁻¹' (BoxSobolev.dil c r '' K) = K :=
    hemb.injective.preimage_image K
  have h2 : Integrable f (Measure.map (BoxSobolev.dil c r)
      (μ.restrict (BoxSobolev.dil c r ⁻¹' (BoxSobolev.dil c r '' K)))) := by
    rw [map_restrict_preimage_dil c hr]
    exact h1.smul_measure ENNReal.ofReal_ne_top
  rw [hpre] at h2
  exact (hemb.integrable_map_iff).1 h2

/-- **The weak derivative of `u ∘ D_t`** on `D_t⁻¹ U` is `t • (g ∘ D_t)`, by the linear change of
variables `y = D_t x`. -/
theorem HasWeakDerivOn.comp_dil (hU : IsOpen U) (h : HasWeakDerivOn μ U u g) (c : E) {r : ℝ}
    (hr : 0 < r) :
    HasWeakDerivOn μ (BoxSobolev.dil c r ⁻¹' U) (fun x => u (BoxSobolev.dil c r x))
      (fun x => r • g (BoxSobolev.dil c r x)) := by
  refine ⟨locallyIntegrableOn_comp_dil c hr hU h.1,
    (locallyIntegrableOn_comp_dil c hr hU h.2.1).smul r, ?_⟩
  intro φ hφ v
  obtain ⟨hφs, hφc, hφts⟩ := hφ
  set φt : E → ℝ := fun y => φ (BoxSobolev.dil c r⁻¹ y) with hφt
  have hφt_smooth : ContDiff ℝ ∞ φt := hφs.comp (BoxSobolev.contDiff_dil c r⁻¹)
  have hφt_cs : HasCompactSupport φt :=
    hφc.comp_homeomorph (BoxSobolev.dilHomeo c (inv_ne_zero hr.ne'))
  have hφt_ts : tsupport φt ⊆ U := by
    set H := BoxSobolev.dilHomeo c (inv_ne_zero hr.ne') with hH
    have e1 : tsupport φt = H ⁻¹' tsupport φ := by
      unfold tsupport
      have : φt = φ ∘ H := rfl
      rw [this, Function.support_comp_eq_preimage, H.preimage_closure]
    intro y hy
    rw [e1] at hy
    have := hφts hy
    simpa [hH, BoxSobolev.dilHomeo_apply, BoxSobolev.dil_dil_inv c hr.ne'] using this
  have hder : ∀ y, fderiv ℝ φt y v = r⁻¹ * fderiv ℝ φ (BoxSobolev.dil c r⁻¹ y) v := by
    intro y
    have h1 : HasFDerivAt φt
        ((fderiv ℝ φ (BoxSobolev.dil c r⁻¹ y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
      ((hφs.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
        (BoxSobolev.hasFDerivAt_dil c r⁻¹ y)
    rw [h1.fderiv]
    simp
  have key := h.2.2 φt ⟨hφt_smooth, hφt_cs, hφt_ts⟩ v
  have A : ∫ x in BoxSobolev.dil c r ⁻¹' U, g (BoxSobolev.dil c r x) v * φ x ∂μ =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y in U, g y v * φt y ∂μ := by
    rw [← BoxSobolev.setIntegral_comp_dil c hr U (fun y => g y v * φt y)]
    congr 1; funext x
    simp only [hφt, BoxSobolev.dil_inv_dil c hr.ne']
  have B : ∫ x in BoxSobolev.dil c r ⁻¹' U, u (BoxSobolev.dil c r x) * fderiv ℝ φ x v ∂μ =
      r * ((r ^ Module.finrank ℝ E)⁻¹ * ∫ y in U, u y * fderiv ℝ φt y v ∂μ) := by
    rw [← BoxSobolev.setIntegral_comp_dil c hr U (fun y => u y * fderiv ℝ φt y v),
      ← integral_const_mul]
    congr 1; funext x
    simp only [hder, BoxSobolev.dil_inv_dil c hr.ne']
    field_simp
  have hL : ∫ x in BoxSobolev.dil c r ⁻¹' U, (r • g (BoxSobolev.dil c r x)) v * φ x ∂μ =
      r * ∫ x in BoxSobolev.dil c r ⁻¹' U, g (BoxSobolev.dil c r x) v * φ x ∂μ := by
    rw [← integral_const_mul]
    congr 1; funext x
    simp only [smul_apply, smul_eq_mul]; ring
  rw [hL, A, B, key]
  ring

/-- **A Sobolev function composed with a dilation**: if `u ∈ W^{1,p}(U)` with weak derivative `g`,
then `u ∘ D_t ∈ W^{1,p}(D_t⁻¹ U)` with weak derivative `t • (g ∘ D_t)`. -/
theorem MemW1pOn.comp_dil (hU : IsOpen U) {p : ℝ≥0∞} (h : MemW1pOn μ U p u g) (c : E) {r : ℝ}
    (hr : 0 < r) :
    MemW1pOn μ (BoxSobolev.dil c r ⁻¹' U) p (fun x => u (BoxSobolev.dil c r x))
      (fun x => r • g (BoxSobolev.dil c r x)) :=
  ⟨memLp_comp_dil_preimage c hr h.1,
    (memLp_comp_dil_preimage c hr h.2.1).const_smul r, h.2.2.comp_dil hU c hr⟩

/-- **The dilated set contains the closure.** For `Ω` convex and open, `x₀ ∈ Ω` and
`0 ≤ t < 1`, the closure of `Ω` lies in `D_t⁻¹ Ω`, an open set. -/
theorem closure_subset_preimage_dil {Ω : Set E} (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    closure Ω ⊆ BoxSobolev.dil x₀ t ⁻¹' Ω := fun x hx =>
  AnalysisBase.Domains.dilation_mem hconv hΩ hx₀ ht0 ht1 ⟨x, hx, rfl⟩

/-- `D_t` maps `Ω` into `Ω`, for `Ω` convex and open. -/
theorem dil_mem_of_mem {Ω : Set E} (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {x : E} (hx : x ∈ Ω) :
    BoxSobolev.dil x₀ t x ∈ Ω :=
  closure_subset_preimage_dil hconv hΩ hx₀ ht0 ht1 (subset_closure hx)

end

end AnalysisBase.Sobolev.OpenWeak
