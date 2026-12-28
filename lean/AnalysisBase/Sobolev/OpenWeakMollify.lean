/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeak
import AnalysisBase.Sobolev.LipschitzMollify
import AnalysisBase.Sobolev.BoxSobolevMollifier

/-!
# Local mollification of weakly differentiable functions on an open set

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `U ⊆ E`
open, and `u` with weak derivative `g` on `U` (`HasWeakDerivOn μ U u g`). Let `χ` be a smooth
cutoff with compact support in `U` and `χ = 1` near the closure of an open set `V` whose closure is
a compact subset of `U`. Then `χ u`, extended by zero, is integrable on `E`, and with the standard
mollifiers `ρₙ` (`BoxSobolev.mollifier`, outer radius `1/(n+1)`):

* `fderiv_convolution_eq_of_hasWeakDerivOn`: for `x ∈ V` and `n` large,
  `D(ρₙ ⋆ (χ u)) x v = (ρₙ ⋆ (χ (g · v))) x`, that is, the derivative of the mollification is
  the mollification of the weak derivative.
* `exists_smooth_approx`: `uₙ = ρₙ ⋆ (χ u)` is smooth on `E`, `uₙ → u` and `D uₙ v → g · v` in
  `L¹(V)` for every direction `v`. (On `V`, for large `n`, `uₙ` is the mollification
  `ρₙ ⋆ (u 1_U)` of the extension of `u` by zero.)
* `exists_smooth_approx_lp`: the same in `L^p(V)`, `1 ≤ p < ∞`, if `u` and `g` are in `L^p(U)`.
* `exists_cutoff`: the cutoff `χ` and a relatively compact open `V ⊇ K` for a compact `K ⊆ U`.
-/

open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard mollifier of index `n` (outer radius `1 / (n + 1)`), normalised for `μ`. -/
abbrev mol (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) : E → ℝ := BoxSobolev.mollifier E μ n

variable {μ : Measure E} [μ.IsAddHaarMeasure] {U V : Set E} {u : E → ℝ} {g : E → E →L[ℝ] ℝ}

/-- **The derivative of a convolution with a `C¹` kernel with compact support**, written with the
kernel on the right. -/
theorem fderiv_convolution_right_apply {f : E → ℝ} (hf : LocallyIntegrable f μ) {ρ : E → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) (z v : E) :
    fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] ρ) z v = ∫ t, fderiv ℝ ρ (z - t) v * f t ∂μ := by
  have h1 := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hρ z
  rw [h1.fderiv]
  have hint : Integrable (fun t => ((lsmul ℝ ℝ).precompR E) (f t) (fderiv ℝ ρ (z - t))) μ := by
    have := ((hc.fderiv ℝ).convolutionExists_right ((lsmul ℝ ℝ).precompR E) hf
      (hρ.continuous_fderiv one_ne_zero) z)
    exact this.integrable
  change (∫ t, ((lsmul ℝ ℝ).precompR E) (f t) (fderiv ℝ ρ (z - t)) ∂μ) v = _
  rw [ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [mul_comm]

/-- **The derivative of the mollification is the mollification of the weak derivative.** If `u` has
weak derivative `g` on `U`, `ρ` is smooth with support in `closedBall 0 r`, and `χ = 1` on the ball
`closedBall z r ⊆ U`, then the directional derivative at `z` of `(χ u) ⋆ ρ` is
`∫ χ (g · v) ρ(z - ·)`. -/
theorem fderiv_convolution_eq_of_hasWeakDerivOn (h : HasWeakDerivOn μ U u g)
    {χ ρ : E → ℝ} {z : E} {r : ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hρs : tsupport ρ ⊆ closedBall 0 r) (hB : closedBall z r ⊆ U)
    (hχ : ∀ y ∈ closedBall z r, χ y = 1) (hũ : LocallyIntegrable (fun t => χ t * u t) μ)
    (v : E) :
    fderiv ℝ ((fun t => χ t * u t) ⋆[lsmul ℝ ℝ, μ] ρ) z v =
      ∫ t, (χ t * g t v) * ρ (z - t) ∂μ := by
  rw [fderiv_convolution_right_apply hũ (hρ.of_le (by simp)) hc]
  obtain ⟨φ, hφdef⟩ : ∃ φ : E → ℝ, φ = fun t => ρ (z - t) := ⟨_, rfl⟩
  have hφd : ContDiff ℝ ∞ φ := hφdef ▸ hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hφdef ▸ hc.comp_homeomorph (Homeomorph.subLeft z)
  have hzball : ∀ t, z - t ∈ tsupport ρ → t ∈ closedBall z r := by
    intro t hmem
    have := hρs hmem
    rw [mem_closedBall_zero_iff, ← dist_eq_norm] at this
    simpa [mem_closedBall, dist_comm] using this
  have hsupp : tsupport φ ⊆ closedBall z r := by
    refine closure_minimal (fun t ht => ?_) isClosed_closedBall
    have ht' : ρ (z - t) ≠ 0 := by simpa [hφdef] using ht
    exact hzball t (subset_tsupport _ ht')
  have hφ : IsTestOn U φ := ⟨hφd, hφc, hsupp.trans hB⟩
  have hzout : ∀ t, t ∉ closedBall z r → z - t ∉ tsupport ρ := fun t ht hmem => ht (hzball t hmem)
  have hdφ : ∀ t, fderiv ℝ φ t v = -fderiv ℝ ρ (z - t) v := by
    intro t
    have hd : HasFDerivAt φ ((fderiv ℝ ρ (z - t)).comp (-(ContinuousLinearMap.id ℝ E))) t := by
      rw [hφdef]
      exact ((hρ.differentiable (by simp) (z - t)).hasFDerivAt).comp t
        ((hasFDerivAt_id t).const_sub z)
    rw [hd.fderiv]
    simp
  have hweak := h.2.2 φ hφ v
  have e1 : ∫ t in U, u t * fderiv ℝ φ t v ∂μ =
      -∫ t, fderiv ℝ ρ (z - t) v * (χ t * u t) ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U), ← integral_neg]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall z r
      · simp only [hdφ, hχ t ht]; ring
      · have h0 : fderiv ℝ ρ (z - t) v = 0 := IsTestOn.fderiv_apply_eq_zero (hzout t ht) v
        simp [hdφ, h0]
    · intro t ht
      have : t ∉ tsupport φ := fun h' => ht (hsupp.trans hB h')
      simp [IsTestOn.fderiv_apply_eq_zero this v]
  have e2 : ∫ t in U, g t v * φ t ∂μ = ∫ t, (χ t * g t v) * ρ (z - t) ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall z r
      · simp only [hφdef, hχ t ht]; ring
      · have : ρ (z - t) = 0 := image_eq_zero_of_notMem_tsupport (hzout t ht)
        simp [hφdef, this]
    · intro t ht
      have : t ∉ tsupport φ := fun h' => ht (hsupp.trans hB h')
      simp [image_eq_zero_of_notMem_tsupport this]
  rw [← e2]
  linarith

/-- The mollifier is smooth with compact support, so the convolution of a function in `L^p(E)`
with it, restricted to `V`, is bounded in `L^p(V)` by the corresponding global quantity. -/
theorem eLpNorm_restrict_sub_le {V : Set E} (hV : MeasurableSet V) {p : ℝ≥0∞} {a b c : E → ℝ}
    (h : ∀ x ∈ V, b x = c x) :
    eLpNorm (fun x => a x - b x) p (μ.restrict V) ≤ eLpNorm (fun x => a x - c x) p μ := by
  have : eLpNorm (fun x => a x - b x) p (μ.restrict V) =
      eLpNorm (fun x => a x - c x) p (μ.restrict V) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hV).2 (ae_of_all _ h)] with x hx
    rw [hx]
  rw [this]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Local mollification, core statement.** `u` has weak derivative `g` on `U`; `χ` is a cutoff
with `χ = 1` on the `δ`-neighbourhood of `V` and support in `U`, such that `χ u` and
`χ (g · v)` lie in `L^p(E)`, `1 ≤ p < ∞`. Then the mollifications `uₙ = ρₙ ⋆ (χ u)` are smooth,
for large `n` `D uₙ v = ρₙ ⋆ (χ (g · v))` on `V`, and `uₙ → u`, `D uₙ v → g · v` in `L^p(V)`. -/
theorem tendsto_mollify (h : HasWeakDerivOn μ U u g) {V : Set E}
    (hV : MeasurableSet V) {δ : ℝ} (hδ : 0 < δ) {χ : E → ℝ}
    (hχ : ∀ x ∈ V, ∀ y, dist y x ≤ δ → χ y = 1) (hχU : ∀ y, χ y ≠ 0 → y ∈ U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hu : MemLp (fun x => χ x * u x) p μ) (hg : ∀ v, MemLp (fun x => χ x * g x v) p μ) :
    (∀ n, ContDiff ℝ ∞ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun x => χ x * u x)) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ V, ∀ v,
      fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x v =
        (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * g y v) x) ∧
    Tendsto (fun n => eLpNorm (fun x => (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x - u x) p
      (μ.restrict V)) atTop (𝓝 0) ∧
    ∀ v, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x v - g x v) p (μ.restrict V))
      atTop (𝓝 0) := by
  have hmol := BoxSobolev.mollifier_props E μ
  have hlib : ∀ f : E → ℝ, MemLp f p μ →
      (∀ n, ContDiff ℝ ∞ (mol μ n ⋆[lsmul ℝ ℝ, μ] f)) ∧
      Tendsto (fun n => eLpNorm (fun x => (mol μ n ⋆[lsmul ℝ ℝ, μ] f) x - f x) p μ)
        atTop (𝓝 0) := fun f hf => by
    have := BoxSobolev.mollifier_tendsto_lp_of_haar hp hpt hmol.1 hmol.2.1 hmol.2.2.1
      hmol.2.2.2 hf
    exact ⟨this.1, this.2.2.2⟩
  have hcomm : ∀ (f : E → ℝ) (n : ℕ), (mol μ n ⋆[lsmul ℝ ℝ, μ] f) =
      (f ⋆[lsmul ℝ ℝ, μ] mol μ n) := fun f n => funext fun z => convolution_lsmul_comm μ _ f z
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, 1 / ((n : ℝ) + 1) ≤ δ := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn => (one_div_le_one_div_of_le (by positivity) ?_).trans hN.le⟩
    exact_mod_cast Nat.add_le_add_right hn 1
  have hderiv : ∀ n ≥ N, ∀ x ∈ V, ∀ v,
      fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x v =
        (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * g y v) x := by
    intro n hn x hx v
    have hball : ∀ y ∈ closedBall x (1 / ((n : ℝ) + 1)), χ y = 1 := fun y hy =>
      hχ x hx y ((mem_closedBall.1 hy).trans (hN n hn))
    have hBU : closedBall x (1 / ((n : ℝ) + 1)) ⊆ U := fun y hy =>
      hχU y (by rw [hball y hy]; exact one_ne_zero)
    rw [hcomm, fderiv_convolution_eq_of_hasWeakDerivOn h (hmol.1 n)
      (BoxSobolev.mollifierBump E n).hasCompactSupport_normed (hmol.2.1 n) hBU hball
      (hu.locallyIntegrable hp) v, convolution_lsmul_comm μ, convolution_def]
    simp only [lsmul_apply, smul_eq_mul]
  refine ⟨fun n => (hlib _ hu).1 n, ⟨N, hderiv⟩, ?_, fun v => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlib _ hu).2
      (fun n => bot_le) fun n => ?_
    exact eLpNorm_restrict_sub_le (a := fun x => (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x)
      (b := u) (c := fun x => χ x * u x) hV fun x hx => by
        simp [hχ x hx x (by simpa using hδ.le)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlib _ (hg v)).2
      (Eventually.of_forall fun n => bot_le) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcongr : eLpNorm (fun x =>
        fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x v - g x v) p (μ.restrict V) =
        eLpNorm (fun x => (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * g y v) x - g x v) p
          (μ.restrict V) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(ae_restrict_iff' hV).2 (ae_of_all _ fun x hx => hderiv n hn x hx v)]
        with x hx
      rw [hx]
    rw [hcongr]
    exact eLpNorm_restrict_sub_le (a := fun x => (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * g y v) x)
      (b := fun x => g x v) (c := fun x => χ x * g x v) hV fun x hx => by
        simp [hχ x hx x (by simpa using hδ.le)]

/-- **A cutoff.** For a compact `K ⊆ U` there are `δ > 0` and a smooth cutoff `χ` with compact
support in `U` which is `1` on the `δ`-neighbourhood of `thickening δ K`; moreover the closure of
`thickening δ K` is a compact subset of `U`. -/
theorem exists_cutoff (hU : IsOpen U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (χ : E → ℝ), 0 < δ ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x ∈ thickening δ K, ∀ y, dist y x ≤ δ → χ y = 1) ∧
      IsCompact (closure (thickening δ K)) ∧ closure (thickening δ K) ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  set δ := ε / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have hcomp : IsCompact (cthickening ε K) := hK.cthickening
  have hts : cthickening (2 * δ) K ⊆ thickening (3 * δ) K :=
    cthickening_subset_thickening' (by positivity) (by linarith) K
  obtain ⟨χ, hχ, -, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_thickening isClosed_cthickening hts
  have htsupp : tsupport χ ⊆ cthickening ε K := by
    rw [tsupport, hsupp]
    refine (closure_thickening_subset_cthickening _ _).trans (cthickening_mono ?_ _)
    linarith
  have hclos : closure (thickening δ K) ⊆ cthickening ε K :=
    (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
  refine ⟨δ, χ, hδ, hχ, hcomp.of_isClosed_subset (isClosed_tsupport χ) htsupp,
    htsupp.trans hsub, fun x hx y hy => ?_, hcomp.of_isClosed_subset isClosed_closure hclos,
    hclos.trans hsub⟩
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
  refine (h1 y).1 (mem_cthickening_of_dist_le y z (2 * δ) K hz ?_)
  have := dist_triangle y x z
  linarith

/-- A function integrable on `U` times a cutoff supported in `U` is integrable on `E`. -/
theorem integrable_cutoff_mul {f : E → ℝ} (hU : IsOpen U) (hf : LocallyIntegrableOn f U μ)
    {χ : E → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    Integrable (fun x => χ x * f x) μ := by
  have h1 := integrableOn_mul_of_support hU hf hχ hc hs
  refine (integrableOn_iff_integrable_of_support_subset (s := U) ?_).1
    (by simpa [mul_comm] using h1)
  intro x hx
  exact hs (subset_tsupport _ (left_ne_zero_of_mul hx))

/-- A function in `L^p(U)` times a bounded cutoff supported in `U` is in `L^p(E)`. -/
theorem memLp_cutoff_mul {f : E → ℝ} (hU : IsOpen U) {p : ℝ≥0∞}
    (hf : MemLp f p (μ.restrict U)) {χ : E → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ U) : MemLp (fun x => χ x * f x) p μ := by
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hc
  have h1 : MemLp (fun x => χ x * f x) p (μ.restrict U) :=
    hf.of_le_mul (c := C) (hχ.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have h2 := (memLp_indicator_iff_restrict hU.nullMeasurableSet).2 h1
  have h3 : U.indicator (fun x => χ x * f x) = fun x => χ x * f x := by
    rw [indicator_eq_self]
    intro x hx
    exact hs (subset_tsupport _ (left_ne_zero_of_mul hx))
  rwa [h3] at h2

/-- **Smooth approximation of a weakly differentiable function on a relatively compact open set.**
Let `u` have weak derivative `g` on `U`, and `V` be open with `closure V` a compact subset of `U`.
There are a smooth cutoff `χ`, equal to `1` on `V`, with compact support in `U`, and `N` such
that the mollifications `uₙ = ρₙ ⋆ (χ u)` are smooth on `E`, satisfy
`D uₙ x v = (ρₙ ⋆ (χ (g · v))) x` for `x ∈ V`, `n ≥ N`, and converge: `uₙ → u` and
`D uₙ v → g · v` in `L¹(V)` for every direction `v`. -/
theorem exists_smooth_approx (hU : IsOpen U) (h : HasWeakDerivOn μ U u g) {V : Set E}
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ (χ : E → ℝ) (N : ℕ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ V, χ x = 1) ∧
      (∀ n, ContDiff ℝ ∞ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun x => χ x * u x)) ∧
      (∀ n ≥ N, ∀ x ∈ V, ∀ v,
        fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x v =
          (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * g y v) x) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x - u x) 1 (μ.restrict V)) atTop (𝓝 0) ∧
      ∀ v, Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x v - g x v) 1 (μ.restrict V))
        atTop (𝓝 0) := by
  obtain ⟨δ, χ, hδ, hχ, hc, hs, h1, -, -⟩ := exists_cutoff hU hVc hVU
  have hVth : V ⊆ thickening δ (closure V) := fun x hx =>
    self_subset_thickening hδ _ (subset_closure hx)
  have hint1 : MemLp (fun x => χ x * u x) 1 μ :=
    memLp_one_iff_integrable.2 (integrable_cutoff_mul hU h.1 hχ.continuous hc hs)
  have hint2 : ∀ v, MemLp (fun x => χ x * g x v) 1 μ := fun v =>
    memLp_one_iff_integrable.2 (integrable_cutoff_mul hU
      ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp h.2.1) hχ.continuous hc hs)
  have hχU : ∀ y, χ y ≠ 0 → y ∈ U := fun y hy => hs (subset_tsupport _ hy)
  have hχV : ∀ x ∈ V, ∀ y, dist y x ≤ δ → χ y = 1 := fun x hx => h1 x (hVth hx)
  obtain ⟨h2, ⟨N, h3⟩, h4, h5⟩ := tendsto_mollify h hV.measurableSet hδ hχV hχU le_rfl
    ENNReal.one_ne_top hint1 hint2
  exact ⟨χ, N, hχ, hc, hs, fun x hx => hχV x hx x (by simpa using hδ.le), h2, h3, h4, h5⟩

/-- **The `L^p` version of `exists_smooth_approx`**: if moreover `u` and `g` lie in `L^p(U)`,
`1 ≤ p < ∞`, then the convergence takes place in `L^p(V)`. -/
theorem exists_smooth_approx_lp (hU : IsOpen U) (h : HasWeakDerivOn μ U u g) {V : Set E}
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (hu : MemLp u p (μ.restrict U))
    (hg : MemLp g p (μ.restrict U)) :
    ∃ (χ : E → ℝ) (N : ℕ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ V, χ x = 1) ∧
      (∀ n, ContDiff ℝ ∞ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun x => χ x * u x)) ∧
      (∀ n ≥ N, ∀ x ∈ V, ∀ v,
        fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x v =
          (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * g y v) x) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x - u x) p (μ.restrict V)) atTop (𝓝 0) ∧
      ∀ v, Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u y) x v - g x v) p (μ.restrict V))
        atTop (𝓝 0) := by
  obtain ⟨δ, χ, hδ, hχ, hc, hs, h1, -, -⟩ := exists_cutoff hU hVc hVU
  have hVth : V ⊆ thickening δ (closure V) := fun x hx =>
    self_subset_thickening hδ _ (subset_closure hx)
  have hint1 : MemLp (fun x => χ x * u x) p μ := memLp_cutoff_mul hU hu hχ.continuous hc hs
  have hgv : ∀ v, MemLp (fun x => g x v) p (μ.restrict U) := fun v =>
    MemLp.of_le_mul (c := ‖v‖) hg.norm
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
        hg.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_norm, mul_comm]
        exact (g x).le_opNorm v)
  have hint2 : ∀ v, MemLp (fun x => χ x * g x v) p μ := fun v =>
    memLp_cutoff_mul hU (hgv v) hχ.continuous hc hs
  have hχU : ∀ y, χ y ≠ 0 → y ∈ U := fun y hy => hs (subset_tsupport _ hy)
  have hχV : ∀ x ∈ V, ∀ y, dist y x ≤ δ → χ y = 1 := fun x hx => h1 x (hVth hx)
  obtain ⟨h2, ⟨N, h3⟩, h4, h5⟩ := tendsto_mollify h hV.measurableSet hδ hχV hχU hp hpt
    hint1 hint2
  exact ⟨χ, N, hχ, hc, hs, fun x hx => hχV x hx x (by simpa using hδ.le), h2, h3, h4, h5⟩

end

end AnalysisBase.Sobolev.OpenWeak
