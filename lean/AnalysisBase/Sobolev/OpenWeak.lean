/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Weak derivatives on an open subset of a finite-dimensional space

On a finite-dimensional real normed space `E` with an additive Haar measure `μ` and an open
set `U ⊆ E`, the weak derivative of a real function `u`, tested against smooth functions with
compact support in `U`. This is the analogue of `Sobolev/BoxSobolev.lean` and `Sobolev/Torus.lean`
for an arbitrary open set, with no coordinates: the derivative is a function
`g : E → E →L[ℝ] ℝ`.

* `AnalysisBase.Sobolev.OpenWeak.IsTestOn U φ`: `φ` is smooth with compact support inside `U`.
* `HasWeakDerivOn μ U u g`: `u` and `g` are locally integrable on `U` and
  `∫_U u ∂_vφ = -∫_U (g · v) φ` for every test `φ` and every direction `v`. The integrals are
  finite (`HasWeakDerivOn.integrableOn_mul_fderiv`, `HasWeakDerivOn.integrableOn_apply_mul`), so
  the statement is not vacuous through a non-integrable integral being `0`.
* `HasWeakDirDerivOn μ U v u gv`: the same for one direction `v`, and
  `hasWeakDerivOn_iff_forall_dir` relates the two.
* `HasWeakDerivOn.unique`: uniqueness almost everywhere on `U` (the fundamental lemma of the
  calculus of variations, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* Linearity, restriction to a smaller open set, locality, and `hasWeakDerivOn_of_contDiffOn`: a
  function of class `C¹` on `U` has `fderiv` as its weak derivative.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The test functions of an open set `U`: smooth, with compact support contained in `U`. -/
def IsTestOn (U : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- **The weak derivative on an open set.** `g x` is the (Fréchet) derivative of `u` at `x`, in
the weak sense: `u` and `g` are locally integrable on `U` and, for every test function `φ` with
compact support in `U` and every direction `v`,
`∫_U u ∂_vφ = -∫_U (g · v) φ`. -/
def HasWeakDerivOn (U : Set E) (u : E → ℝ) (g : E → E →L[ℝ] ℝ) : Prop :=
  LocallyIntegrableOn u U μ ∧ LocallyIntegrableOn g U μ ∧
    ∀ φ : E → ℝ, IsTestOn U φ → ∀ v : E,
      ∫ x in U, u x * fderiv ℝ φ x v ∂μ = -∫ x in U, g x v * φ x ∂μ

/-- **The weak directional derivative on an open set**, in the direction `v`. -/
def HasWeakDirDerivOn (U : Set E) (v : E) (u gv : E → ℝ) : Prop :=
  LocallyIntegrableOn u U μ ∧ LocallyIntegrableOn gv U μ ∧
    ∀ φ : E → ℝ, IsTestOn U φ →
      ∫ x in U, u x * fderiv ℝ φ x v ∂μ = -∫ x in U, gv x * φ x ∂μ

variable {μ} {U V : Set E} {u w : E → ℝ} {g h : E → E →L[ℝ] ℝ}

/-! ### Integrability of the integrands -/

/-- A locally integrable function on `U` times a continuous function with compact support
inside `U` is integrable on `U`. -/
theorem integrableOn_mul_of_support {f ψ : E → ℝ} (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U μ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) : IntegrableOn (fun x => f x * ψ x) U μ := by
  have h1 : IntegrableOn f (tsupport ψ) μ := hf.integrableOn_compact_subset hs hc
  have h2 : IntegrableOn (fun x => f x * ψ x) (tsupport ψ) μ :=
    h1.mul_continuousOn hψ.continuousOn hc
  refine h2.of_forall_sdiff_eq_zero hU.measurableSet fun x hx => ?_
  have : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx.2 h
  simp [this]

theorem IsTestOn.continuous {φ : E → ℝ} (h : IsTestOn U φ) : Continuous φ := h.1.continuous

theorem IsTestOn.continuous_fderiv_apply {φ : E → ℝ} (h : IsTestOn U φ) (v : E) :
    Continuous fun x => fderiv ℝ φ x v :=
  (h.1.continuous_fderiv (by simp)).clm_apply continuous_const

theorem IsTestOn.hasCompactSupport_fderiv_apply {φ : E → ℝ} (h : IsTestOn U φ) (v : E) :
    HasCompactSupport fun x => fderiv ℝ φ x v :=
  h.2.1.fderiv_apply (𝕜 := ℝ) v

theorem IsTestOn.tsupport_fderiv_apply_subset {φ : E → ℝ} (h : IsTestOn U φ) (v : E) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ U := by
  refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans h.2.2
  exact support_fderiv_subset ℝ fun h0 => hx (by simp [h0])

theorem IsTestOn.fderiv_apply_eq_zero {φ : E → ℝ} {x : E} (h : x ∉ tsupport φ) (v : E) :
    fderiv ℝ φ x v = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra hne
    exact h (support_fderiv_subset ℝ hne)
  simp [this]

theorem IsTestOn.mono {φ : E → ℝ} (h : IsTestOn V φ) (hVU : V ⊆ U) : IsTestOn U φ :=
  ⟨h.1, h.2.1, h.2.2.trans hVU⟩

/-- Under `HasWeakDerivOn`, the integrand `u ∂_vφ` is integrable on `U`. -/
theorem HasWeakDerivOn.integrableOn_mul_fderiv (hU : IsOpen U) (h : HasWeakDerivOn μ U u g)
    {φ : E → ℝ} (hφ : IsTestOn U φ) (v : E) :
    IntegrableOn (fun x => u x * fderiv ℝ φ x v) U μ :=
  integrableOn_mul_of_support hU h.1 (hφ.continuous_fderiv_apply v)
    (hφ.hasCompactSupport_fderiv_apply v) (hφ.tsupport_fderiv_apply_subset v)

/-- Under `HasWeakDerivOn`, the integrand `(g · v) φ` is integrable on `U`. -/
theorem HasWeakDerivOn.integrableOn_apply_mul (hU : IsOpen U) (h : HasWeakDerivOn μ U u g)
    {φ : E → ℝ} (hφ : IsTestOn U φ) (v : E) :
    IntegrableOn (fun x => g x v * φ x) U μ :=
  integrableOn_mul_of_support hU
    ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp h.2.1) hφ.continuous hφ.2.1 hφ.2.2

/-! ### Directional and full derivative -/

theorem HasWeakDerivOn.dir (h : HasWeakDerivOn μ U u g) (v : E) :
    HasWeakDirDerivOn μ U v u (fun x => g x v) :=
  ⟨h.1, (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp h.2.1, fun φ hφ => h.2.2 φ hφ v⟩

/-- A weak derivative is the same as a locally integrable `g` all of whose directional components
are weak directional derivatives. -/
theorem hasWeakDerivOn_iff_forall_dir :
    HasWeakDerivOn μ U u g ↔ LocallyIntegrableOn g U μ ∧
      ∀ v, HasWeakDirDerivOn μ U v u (fun x => g x v) := by
  constructor
  · exact fun h => ⟨h.2.1, h.dir⟩
  · rintro ⟨hg, h⟩
    exact ⟨(h 0).1, hg, fun φ hφ v => (h v).2.2 φ hφ⟩

/-! ### Uniqueness -/

/-- **Uniqueness of the weak directional derivative.** -/
theorem HasWeakDirDerivOn.unique (hU : IsOpen U) {v : E} {g₁ g₂ : E → ℝ}
    (h₁ : HasWeakDirDerivOn μ U v u g₁) (h₂ : HasWeakDirDerivOn μ U v u g₂) :
    ∀ᵐ x ∂μ, x ∈ U → g₁ x = g₂ x := by
  have hloc : LocallyIntegrableOn (g₁ - g₂) U μ := h₁.2.1.sub h₂.2.1
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro φ hφ hφc hφs
    have ht : IsTestOn U φ := ⟨hφ, hφc, hφs⟩
    have i1 := integrableOn_mul_of_support hU h₁.2.1 hφ.continuous hφc hφs
    have i2 := integrableOn_mul_of_support hU h₂.2.1 hφ.continuous hφc hφs
    have e := (h₁.2.2 φ ht).symm.trans (h₂.2.2 φ ht)
    have e' : ∫ x in U, g₁ x * φ x ∂μ = ∫ x in U, g₂ x * φ x ∂μ := neg_inj.1 e
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
    · simp only [Pi.sub_apply, smul_eq_mul, mul_comm (φ _), sub_mul]
      rw [integral_sub i1 i2, e', sub_self]
    · intro x hx
      have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)
      simp [this])
  filter_upwards [key] with x hx hxU
  simpa [sub_eq_zero] using hx hxU

/-- **Uniqueness of the weak derivative** (the fundamental lemma of the calculus of
variations): two weak derivatives of the same function agree almost everywhere on `U`. -/
theorem HasWeakDerivOn.unique (hU : IsOpen U) (h₁ : HasWeakDerivOn μ U u g)
    (h₂ : HasWeakDerivOn μ U u h) : ∀ᵐ x ∂μ, x ∈ U → g x = h x := by
  have hb : ∀ᵐ x ∂μ, ∀ i : Fin (Module.finrank ℝ E), x ∈ U →
      g x (Module.finBasis ℝ E i) = h x (Module.finBasis ℝ E i) :=
    ae_all_iff.2 fun i => (h₁.dir _).unique hU (h₂.dir _)
  filter_upwards [hb] with x hx hxU
  refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ E).ext fun i => ?_)
  exact hx i hxU

theorem HasWeakDerivOn.unique_restrict (hU : IsOpen U) (h₁ : HasWeakDerivOn μ U u g)
    (h₂ : HasWeakDerivOn μ U u h) : g =ᵐ[μ.restrict U] h := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  exact h₁.unique hU h₂

/-! ### Linearity, restriction, locality -/

theorem HasWeakDerivOn.add (hU : IsOpen U) {u w : E → ℝ} {g h : E → E →L[ℝ] ℝ}
    (h₁ : HasWeakDerivOn μ U u g) (h₂ : HasWeakDerivOn μ U w h) :
    HasWeakDerivOn μ U (u + w) (g + h) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ v => ?_⟩
  have a1 := h₁.integrableOn_mul_fderiv hU hφ v
  have a2 := h₂.integrableOn_mul_fderiv hU hφ v
  have b1 := h₁.integrableOn_apply_mul hU hφ v
  have b2 := h₂.integrableOn_apply_mul hU hφ v
  simp only [Pi.add_apply, add_apply, add_mul]
  rw [integral_add a1 a2, integral_add b1 b2, h₁.2.2 φ hφ v, h₂.2.2 φ hφ v]
  ring

theorem HasWeakDerivOn.smul (c : ℝ) (h₁ : HasWeakDerivOn μ U u g) :
    HasWeakDerivOn μ U (c • u) (c • g) := by
  refine ⟨h₁.1.smul c, h₁.2.1.smul c, fun φ hφ v => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, smul_apply, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h₁.2.2 φ hφ v]
  ring

theorem HasWeakDerivOn.neg (h₁ : HasWeakDerivOn μ U u g) : HasWeakDerivOn μ U (-u) (-g) := by
  simpa using h₁.smul (-1)

theorem HasWeakDerivOn.sub (hU : IsOpen U) (h₁ : HasWeakDerivOn μ U u g)
    (h₂ : HasWeakDerivOn μ U w h) : HasWeakDerivOn μ U (u - w) (g - h) := by
  simpa [sub_eq_add_neg] using h₁.add hU h₂.neg

/-- **Restriction to a smaller open set.** -/
theorem HasWeakDerivOn.mono (hU : IsOpen U) (hVU : V ⊆ U) (h₁ : HasWeakDerivOn μ U u g) :
    HasWeakDerivOn μ V u g := by
  refine ⟨h₁.1.mono_set hVU, h₁.2.1.mono_set hVU, fun φ hφ v => ?_⟩
  have hφU := hφ.mono hVU
  have hz : ∀ x, x ∉ V → φ x = 0 ∧ fderiv ℝ φ x v = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h),
      IsTestOn.fderiv_apply_eq_zero (fun h => hx (hφ.2.2 h)) v⟩
  have e1 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μ)
    (f := fun x => u x * fderiv ℝ φ x v) hU.measurableSet hVU
    (fun x hx => by simp [(hz x hx.2).2])
  have e2 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μ)
    (f := fun x => g x v * φ x) hU.measurableSet hVU
    (fun x hx => by simp [(hz x hx.2).1])
  rw [← e1, ← e2]
  exact h₁.2.2 φ hφU v

/-- **Locality**: the weak derivative only depends on the a.e. class of `u` and of `g` on `U`. -/
theorem HasWeakDerivOn.congr (hu : u =ᵐ[μ.restrict U] w) (hg : g =ᵐ[μ.restrict U] h)
    (h₁ : HasWeakDerivOn μ U u g) : HasWeakDerivOn μ U w h := by
  refine ⟨h₁.1.congr hu, h₁.2.1.congr hg, fun φ hφ v => ?_⟩
  have e1 : ∫ x in U, w x * fderiv ℝ φ x v ∂μ = ∫ x in U, u x * fderiv ℝ φ x v ∂μ :=
    integral_congr_ae (hu.symm.mono fun x hx => by simp [hx])
  have e2 : ∫ x in U, h x v * φ x ∂μ = ∫ x in U, g x v * φ x ∂μ :=
    integral_congr_ae (hg.symm.mono fun x hx => by simp [hx])
  rw [e1, e2]
  exact h₁.2.2 φ hφ v

/-! ### Functions of class `C¹` -/

/-- **A `C¹` function on `U` has `fderiv` as weak derivative.** Integration by parts against
tests with compact support in `U`: `u φ`, extended by zero, is a `C¹` function with compact
support on `E`, and the integral of its derivative vanishes. -/
theorem hasWeakDerivOn_of_contDiffOn (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) :
    HasWeakDerivOn μ U u (fun x => fderiv ℝ u x) := by
  have hloc1 : LocallyIntegrableOn u U μ := hu.continuousOn.locallyIntegrableOn hU.measurableSet
  have hloc2 : LocallyIntegrableOn (fun x => fderiv ℝ u x) U μ :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).locallyIntegrableOn hU.measurableSet
  refine ⟨hloc1, hloc2, fun φ hφ v => ?_⟩
  set w : E → ℝ := U.indicator fun x => u x * φ x with hw
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x =>
    (hφ.1.differentiable (by simp)).differentiableAt
  -- `w` vanishes near every point outside `U`
  have hw0 : ∀ x, x ∉ U → w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    intro x hx
    have hxt : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
    by_cases hyU : y ∈ U
    · have : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hw, hyU, this]
    · simp [hw, hyU]
  have hwU : ∀ x ∈ U, w =ᶠ[𝓝 x] fun y => u y * φ y := by
    intro x hx
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [hw, hy]
  have hwc : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact ((hu.contDiffAt (hU.mem_nhds hx)).mul
        (hφ.1.contDiffAt.of_le (by simp))).congr_of_eventuallyEq (hwU x hx)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hw0 x hx)
  have hwsupp : HasCompactSupport w := by
    refine hφ.2.1.mono' fun x hx => subset_tsupport _ ?_
    intro h0
    exact hx (by simp [hw, h0])
  have hwd : ∀ x, DifferentiableAt ℝ w x := fun x =>
    (hwc.differentiable one_ne_zero).differentiableAt
  have hfw : Continuous fun x => fderiv ℝ w x v :=
    (hwc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfwc : HasCompactSupport fun x => fderiv ℝ w x v := hwsupp.fderiv_apply (𝕜 := ℝ) v
  have hzero : ∫ x, fderiv ℝ w x v ∂μ = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := w)
      (g := fun _ => (1 : ℝ)) (v := v)
      (by simpa using hfw.integrable_of_hasCompactSupport hfwc)
      (by simp)
      (by simpa using (hwc.continuous.integrable_of_hasCompactSupport hwsupp))
      (fun x _ => hwd x) (fun x _ => differentiableAt_const _)
    simpa using this
  -- the derivative of `w`
  have hdw : ∀ x ∈ U, fderiv ℝ w x v = fderiv ℝ u x v * φ x + u x * fderiv ℝ φ x v := by
    intro x hx
    have hud : DifferentiableAt ℝ u x := (hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx)
    have h1 := (hud.hasFDerivAt.mul (hφd x).hasFDerivAt).congr_of_eventuallyEq (hwU x hx)
    rw [h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hout : ∀ x, x ∉ U → fderiv ℝ w x v = 0 := fun x hx => by
    rw [(hw0 x hx).fderiv_eq]; simp
  have hsum : ∫ x in U, (fderiv ℝ u x v * φ x + u x * fderiv ℝ φ x v) ∂μ = 0 := by
    rw [← hzero, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) hout]
    exact setIntegral_congr_fun hU.measurableSet fun x hx => (hdw x hx).symm
  have i1 : IntegrableOn (fun x => fderiv ℝ u x v * φ x) U μ :=
    integrableOn_mul_of_support hU
      ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp hloc2) hφ.continuous hφ.2.1
      hφ.2.2
  have i2 : IntegrableOn (fun x => u x * fderiv ℝ φ x v) U μ :=
    integrableOn_mul_of_support hU hloc1 (hφ.continuous_fderiv_apply v)
      (hφ.hasCompactSupport_fderiv_apply v) (hφ.tsupport_fderiv_apply_subset v)
  rw [integral_add i1 i2] at hsum
  linarith

end

end AnalysisBase.Sobolev.OpenWeak
