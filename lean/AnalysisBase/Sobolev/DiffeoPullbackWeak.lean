/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.DiffeoPullback
import AnalysisBase.Sobolev.OpenWeakSobolev
import AnalysisBase.Sobolev.OpenWeakMollify

/-!
# Weak derivatives pull back under `C¹` diffeomorphisms

Let `Ψ` be a `C¹` diffeomorphism of the open set `U` onto the open set `V`
(`C1DiffeoOn Ψ U V`, only `C¹`, with invertible derivative). If `u` has weak derivative `g`
on `V`, then `u ∘ Ψ` has weak derivative `x ↦ (g (Ψ x)) ∘ DΨ(x)` on `U`
(`HasWeakDerivOn.comp_c1Diffeo`).

The proof does not need `Ψ ∈ C²`. For a test function `φ` on `U` with `K = tsupport φ`, the
compact set `Ψ '' K ⊆ V` has a neighbourhood `W` with compact closure in `V`. On `W` the function
`u` is the `L¹` limit of smooth functions `uₙ` whose derivatives converge to `g`
(`exists_smooth_approx`). For `uₙ` the identity holds by the chain rule, and it passes to the
limit after the change of variables `U → V`, which turns each term into the pairing of `uₙ`
or `D uₙ` with a *continuous* function with compact support in `W`.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace C1DiffeoOn

variable {Ψ : E → E} {U V : Set E}

/-- The transported density of `c` on `V`: `y ↦ |det DΨ(Ψ⁻¹ y)|⁻¹ c (Ψ⁻¹ y)` on `V`, `0` off `V`. -/
def pull (h : C1DiffeoOn Ψ U V) (c : E → ℝ) : E → ℝ :=
  V.indicator fun y => h.jac y * c (h.inv y)

/-- If `c` is continuous on `U` and vanishes off a compact `K ⊆ U`, then `pull c` is continuous
with compact support inside `Ψ '' K`. -/
theorem pull_props (h : C1DiffeoOn Ψ U V) {c : E → ℝ} {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (hc : ContinuousOn c U) (h0 : ∀ x, x ∉ K → c x = 0) :
    Continuous (h.pull c) ∧ HasCompactSupport (h.pull c) ∧ tsupport (h.pull c) ⊆ Ψ '' K := by
  have hK' : IsCompact (Ψ '' K) := hK.image_of_continuousOn (h.continuousOn.mono hKU)
  have hK'V : Ψ '' K ⊆ V := (image_mono hKU).trans h.image_eq.subset
  have hsupp : Function.support (h.pull c) ⊆ Ψ '' K := by
    intro y hy
    have hyV : y ∈ V := by
      by_contra hn
      exact hy (by simp [pull, hn])
    have : c (h.inv y) ≠ 0 := by
      intro h0'
      exact hy (by simp [pull, hyV, h0'])
    refine ⟨h.inv y, ?_, h.apply_inv hyV⟩
    by_contra hn
    exact this (h0 _ hn)
  have hts : tsupport (h.pull c) ⊆ Ψ '' K := closure_minimal hsupp hK'.isClosed
  refine ⟨?_, hK'.of_isClosed_subset (isClosed_tsupport _) hts, hts⟩
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ V
  · have hev : h.pull c =ᶠ[𝓝 y] fun y => h.jac y * c (h.inv y) := by
      filter_upwards [h.isOpen_target.mem_nhds hy] with z hz
      simp [pull, hz]
    refine ContinuousAt.congr ?_ hev.symm
    have h1 : ContinuousAt h.jac y := h.continuousOn_jac.continuousAt (h.isOpen_target.mem_nhds hy)
    have h2 : ContinuousAt h.inv y :=
      h.continuousOn_inv.continuousAt (h.isOpen_target.mem_nhds hy)
    have h3 : ContinuousAt c (h.inv y) :=
      hc.continuousAt (h.isOpen_source.mem_nhds (h.inv_mem hy))
    exact h1.mul (h3.comp h2)
  · have hyK : y ∉ Ψ '' K := fun hh => hy (hK'V hh)
    have hev : h.pull c =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hyK] with z hz
      exact image_eq_zero_of_notMem_tsupport fun hh => hz (hts hh)
    exact (continuousAt_const).congr hev.symm

/-- **Change of variables against a transported density.** -/
theorem integral_mul_comp (h : C1DiffeoOn Ψ U V) (F c : E → ℝ) :
    ∫ x in U, F (Ψ x) * c x ∂μ = ∫ y in V, F y * h.pull c y ∂μ := by
  rw [h.integral_comp (fun x => F (Ψ x) * c x)]
  refine setIntegral_congr_fun h.isOpen_target.measurableSet fun y hy => ?_
  simp only [pull, indicator_of_mem hy, h.apply_inv hy, smul_eq_mul]
  ring

/-- A linear functional is the sum of its values on a basis, weighted by the coordinates. -/
theorem apply_eq_sum_basis (T : E →L[ℝ] ℝ) (w : E) :
    T w = ∑ i, (Module.finBasis ℝ E).repr w i * T (Module.finBasis ℝ E i) := by
  have h1 := (Module.finBasis ℝ E).sum_repr w
  calc T w = T (∑ i, (Module.finBasis ℝ E).repr w i • Module.finBasis ℝ E i) := by rw [h1]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- The `i`-th coefficient function used to transport a directional derivative. -/
def coeff (Ψ : E → E) (φ : E → ℝ) (v : E) (i : Fin (Module.finrank ℝ E)) (x : E) : ℝ :=
  (Module.finBasis ℝ E).repr (fderiv ℝ Ψ x v) i * φ x

theorem continuousOn_coeff (h : C1DiffeoOn Ψ U V) {φ : E → ℝ} (hφ : Continuous φ) (v : E)
    (i : Fin (Module.finrank ℝ E)) : ContinuousOn (coeff Ψ φ v i) U := by
  have h1 : ContinuousOn (fun x => fderiv ℝ Ψ x v) U :=
    h.continuousOn_fderiv.clm_apply continuousOn_const
  have h2 : Continuous fun w : E => (Module.finBasis ℝ E).repr w i :=
    ((Module.finBasis ℝ E).coord i).continuous_of_finiteDimensional
  exact (h2.comp_continuousOn h1).mul hφ.continuousOn

/-- **Change of variables for the derivative term.** -/
theorem integral_apply_comp (h : C1DiffeoOn Ψ U V) {G : E → E →L[ℝ] ℝ}
    (hG : LocallyIntegrableOn G V μ) {φ : E → ℝ} (hφ : Continuous φ) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) (h0 : ∀ x, x ∉ K → φ x = 0) (v : E) :
    ∫ x in U, G (Ψ x) (fderiv ℝ Ψ x v) * φ x ∂μ =
      ∑ i, ∫ y in V, G y (Module.finBasis ℝ E i) * h.pull (coeff Ψ φ v i) y ∂μ := by
  rw [h.integral_comp (fun x => G (Ψ x) (fderiv ℝ Ψ x v) * φ x)]
  have hint : ∀ i : Fin (Module.finrank ℝ E),
      IntegrableOn (fun y => G y (Module.finBasis ℝ E i) * h.pull (coeff Ψ φ v i) y) V μ := by
    intro i
    obtain ⟨h1, h2, h3⟩ := h.pull_props hK hKU (h.continuousOn_coeff hφ v i) (fun x hx => by
      simp [coeff, h0 x hx])
    exact integrableOn_mul_of_support h.isOpen_target
      ((ContinuousLinearMap.apply ℝ ℝ (Module.finBasis ℝ E i)).locallyIntegrableOn_comp hG)
      h1 h2 (h3.trans ((image_mono hKU).trans h.image_eq.subset))
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine setIntegral_congr_fun h.isOpen_target.measurableSet fun y hy => ?_
  simp only [pull, indicator_of_mem hy, h.apply_inv hy, smul_eq_mul, coeff]
  rw [apply_eq_sum_basis (G y) (fderiv ℝ Ψ (h.inv y) v), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end C1DiffeoOn

variable {Ψ : E → E} {U V : Set E} {u : E → ℝ} {g : E → E →L[ℝ] ℝ}

/-- **Local integrability of the pulled-back derivative.** -/
theorem C1DiffeoOn.locallyIntegrableOn_comp_deriv (h : C1DiffeoOn Ψ U V)
    (hg : LocallyIntegrableOn g V μ) :
    LocallyIntegrableOn (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) U μ := by
  rw [locallyIntegrableOn_iff h.isOpen_source.isLocallyClosed]
  intro K hKU hK
  have h1 : IntegrableOn (fun x => g (Ψ x)) K μ := by
    refine h.integrableOn_comp_compact hKU hK ?_
    exact hg.integrableOn_compact_subset ((image_mono hKU).trans h.image_eq.subset)
      (hK.image_of_continuousOn (h.continuousOn.mono hKU))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.continuousOn_fderiv.mono hKU)
  have hmeas : AEStronglyMeasurable (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) (μ.restrict K) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).aestronglyMeasurable_comp₂ h1.1
      ((h.continuousOn_fderiv.mono hKU).aestronglyMeasurable hK.measurableSet)
  refine Integrable.mono' (h1.norm.mul_const C) hmeas ?_
  refine (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx => ?_)
  calc ‖(g (Ψ x)).comp (fderiv ℝ Ψ x)‖ ≤ ‖g (Ψ x)‖ * ‖fderiv ℝ Ψ x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖g (Ψ x)‖ * C := mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)

/-- **Weak derivatives pull back under `C¹` diffeomorphisms.** If `u` has weak derivative `g` on
`V` and `Ψ` is a `C¹` diffeomorphism of `U` onto `V` (`C1DiffeoOn Ψ U V`: only `C¹`), then `u ∘ Ψ`
has weak derivative `x ↦ (g (Ψ x)) ∘ DΨ(x)` on `U`. -/
theorem HasWeakDerivOn.comp_c1Diffeo (h : C1DiffeoOn Ψ U V) (hu : HasWeakDerivOn μ V u g) :
    HasWeakDerivOn μ U (fun x => u (Ψ x)) (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) := by
  refine ⟨h.locallyIntegrableOn_comp hu.1, h.locallyIntegrableOn_comp_deriv hu.2.1,
    fun φ hφ v => ?_⟩
  -- the compact sets
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφ.2.1
  have hKU : K ⊆ U := hφ.2.2
  have hK' : IsCompact (Ψ '' K) := hK.image_of_continuousOn (h.continuousOn.mono hKU)
  have hK'V : Ψ '' K ⊆ V := (image_mono hKU).trans h.image_eq.subset
  obtain ⟨ε, hε, hsub⟩ := hK'.exists_cthickening_subset_open h.isOpen_target hK'V
  set W := thickening ε (Ψ '' K) with hWdef
  have hWo : IsOpen W := isOpen_thickening
  have hWc : IsCompact (closure W) :=
    hK'.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
  have hWV : closure W ⊆ V :=
    (closure_thickening_subset_cthickening _ _).trans hsub
  have hK'W : Ψ '' K ⊆ W := self_subset_thickening hε _
  obtain ⟨χ, N, -, -, -, -, hun, -, hconv_u, hconv_g⟩ :=
    exists_smooth_approx h.isOpen_target hu hWo hWc hWV
  set un : ℕ → E → ℝ := fun n => mol μ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun x => χ x * u x
    with hundef
  have hunC : ∀ n, ContDiff ℝ ∞ (un n) := hun
  -- the identity for the smooth functions
  have hweak : ∀ n, ∫ x in U, un n (Ψ x) * fderiv ℝ φ x v ∂μ =
      -∫ x in U, fderiv ℝ (un n) (Ψ x) (fderiv ℝ Ψ x v) * φ x ∂μ := by
    intro n
    have hcd : ContDiffOn ℝ 1 (fun x => un n (Ψ x)) U :=
      ((hunC n).of_le (by simp)).comp_contDiffOn h.contDiffOn
    have := (hasWeakDerivOn_of_contDiffOn (μ := μ) h.isOpen_source hcd).2.2 φ hφ v
    rw [this]
    congr 1
    refine setIntegral_congr_fun h.isOpen_source.measurableSet fun x hx => ?_
    have hd := (((hunC n).differentiable (by simp)) (Ψ x)).hasFDerivAt.comp x (h.hasFDerivAt hx)
    change fderiv ℝ (fun x => un n (Ψ x)) x v * φ x = _
    rw [show fderiv ℝ (fun x => un n (Ψ x)) x = (fderiv ℝ (un n) (Ψ x)).comp (fderiv ℝ Ψ x) from
      hd.fderiv]
    rfl
  -- convergence of the left side
  have hA_cont := h.pull_props hK hKU (hφ.continuous_fderiv_apply v).continuousOn
    (fun x hx => IsTestOn.fderiv_apply_eq_zero hx v)
  have hVW : ∀ (f ψ : E → ℝ), (∀ x, x ∉ Ψ '' K → ψ x = 0) →
      ∫ y in V, f y * ψ y ∂μ = ∫ y in W, f y * ψ y ∂μ := fun f ψ hψ =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h.isOpen_target.measurableSet
      (subset_closure.trans hWV) fun y hy => by simp [hψ y fun hh => hy.2 (hK'W hh)]
  have hψ0 : ∀ ψ : E → ℝ, tsupport ψ ⊆ Ψ '' K → ∀ x, x ∉ Ψ '' K → ψ x = 0 :=
    fun ψ hψ x hx => image_eq_zero_of_notMem_tsupport fun hh => hx (hψ hh)
  have hA : Tendsto (fun n => ∫ x in U, un n (Ψ x) * fderiv ℝ φ x v ∂μ) atTop
      (𝓝 (∫ x in U, u (Ψ x) * fderiv ℝ φ x v ∂μ)) := by
    simp_rw [h.integral_mul_comp (un _) (fun x => fderiv ℝ φ x v), h.integral_mul_comp u]
    have e : ∀ f : E → ℝ, ∫ y in V, f y * h.pull (fun x => fderiv ℝ φ x v) y ∂μ =
        ∫ y in W, f y * h.pull (fun x => fderiv ℝ φ x v) y ∂μ := fun f =>
      hVW f _ (hψ0 _ hA_cont.2.2)
    simp_rw [e]
    exact tendsto_setIntegral_mul_of_tendsto_eLpNorm hWo le_rfl
      (fun n => (hunC n).continuous.continuousOn.locallyIntegrableOn hWo.measurableSet)
      (hu.1.mono_set (subset_closure.trans hWV)) hconv_u hA_cont.1 hA_cont.2.1
      (hA_cont.2.2.trans hK'W)
  -- convergence of the right side
  have hLoc : ∀ n, LocallyIntegrableOn (fun y => fderiv ℝ (un n) y) V μ := fun n =>
    ((hunC n).continuous_fderiv (by simp)).continuousOn.locallyIntegrableOn
      h.isOpen_target.measurableSet
  have hBn : ∀ n, ∫ x in U, fderiv ℝ (un n) (Ψ x) (fderiv ℝ Ψ x v) * φ x ∂μ =
      ∑ i, ∫ y in W, fderiv ℝ (un n) y (Module.finBasis ℝ E i) *
        h.pull (C1DiffeoOn.coeff Ψ φ v i) y ∂μ := by
    intro n
    rw [h.integral_apply_comp (hLoc n) hφ.continuous hK hKU
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h.pull_props hK hKU (h.continuousOn_coeff hφ.continuous v i) (fun x hx => by
      simp [C1DiffeoOn.coeff, image_eq_zero_of_notMem_tsupport hx])
    exact hVW _ _ (hψ0 _ this.2.2)
  have hBg : ∫ x in U, g (Ψ x) (fderiv ℝ Ψ x v) * φ x ∂μ =
      ∑ i, ∫ y in W, g y (Module.finBasis ℝ E i) *
        h.pull (C1DiffeoOn.coeff Ψ φ v i) y ∂μ := by
    rw [h.integral_apply_comp hu.2.1 hφ.continuous hK hKU
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h.pull_props hK hKU (h.continuousOn_coeff hφ.continuous v i) (fun x hx => by
      simp [C1DiffeoOn.coeff, image_eq_zero_of_notMem_tsupport hx])
    exact hVW _ _ (hψ0 _ this.2.2)
  have hB : Tendsto (fun n => ∫ x in U, fderiv ℝ (un n) (Ψ x) (fderiv ℝ Ψ x v) * φ x ∂μ)
      atTop (𝓝 (∫ x in U, g (Ψ x) (fderiv ℝ Ψ x v) * φ x ∂μ)) := by
    simp_rw [hBn, hBg]
    refine tendsto_finsetSum _ fun i _ => ?_
    have := h.pull_props hK hKU (h.continuousOn_coeff hφ.continuous v i) (fun x hx => by
      simp [C1DiffeoOn.coeff, image_eq_zero_of_notMem_tsupport hx])
    refine tendsto_setIntegral_mul_of_tendsto_eLpNorm hWo le_rfl (f := fun n y =>
      fderiv ℝ (un n) y (Module.finBasis ℝ E i)) (F := fun y => g y (Module.finBasis ℝ E i))
      (fun n => ?_) ?_ (hconv_g _) this.1 this.2.1 (this.2.2.trans hK'W)
    · exact (((hunC n).continuous_fderiv (by simp)).clm_apply
        continuous_const).continuousOn.locallyIntegrableOn hWo.measurableSet
    · exact ((ContinuousLinearMap.apply ℝ ℝ _).locallyIntegrableOn_comp hu.2.1).mono_set
        (subset_closure.trans hWV)
  have hlim := tendsto_nhds_unique (hA.congr fun n => hweak n) hB.neg
  simpa using hlim

end

end AnalysisBase.Sobolev.OpenWeak
