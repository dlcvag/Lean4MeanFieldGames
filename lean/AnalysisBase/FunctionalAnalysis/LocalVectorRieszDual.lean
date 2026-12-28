/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualitySigmaFinite

/-!
# A functional on `C_c` dominated by the `L¹` norm has a bounded density

If `ℓ : C_c(X, ℝ) → ℝ` is linear with `|ℓ f| ≤ ∫ |f| dμ` for a measure `μ` that is finite on
compact sets of a second countable locally compact Hausdorff space, then
`ℓ f = ∫ s f dμ` for a bounded measurable `s`. This is the first half of Evans–Gariepy,
Theorem 1.38, proof Step 7 (Claim 5), printed p. 63. The book says only that the functional is
extended to `L¹(μ)`. Here it is extended from the subspace of `L¹(μ)` spanned by `C_c` by the
Hahn–Banach theorem, which gives the representer without using the density of `C_c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem integrable_cc (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℝ)) :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

/-- The class in `L¹(μ)` of a compactly supported continuous function. -/
noncomputable def ccToLp (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    C_c(X, ℝ) →ₗ[ℝ] Lp ℝ 1 μ where
  toFun f := (memLp_one_iff_integrable.2 (integrable_cc μ f)).toLp f
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (by simp)
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (by simp)

theorem norm_ccToLp (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℝ)) :
    ‖ccToLp μ f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (integrable_cc μ f))] with x hx
  simp only [ccToLp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx]

/-- A linear functional on `C_c(X, ℝ)` dominated by the `L¹(μ)` norm is integration against a
bounded measurable density `s` with `|s| ≤ 1` `μ`-a.e. -/
theorem exists_bounded_density (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (ℓ : C_c(X, ℝ) →ₗ[ℝ] ℝ) (hℓ : ∀ f : C_c(X, ℝ), |ℓ f| ≤ ∫ x, ‖f x‖ ∂μ) :
    ∃ s : X → ℝ, AEStronglyMeasurable s μ ∧ (∀ᵐ x ∂μ, ‖s x‖ ≤ 1) ∧
      ∀ f : C_c(X, ℝ), Integrable (fun x => s x * f x) μ ∧ ℓ f = ∫ x, s x * f x ∂μ := by
  classical
  let T := ccToLp μ
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective T.rangeRestrict
    (LinearMap.range_rangeRestrict T)
  have hrT : ∀ y : LinearMap.range T, T (r y) = y := fun y => by
    have := congrArg (fun F => (F y : Lp ℝ 1 μ)) hr
    simpa using this
  -- the functional is zero on the kernel of `T`
  have hker : ∀ f : C_c(X, ℝ), T f = 0 → ℓ f = 0 := fun f hf => by
    have := hℓ f
    rw [← norm_ccToLp, show ccToLp μ f = T f from rfl, hf, norm_zero] at this
    exact abs_nonpos_iff.1 this
  let φ0 : LinearMap.range T →ₗ[ℝ] ℝ := ℓ ∘ₗ r
  have hφ0 : ∀ y, |φ0 y| ≤ 1 * ‖y‖ := fun y => by
    have := hℓ (r y)
    rw [← norm_ccToLp, show ccToLp μ (r y) = T (r y) from rfl, hrT] at this
    rw [one_mul]
    exact this
  let φ1 : LinearMap.range T →L[ℝ] ℝ := φ0.mkContinuous 1 (fun y => by
    rw [Real.norm_eq_abs]; exact hφ0 y)
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_extension_norm_eq (LinearMap.range T) φ1
  have hΦ1 : ‖Φ‖ ≤ 1 := by
    rw [hΦn]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  haveI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  haveI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  obtain ⟨g, hgn, hrep, -⟩ := AnalysisBase.Lp.exists_representer_of_sigmaFinite
    (μ := μ) (p := 1) (q := ⊤) ENNReal.one_ne_top Φ
  have hgle : ‖g‖ ≤ 1 := hgn.trans_le hΦ1
  have hbound : ∀ᵐ x ∂μ, ‖(g : X → ℝ) x‖ ≤ 1 := by
    have hfin : eLpNorm (g : X → ℝ) ⊤ μ ≠ ⊤ := Lp.eLpNorm_ne_top g
    have hle : eLpNorm (g : X → ℝ) ⊤ μ ≤ 1 := by
      have : (eLpNorm (g : X → ℝ) ⊤ μ).toReal ≤ 1 := by rw [← Lp.norm_def]; exact hgle
      calc eLpNorm (g : X → ℝ) ⊤ μ = ENNReal.ofReal (eLpNorm (g : X → ℝ) ⊤ μ).toReal :=
            (ENNReal.ofReal_toReal hfin).symm
        _ ≤ 1 := ENNReal.ofReal_le_one.2 this
    filter_upwards [ae_le_eLpNormEssSup (f := (g : X → ℝ)) (μ := μ)] with x hx
    have hx' : ‖(g : X → ℝ) x‖ₑ ≤ eLpNorm (g : X → ℝ) ⊤ μ := by
      rw [eLpNorm_exponent_top]
      · exact hx
      · exact Lp.aestronglyMeasurable g
    have := hx'.trans hle
    rw [← ofReal_norm] at this
    exact ENNReal.ofReal_le_one.1 this
  have hmeas : AEStronglyMeasurable (g : X → ℝ) μ := Lp.aestronglyMeasurable g
  refine ⟨g, hmeas, hbound, fun f => ?_⟩
  have hint : Integrable (fun x => (g : X → ℝ) x * f x) μ :=
    Integrable.bdd_mul (integrable_cc μ f) hmeas hbound
  refine ⟨hint, ?_⟩
  have h1 : ℓ f = φ0 ⟨T f, LinearMap.mem_range_self T f⟩ := by
    have h2 : T (r ⟨T f, LinearMap.mem_range_self T f⟩ - f) = 0 := by
      rw [map_sub, hrT]; simp
    have := hker _ h2
    rw [map_sub] at this
    simp only [φ0, LinearMap.comp_apply]
    linarith
  have hΦTf : Φ (T f) = φ0 ⟨T f, LinearMap.mem_range_self T f⟩ := by
    have := hΦ ⟨T f, LinearMap.mem_range_self T f⟩
    simpa [φ1] using this
  rw [h1, ← hΦTf, hrep (T f)]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (integrable_cc μ f))] with x hx
  simp only [T, ccToLp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx]

end AnalysisBase.FunctionalAnalysis
