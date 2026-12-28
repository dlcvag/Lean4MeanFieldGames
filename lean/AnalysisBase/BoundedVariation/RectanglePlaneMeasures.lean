/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.DerivativeInterface
import AnalysisBase.BoundedVariation.SignedIntegral
import AnalysisBase.BoundedVariation.VariationDensity

/-! # Coordinate bridge and derivative measures for planar BV functions

Supporting material for `AnalysisBase.BoundedVariation.RectangleDerivative`: the identification
`E 2 ≃L[ℝ] ℝ × ℝ`, `x ↦ (x 0, x 1)`, with its measure-preservation and change-of-variables
lemmas, signed-measure integration of compactly supported continuous functions, smooth Urysohn
cutoffs with the resulting uniqueness and nonnegativity criteria for signed measures on open
planar sets via `C¹` test functions, and the construction of the coordinate derivative
measures `coordMeasure D i` of a vector measure `D` on `E 2`. The declarations live in the
namespace `AnalysisBase.BoundedVariation.RectangleDerivative`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

namespace RectangleDerivative

/-! ### Coordinate bridge between `E 2` and `ℝ × ℝ` -/

/-- The continuous linear equivalence `E 2 ≃L[ℝ] ℝ × ℝ`, `x ↦ (x 0, x 1)`. -/
def planeCLE : E 2 ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- `planeCLE x = (x 0, x 1)`. -/
theorem planeCLE_apply (x : E 2) : planeCLE x = (x 0, x 1) := rfl

/-- The measurable equivalence `E 2 ≃ᵐ ℝ × ℝ`, `x ↦ (x 0, x 1)`. -/
def planeMeasEquiv : E 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

/-- The underlying function of `planeMeasEquiv` is `planeCLE`. -/
theorem coe_planeMeasEquiv : (planeMeasEquiv : E 2 → ℝ × ℝ) = planeCLE := rfl

/-- The coordinate equivalence `planeCLE` carries Lebesgue measure on `E 2` to Lebesgue measure on
`ℝ × ℝ`. -/
theorem measurePreserving_plane : MeasurePreserving planeCLE volume volume := by
  change MeasurePreserving (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) volume volume
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- For measurable `Ω ⊆ ℝ × ℝ`, `planeCLE` carries Lebesgue measure restricted to `planeCLE ⁻¹' Ω`
to Lebesgue measure restricted to `Ω`. -/
theorem measurePreserving_plane_restrict {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) :
    MeasurePreserving planeCLE (volume.restrict (planeCLE ⁻¹' Ω)) (volume.restrict Ω) :=
  measurePreserving_plane.restrict_preimage hΩ

/-- The two coordinate directions `(1, 0)` and `(0, 1)` of `ℝ × ℝ`, indexed by `Fin 2`. -/
def basisDir : Fin 2 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)

/-- `planeCLE` sends the `i`-th basis vector of `E 2` to the coordinate direction `basisDir i`. -/
theorem planeCLE_single (i : Fin 2) :
    planeCLE (EuclideanSpace.single i 1) = basisDir i := by
  fin_cases i <;> ext <;> simp [planeCLE, basisDir]

/-- For `ζ` of class `C¹` on `ℝ × ℝ`, the `i`-th coordinate derivative of `ζ ∘ planeCLE` at `x` is
the Fréchet derivative of `ζ` at `planeCLE x` in the direction `basisDir i`. -/
theorem coordDeriv_comp_planeCLE {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (i : Fin 2) (x : E 2) :
    coordDeriv (fun y => ζ (planeCLE y)) i x = fderiv ℝ ζ (planeCLE x) (basisDir i) := by
  have hd : DifferentiableAt ℝ ζ (planeCLE x) := hζ.differentiable one_ne_zero (planeCLE x)
  have hcomp := (hd.hasFDerivAt.comp x (planeCLE.hasFDerivAt (x := x))).fderiv
  change fderiv ℝ (ζ ∘ planeCLE) x (EuclideanSpace.single i 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, planeCLE_single]

/-- A `C¹` compactly supported `ζ` on `ℝ × ℝ` with `tsupport ζ ⊆ Ω` pulls back along `planeCLE` to
a scalar test function on `planeCLE ⁻¹' Ω`. -/
def toScalarTest {Ω : Set (ℝ × ℝ)} {ζ : ℝ × ℝ → ℝ}
    (hζr : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ Ω) :
    ScalarTest 2 (planeCLE ⁻¹' Ω) where
  val := fun x => ζ (planeCLE x)
  regular := hζr.comp planeCLE.contDiff
  compact := hζc.comp_homeomorph planeCLE.toHomeomorph
  inside := by
    intro x hx
    have hx' : x ∈ planeCLE.toHomeomorph ⁻¹' tsupport ζ := by
      rwa [← tsupport_comp_eq_preimage ζ planeCLE.toHomeomorph]
    exact hζs hx'

/-- For measurable `Ω`, `g ∘ planeCLE` is integrable on `planeCLE ⁻¹' Ω` iff `g` is integrable on
`Ω`. -/
theorem integrableOn_comp_planeCLE_iff {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {g : ℝ × ℝ → ℝ} :
    Integrable (fun x : E 2 => g (planeCLE x)) (volume.restrict (planeCLE ⁻¹' Ω)) ↔
      IntegrableOn g Ω volume := by
  rw [IntegrableOn, ← (measurePreserving_plane_restrict hΩ).integrable_comp_emb
    planeMeasEquiv.measurableEmbedding]
  rfl

/-- For measurable `Ω`, the integral of `g ∘ planeCLE` over `planeCLE ⁻¹' Ω` equals the integral
of `g` over `Ω`. -/
theorem setIntegral_comp_planeCLE {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (g : ℝ × ℝ → ℝ) :
    (∫ x in planeCLE ⁻¹' Ω, g (planeCLE x)) = ∫ z in Ω, g z :=
  (measurePreserving_plane_restrict hΩ).integral_comp planeMeasEquiv.measurableEmbedding g

/-- For measurable `Ω`, the `L¹` seminorm of `g ∘ planeCLE` on `planeCLE ⁻¹' Ω` equals the `L¹`
seminorm of `g` on `Ω`. -/
theorem eLpNorm_comp_planeCLE {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (g : ℝ × ℝ → ℝ) :
    eLpNorm (fun x : E 2 => g (planeCLE x)) 1 (volume.restrict (planeCLE ⁻¹' Ω)) =
      eLpNorm g 1 (volume.restrict Ω) := by
  rw [← (measurePreserving_plane_restrict hΩ).map_eq, ← coe_planeMeasEquiv,
    planeMeasEquiv.measurableEmbedding.eLpNorm_map_measure]
  rfl

/-! ### Signed-measure integration via Jordan decomposition -/

/-- A continuous compactly supported function is integrable against any signed measure on a
topological measurable space with open sets measurable. -/
theorem integrable_signed_of_continuous_compact {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : SignedMeasure X) {ζ : X → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) :
    μ.Integrable ζ := by
  let := isFiniteMeasure_variation_signed μ
  exact hζ.integrable_of_hasCompactSupport hζc

/-! ### Smooth Urysohn cutoffs, uniqueness, and measure nonnegativity on open planar sets -/

/-- For a compact `K` inside an open `U ⊆ ℝ × ℝ` there is a `C¹` cutoff with values in `[0, 1]`,
compact support inside `U`, and equal to `1` on `K`. -/
theorem plane_compact_cutoff {K U : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧ (∀ z ∈ K, f z = 1) := by
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V, hVo, hKV, hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hWo).mem_nhdsSet.mpr (subset_inter hKU hKW))
  obtain ⟨f, hf, hfr, hfs, hfK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hVo hK.isClosed hKV
  refine ⟨f, hf, ?_, ?_, fun z => hfr (mem_range_self z), fun z hz => (hfK z).mp hz⟩
  · change IsCompact (closure (Function.support f))
    rw [hfs]
    exact hWc.of_isClosed_subset isClosed_closure
      (hVU.trans (inter_subset_right.trans subset_closure))
  · change closure (Function.support f) ⊆ U
    rw [hfs]
    exact hVU.trans inter_subset_left

/-- If a signed measure integrates every nonnegative `C¹` compactly supported test function inside
an open `Ω` to a nonnegative number, then it is nonnegative on every compact subset of `Ω`. -/
theorem nonneg_compact_of_c1_test_nonneg {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (σ : SignedMeasure (ℝ × ℝ))
    (htest : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ω → (∀ z, 0 ≤ ζ z) → 0 ≤ ∫ᵛ z, ζ z ∂•σ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    0 ≤ σ K := by
  let := isFiniteMeasure_variation_signed σ
  by_contra hlt
  push Not at hlt
  set ε : ℝ := -σ K
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨U, hKU, hU, _, hsmall⟩ := hK.measurableSet.exists_isOpen_sdiff_lt
    (measure_ne_top σ.variation K) he
  obtain ⟨ζ, hζr, hζc, hζs, hζb, hζK⟩ :=
    plane_compact_cutoff hK (hΩ.inter hU) (subset_inter hKΩ hKU)
  have hζi : σ.Integrable ζ := integrable_signed_of_continuous_compact σ hζr.continuous hζc
  have hKi : σ.Integrable (K.indicator fun _ => (1 : ℝ)) :=
    (integrable_const 1).indicator hK.measurableSet
  have hζ_nonneg : 0 ≤ ∫ᵛ z, ζ z ∂•σ :=
    htest ζ hζr hζc (hζs.trans inter_subset_left) (fun z => (hζb z).1)
  have hK_int : (∫ᵛ z, K.indicator (fun _ => (1 : ℝ)) z ∂•σ) = σ K := by
    rw [VectorMeasure.integral_indicator_const _ hK.measurableSet]
    simp
  have hbound : ∀ z, ‖ζ z - K.indicator (fun _ => (1 : ℝ)) z‖ₑ ≤
      (U \ K).indicator (fun _ => (1 : ℝ≥0∞)) z := by
    intro z
    by_cases hzK : z ∈ K
    · simp [hzK, hζK z hzK]
    by_cases hzU : z ∈ U
    · simp only [hzK, indicator_of_notMem, sub_zero, Set.mem_sdiff, hzU, not_false_eq_true,
        and_self, indicator_of_mem]
      rw [Real.enorm_eq_ofReal (hζb z).1]
      exact ENNReal.ofReal_le_one.mpr (hζb z).2
    · have hζ0 : ζ z = 0 := image_eq_zero_of_notMem_tsupport fun hz => hzU (hζs hz).2
      simp [hzK, hzU, hζ0]
  have hdiff_enorm : ENNReal.ofReal ε ≤ ‖∫ᵛ z, ζ z - K.indicator (fun _ => (1 : ℝ)) z ∂•σ‖ₑ := by
    rw [VectorMeasure.integral_fun_sub hζi hKi, hK_int, ← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ε ≤ (∫ᵛ z, ζ z ∂•σ) - σ K := by dsimp [ε]; linarith
    exact hle.trans (le_abs_self _)
  have hlt_eps : ENNReal.ofReal ε < ENNReal.ofReal ε := calc
    ENNReal.ofReal ε ≤ ‖∫ᵛ z, ζ z - K.indicator (fun _ => (1 : ℝ)) z ∂•σ‖ₑ := hdiff_enorm
    _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
        ∫⁻ z, ‖ζ z - K.indicator (fun _ => (1 : ℝ)) z‖ₑ ∂σ.variation :=
      VectorMeasure.enorm_integral_le_lintegral_enorm
    _ ≤ 1 * ∫⁻ z, (U \ K).indicator (fun _ => (1 : ℝ≥0∞)) z ∂σ.variation :=
      mul_le_mul' ContinuousLinearMap.opENorm_lsmul_le (lintegral_mono hbound)
    _ = σ.variation (U \ K) := by
      rw [one_mul, lintegral_indicator (hU.measurableSet.diff hK.measurableSet)]
      simp
    _ < ENNReal.ofReal ε := hsmall
  exact lt_irrefl _ hlt_eps

/-- A signed measure on `ℝ × ℝ` vanishing off an open `Ω` and nonnegative against all nonnegative
`C¹` test functions with compact support in `Ω` is nonnegative on every measurable set. -/
theorem nonneg_of_c1_test_nonneg {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (σ : SignedMeasure (ℝ × ℝ))
    (hdisj : ∀ A, MeasurableSet A → Disjoint A Ω → σ A = 0)
    (htest : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ω → (∀ z, 0 ≤ ζ z) → 0 ≤ ∫ᵛ z, ζ z ∂•σ) :
    ∀ A, MeasurableSet A → 0 ≤ σ A := by
  let := isFiniteMeasure_variation_signed σ
  have hinside : ∀ B : Set (ℝ × ℝ), MeasurableSet B → B ⊆ Ω → 0 ≤ σ B := by
    intro B hBm hBΩ
    by_contra hlt
    push Not at hlt
    set ε : ℝ := -σ B
    have hε : 0 < ε := by dsimp [ε]; linarith
    have he : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨K, hKB, hK, hsmall⟩ := hBm.exists_isCompact_sdiff_lt
      (measure_ne_top σ.variation B) he
    have hK_nonneg : 0 ≤ σ K := nonneg_compact_of_c1_test_nonneg hΩ σ htest hK (hKB.trans hBΩ)
    have hsplit : σ (B \ K) = σ B - σ K := VectorMeasure.of_sdiff hK.measurableSet hBm hKB
    have hBK_enorm : ENNReal.ofReal ε ≤ ‖σ (B \ K)‖ₑ := by
      rw [hsplit, ← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : ε ≤ -(σ B - σ K) := by dsimp [ε]; linarith
      exact hle.trans (neg_le_abs _)
    have hlt_eps : ENNReal.ofReal ε < ENNReal.ofReal ε := calc
      ENNReal.ofReal ε ≤ ‖σ (B \ K)‖ₑ := hBK_enorm
      _ ≤ σ.variation (B \ K) := VectorMeasure.enorm_measure_le_variation _ _
      _ < ENNReal.ofReal ε := hsmall
    exact lt_irrefl _ hlt_eps
  intro A hA
  have hsplit : A = (A ∩ Ω) ∪ (A \ Ω) := by simp
  have hout : σ (A \ Ω) = 0 :=
    hdisj (A \ Ω) (hA.diff hΩ.measurableSet) disjoint_sdiff_left
  calc
    0 ≤ σ (A ∩ Ω) := hinside (A ∩ Ω) (hA.inter hΩ.measurableSet) inter_subset_right
    _ = σ (A ∩ Ω) + σ (A \ Ω) := by rw [hout, add_zero]
    _ = σ A := by
      conv_rhs => rw [hsplit]
      exact (VectorMeasure.of_union (v := σ) disjoint_inf_sdiff
        (hA.inter hΩ.measurableSet) (hA.diff hΩ.measurableSet)).symm

/-- A signed measure on `ℝ × ℝ` vanishing off an open `Ω` and annihilating all `C¹` test functions
with compact support in `Ω` is zero. -/
theorem eq_zero_of_c1_test_eq_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (σ : SignedMeasure (ℝ × ℝ))
    (hdisj : ∀ A, MeasurableSet A → Disjoint A Ω → σ A = 0)
    (htest : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ω → (∫ᵛ z, ζ z ∂•σ) = 0) :
    σ = 0 := by
  have hge : ∀ A, MeasurableSet A → 0 ≤ σ A :=
    nonneg_of_c1_test_nonneg hΩ σ hdisj fun ζ hζr hζc hζs _ => (htest ζ hζr hζc hζs).symm.le
  have hle : ∀ A, MeasurableSet A → 0 ≤ (-σ) A :=
    nonneg_of_c1_test_nonneg hΩ (-σ)
      (fun A hA hd => by simp [hdisj A hA hd])
      (fun ζ hζr hζc hζs _ => by
        simp [VectorMeasure.integral_neg_vectorMeasure, htest ζ hζr hζc hζs])
  ext A hA
  have h1 := hge A hA
  have h2 : (-σ) A = -σ A := rfl
  have h3 := hle A hA
  rw [h2] at h3
  simp only [zero_apply]
  linarith

/-- Two signed measures vanishing off an open `Ω` that both realise the integration-by-parts
identity of `f` in direction `v` against `C¹` test functions with compact support in `Ω`
coincide. -/
theorem signedMeasure_eq_of_ibp_coord {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ × ℝ → ℝ} {v : ℝ × ℝ} {μ₁ μ₂ : SignedMeasure (ℝ × ℝ)}
    (h₁_disj : ∀ A, MeasurableSet A → Disjoint A Ω → μ₁ A = 0)
    (h₂_disj : ∀ A, MeasurableSet A → Disjoint A Ω → μ₂ A = 0)
    (h₁_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω →
      (∫ z in Ω, f z * fderiv ℝ ζ z v) = -jordanIntegral μ₁ ζ)
    (h₂_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω →
      (∫ z in Ω, f z * fderiv ℝ ζ z v) = -jordanIntegral μ₂ ζ) :
    μ₁ = μ₂ := by
  apply sub_eq_zero.mp
  refine eq_zero_of_c1_test_eq_zero hΩ (μ₁ - μ₂) (fun A hA hd => ?_) (fun ζ hζr hζc hζs => ?_)
  · simp [h₁_disj A hA hd, h₂_disj A hA hd]
  · have hi₁ := integrable_signed_of_continuous_compact μ₁ hζr.continuous hζc
    have hi₂ := integrable_signed_of_continuous_compact μ₂ hζr.continuous hζc
    rw [VectorMeasure.integral_sub_vectorMeasure hi₁ hi₂,
      integral_eq_jordanIntegral μ₁ hi₁, integral_eq_jordanIntegral μ₂ hi₂]
    have heq := (h₁_ibp ζ hζr hζc hζs).symm.trans (h₂_ibp ζ hζr hζc hζs)
    linarith [neg_injective heq]

/-! ### Construction of coordinate derivative measures from `HasBVGradient` -/

/-- The signed measure on `ℝ × ℝ` obtained from the `i`-th component of a vector measure `D` on `E
2` by pushing forward along `planeCLE`. -/
def coordMeasure (D : VectorMeasure (E 2) (E 2)) (i : Fin 2) :
    SignedMeasure (ℝ × ℝ) :=
  (D.mapRange (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous).map
    planeCLE

/-- The total variation of the `i`-th coordinate measure of `D` is at most the total variation of
`D`. -/
theorem coordMeasure_variation_le (D : VectorMeasure (E 2) (E 2)) (i : Fin 2) :
    (coordMeasure D i).variation univ ≤ D.variation univ := by
  let D_i : SignedMeasure (E 2) :=
    D.mapRange (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous
  have hle_i : D_i.variation ≤ D.variation := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro s _
    exact (PiLp.enorm_apply_le (D s) i).trans (D.enorm_measure_le_variation s)
  calc
    (coordMeasure D i).variation univ = (D_i.map planeMeasEquiv).variation univ := rfl
    _ = (D_i.variation.map planeMeasEquiv) univ := by
      rw [planeMeasEquiv.measurableEmbedding.variation_map]
    _ = D_i.variation univ := by
      rw [Measure.map_apply planeMeasEquiv.measurable MeasurableSet.univ, preimage_univ]
    _ ≤ D.variation univ := hle_i univ

/-- If `D` is the BV gradient of `u` on `planeCLE ⁻¹' Ω`, then the coordinate measures of `D`
vanish on measurable sets disjoint from open `Ω`. -/
theorem coordMeasure_disjoint {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : E 2 → ℝ} {D : VectorMeasure (E 2) (E 2)}
    (hD : HasBVGradient (planeCLE ⁻¹' Ω) u D) (i : Fin 2)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hd : Disjoint A Ω) :
    coordMeasure D i A = 0 := by
  have hpre_m : MeasurableSet (planeCLE ⁻¹' A) := planeCLE.continuous.measurable hA
  have hpre_sub : planeCLE ⁻¹' A ⊆ (planeCLE ⁻¹' Ω)ᶜ := by
    intro x hx hxΩ
    exact hd.le_bot ⟨hx, hxΩ⟩
  have hΩE_open : IsOpen (planeCLE ⁻¹' Ω) := hΩ.preimage planeCLE.continuous
  have hD_zero : D (planeCLE ⁻¹' A) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hΩE_open.measurableSet.compl).mp hD.2.2.1
      (planeCLE ⁻¹' A) hpre_sub hpre_m
  change (D.mapRange (EuclideanSpace.proj i).toAddMonoidHom
    (EuclideanSpace.proj i).continuous).map planeCLE A = 0
  rw [VectorMeasure.map_apply _ planeCLE.continuous.measurable hA]
  simp [hD_zero]

/-- If `D` is the BV gradient of `u` on `planeCLE ⁻¹' Ω`, the integral of a `C¹` test function `ζ`
compactly supported in `Ω` against `coordMeasure D i` is the `i`-th component of the integral of
the pulled-back test function against `D`. -/
theorem coordMeasure_integral_test {Ω : Set (ℝ × ℝ)}
    {u : E 2 → ℝ} {D : VectorMeasure (E 2) (E 2)}
    (hD : HasBVGradient (planeCLE ⁻¹' Ω) u D) (i : Fin 2)
    {ζ : ℝ × ℝ → ℝ} (hζr : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ Ω) :
    (∫ᵛ z, ζ z ∂•coordMeasure D i) =
      (∫ᵛ x, (toScalarTest hζr hζc hζs).val x ∂•D) i := by
  let := IsFiniteMeasure.mk hD.2.1
  let φ := toScalarTest hζr hζc hζs
  let P : E 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  let D_i : SignedMeasure (E 2) := D.mapRange P.toAddMonoidHom P.continuous
  change (∫ᵛ z, ζ z ∂•(D_i.map planeMeasEquiv)) = P (∫ᵛ x, φ.val x ∂•D)
  rw [VectorMeasure.integral_map_equiv planeMeasEquiv ζ]
  have hφ_D : D.Integrable φ.val := (hD.2.2.2 φ).1
  have hP_apply : P (∫ᵛ x, φ.val x ∂•D) =
      ∫ᵛ x, φ.val x ∂[(ContinuousLinearMap.compL ℝ (E 2) (E 2) ℝ P) ∘L
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E 2 →L[ℝ] E 2); D] :=
    VectorMeasure.continuousLinearMap_apply_integral
      (μ := D) (f := φ.val)
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E 2 →L[ℝ] E 2))
      (C := P) hφ_D
  rw [hP_apply]
  have hle_i : D_i.variation ≤ (1 : ℝ≥0∞) • D.variation := by
    rw [one_smul]
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro s _
    exact (PiLp.enorm_apply_le (D s) i).trans (D.enorm_measure_le_variation s)
  let B_P := (ContinuousLinearMap.compL ℝ (E 2) (E 2) ℝ P) ∘L
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E 2 →L[ℝ] E 2)
  have htrans : D_i.transpose (ContinuousLinearMap.lsmul ℝ ℝ) = D.transpose B_P := by
    ext s a
    simp [VectorMeasure.transpose, D_i, B_P]
  have hdom_i : DominatedFinMeasAdditive D_i.variation (D.transpose B_P)
      ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ := by
    rw [← htrans]
    exact dominatedFinMeasAdditive_cbmApplyMeasure D_i (ContinuousLinearMap.lsmul ℝ ℝ)
  calc
    (∫ᵛ x, φ.val x ∂•D_i) = setToFun D_i.variation (D.transpose B_P) hdom_i φ.val := by
      rw [VectorMeasure.integral_eq_setToFun]
      congr! 1
    _ = setToFun D.variation (D.transpose B_P)
          (dominatedFinMeasAdditive_cbmApplyMeasure D B_P) φ.val :=
      (setToFun_congr_measure_of_integrable 1 ENNReal.one_ne_top hle_i
        (dominatedFinMeasAdditive_cbmApplyMeasure D B_P) hdom_i φ.val hφ_D).symm
    _ = ∫ᵛ x, φ.val x ∂[B_P; D] := rfl

end RectangleDerivative

end

end AnalysisBase.BoundedVariation
