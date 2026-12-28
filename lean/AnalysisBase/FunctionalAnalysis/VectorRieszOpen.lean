/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.VectorRiesz

/-!
# Vector measures on an open set: fundamental lemma and Riesz representation of test fields

Let `E = EuclideanSpace ℝ (Fin d)` and let `Ω ⊆ E` be open.

* `exists_contDiff_cutoff`: a compact subset of an open set has a `C^∞` cutoff, with compact
  support in the open set.
* `measure_eq_zero_of_test` (**fundamental lemma for vector measures**): a finite `E`-valued
  measure with no mass outside `Ω` that integrates every `C_c^∞(Ω)` function to `0` is `0`.
* `exists_contDiff_approx`: a continuous compactly supported map with support in `Ω` is a uniform
  limit of `C_c^∞(Ω)` maps with support in `Ω`.
* `vector_riesz_open` (**Riesz representation by test fields**): a bounded linear functional `Λ`
  on a space `T` of compactly supported bounded continuous fields with support in `Ω`, containing
  the `C_c^∞(Ω)` fields, is `f ↦ ∑ᵢ (∫ fᵢ dD)ᵢ` for a unique finite vector measure `D` without
  mass outside `Ω`, and the total variation of `D` is `‖Λ‖`.

The existence is the Hahn–Banach extension of `Λ` to all bounded continuous fields followed by
`vector_riesz_representation` and restriction to `Ω`; uniqueness is the fundamental lemma. The
argument for a scalar-valued derivative is the one of
`AnalysisBase.BoundedVariation.gradient_unique_mass`, which it generalizes.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

noncomputable section

/-- The Euclidean space `ℝ^d`. -/
local notation "𝔼 " d:max => EuclideanSpace ℝ (Fin d)

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency.types false

/-- A compact subset of an open set has a smooth cutoff supported in the open set. -/
theorem exists_contDiff_cutoff {d : ℕ} {K U : Set (𝔼 d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : 𝔼 d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ K, f x = 1) := by
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V, hVo, hKV, hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hWo).mem_nhdsSet.mpr (subset_inter hKU hKW))
  obtain ⟨f, hf, hfr, hfs, hfK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  refine ⟨f, hf, ?_, ?_, fun x => hfr (mem_range_self x), fun x hx => (hfK x).mp hx⟩
  · change IsCompact (closure (Function.support f))
    rw [hfs]
    exact hWc.of_isClosed_subset isClosed_closure
      (hVU.trans (inter_subset_right.trans subset_closure))
  · change closure (Function.support f) ⊆ U
    rw [hfs]
    exact hVU.trans inter_subset_left

private theorem measure_compact_eq_zero {d : ℕ} {Ω : Set (𝔼 d)}
    (hΩ : IsOpen Ω) (μ : VectorMeasure (𝔼 d) (𝔼 d))
    [IsFiniteMeasure μ.variation]
    (htest : ∀ φ : 𝔼 d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ᵛ x, φ x ∂•μ) = 0)
    {K : Set (𝔼 d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) : μ K = 0 := by
  by_contra hK0
  have he : ‖μ K‖ₑ ≠ 0 := enorm_ne_zero.mpr hK0
  obtain ⟨U, hKU, hU, _, hsmall⟩ := hK.measurableSet.exists_isOpen_sdiff_lt
    (measure_ne_top μ.variation K) he
  obtain ⟨f, hf, hfc, hfs, hfb, hfK⟩ :=
    exists_contDiff_cutoff hK (hΩ.inter hU) (subset_inter hKΩ hKU)
  have hfi : μ.Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hKi : μ.Integrable (K.indicator fun _ => (1 : ℝ)) :=
    (integrable_const 1).indicator hK.measurableSet
  have hzero : (∫ᵛ x, f x ∂•μ) = 0 :=
    htest f hf hfc (hfs.trans inter_subset_left)
  have hbound : ∀ x, ‖f x - K.indicator (fun _ => (1 : ℝ)) x‖ₑ ≤
      (U \ K).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hxK : x ∈ K
    · simp [hxK, hfK x hxK]
    by_cases hxU : x ∈ U
    · simp only [hxK, indicator_of_notMem, sub_zero, Set.mem_sdiff, hxU, not_false_eq_true,
        and_self, indicator_of_mem]
      rw [Real.enorm_eq_ofReal (hfb x).1]
      exact ENNReal.ofReal_le_one.mpr (hfb x).2
    · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hx => hxU (hfs hx).2
      simp [hxK, hxU, hf0]
  have hlt : ‖μ K‖ₑ < ‖μ K‖ₑ := calc
    ‖μ K‖ₑ = ‖∫ᵛ x, f x - K.indicator (fun _ => (1 : ℝ)) x ∂•μ‖ₑ := by
      rw [VectorMeasure.integral_fun_sub hfi hKi, hzero,
        VectorMeasure.integral_indicator_const _ hK.measurableSet]
      simp
    _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔼 d →L[ℝ] 𝔼 d)‖ₑ *
        ∫⁻ x, ‖f x - K.indicator (fun _ => (1 : ℝ)) x‖ₑ ∂μ.variation :=
      VectorMeasure.enorm_integral_le_lintegral_enorm
    _ ≤ 1 * ∫⁻ x, (U \ K).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ.variation :=
      mul_le_mul' ContinuousLinearMap.opENorm_lsmul_le (lintegral_mono hbound)
    _ = μ.variation (U \ K) := by
      rw [one_mul, lintegral_indicator (hU.measurableSet.diff hK.measurableSet)]
      simp
    _ < ‖μ K‖ₑ := hsmall
  exact lt_irrefl _ hlt

/-- **Fundamental lemma for vector measures.** A finite vector measure without mass outside the
open set `Ω`, which integrates every `C_c^∞(Ω)` function to `0`, is `0`. -/
theorem measure_eq_zero_of_test {d : ℕ} {Ω : Set (𝔼 d)}
    (hΩ : IsOpen Ω) (μ : VectorMeasure (𝔼 d) (𝔼 d))
    [IsFiniteMeasure μ.variation] (hsupp : μ.variation Ωᶜ = 0)
    (htest : ∀ φ : 𝔼 d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ᵛ x, φ x ∂•μ) = 0) : μ = 0 := by
  have hinside : ∀ A : Set (𝔼 d), MeasurableSet A → A ⊆ Ω → μ A = 0 := by
    intro A hA hAΩ
    by_contra hA0
    have he : ‖μ A‖ₑ ≠ 0 := enorm_ne_zero.mpr hA0
    obtain ⟨K, hKA, hK, hsmall⟩ := hA.exists_isCompact_sdiff_lt
      (measure_ne_top μ.variation A) he
    have hzero : μ K = 0 := measure_compact_eq_zero hΩ μ htest hK (hKA.trans hAΩ)
    have hdiff : μ (A \ K) = μ A := by
      rw [VectorMeasure.of_sdiff hK.measurableSet hA hKA, hzero, sub_zero]
    have hlt : ‖μ A‖ₑ < ‖μ A‖ₑ := calc
      ‖μ A‖ₑ = ‖μ (A \ K)‖ₑ := by rw [hdiff]
      _ ≤ μ.variation (A \ K) := VectorMeasure.enorm_measure_le_variation _ _
      _ < ‖μ A‖ₑ := hsmall
    exact lt_irrefl _ hlt
  ext A hA : 1
  have houtside : μ (A \ Ω) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hΩ.measurableSet.compl).mp hsupp
      (A \ Ω) (sdiff_subset_compl A Ω) (hA.diff hΩ.measurableSet)
  have hsplit : A = (A ∩ Ω) ∪ (A \ Ω) := by simp
  change μ A = 0
  calc
    μ A = μ (A ∩ Ω) + μ (A \ Ω) := by
      conv_lhs => rw [hsplit]
      exact VectorMeasure.of_union (v := μ) disjoint_inf_sdiff
        (hA.inter hΩ.measurableSet) (hA.diff hΩ.measurableSet)
    _ = 0 := by
      rw [hinside _ (hA.inter hΩ.measurableSet) inter_subset_right, houtside, add_zero]

/-- A continuous map with compact support in the open set `Ω` is a uniform limit of smooth
maps with compact support in `Ω`. -/
theorem exists_contDiff_approx {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω) {Φ : 𝔼 d → F} (hc : Continuous Φ)
    (hk : HasCompactSupport Φ) (hs : tsupport Φ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : 𝔼 d → F, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ Ω ∧
      ∀ x, ‖Ψ x - Φ x‖ ≤ ε := by
  have huc : UniformContinuous Φ :=
    hc.uniformContinuous_of_tendsto_cocompact hk.is_zero_at_infty
  obtain ⟨g, hg, hgd⟩ := huc.exists_contDiff_dist_le hε
  obtain ⟨χ, hχ, hχc, hχs, hχb, hχ1⟩ := exists_contDiff_cutoff hk.isCompact hΩ hs
  refine ⟨fun x => χ x • g x, hχ.smul hg, hχc.smul_right, ?_, fun x => ?_⟩
  · exact (tsupport_smul_subset_left χ g).trans hχs
  have hΦ : Φ x = χ x • Φ x := by
    by_cases hx : x ∈ tsupport Φ
    · rw [hχ1 x hx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  calc ‖χ x • g x - Φ x‖ = ‖χ x • (g x - Φ x)‖ := by
        conv_lhs => rw [hΦ]
        rw [smul_sub]
    _ ≤ ‖g x - Φ x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχb x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχb x).2
    _ ≤ ε := le_of_lt (by simpa [dist_eq_norm] using hgd x)

/-! ### The pairing of a vector measure with a continuous field -/

/-- The coordinatewise pairing of a finite vector measure with a compactly supported continuous
field is the integral against the inner product. -/
theorem sum_coord_integral_eq {d : ℕ} (μ : VectorMeasure (𝔼 d) (𝔼 d))
    [IsFiniteMeasure μ.variation] {f : 𝔼 d → 𝔼 d} (hc : Continuous f)
    (hk : HasCompactSupport f) :
    ∑ i, (∫ᵛ x, f x i ∂•μ) i = ∫ᵛ x, f x ∂[innerSL ℝ; μ] := by
  classical
  let ψ : Fin d → 𝔼 d → ℝ := fun i x => f x i
  have hφ : μ.Integrable f := hc.integrable_of_hasCompactSupport hk
  have hψi (i : Fin d) : μ.Integrable (ψ i) :=
    ((EuclideanSpace.proj i : 𝔼 d →L[ℝ] ℝ).continuous.comp hc).integrable_of_hasCompactSupport
      (hk.comp_left (g := fun v : 𝔼 d => v i) rfl)
  let P : Fin d → 𝔼 d →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let B : Fin d → 𝔼 d →L[ℝ] 𝔼 d →L[ℝ] ℝ := fun i =>
    ((ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) ℝ (P i)) ∘L
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔼 d →L[ℝ] 𝔼 d)) ∘L P i
  have hB : ∑ i, B i = (innerSL ℝ : 𝔼 d →L[ℝ] 𝔼 d →L[ℝ] ℝ) := by
    ext x y
    simp only [sum_apply]
    change ∑ i, B i x y = inner ℝ x y
    simp [B, P, PiLp.inner_apply, mul_comm]
  have hcoord (i : Fin d) :
      (∫ᵛ x, ψ i x ∂•μ) i = (∫ᵛ x, f x ∂[B i; μ]) := by
    change (P i) (∫ᵛ x, ψ i x ∂•μ) = _
    calc
      (P i) (∫ᵛ x, ψ i x ∂•μ) =
          ∫ᵛ x, ψ i x ∂[
            (ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) ℝ (P i)) ∘L
              (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔼 d →L[ℝ] 𝔼 d); μ] :=
        VectorMeasure.continuousLinearMap_apply_integral
          (μ := μ) (f := ψ i)
          (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔼 d →L[ℝ] 𝔼 d))
          (C := P i) (hψi i)
      _ = ∫ᵛ x, f x ∂[B i; μ] :=
        VectorMeasure.integral_continuousLinearMap_comp
          (μ := μ) (f := f) (C := P i)
          (B := (ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) ℝ (P i)) ∘L
            (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔼 d →L[ℝ] 𝔼 d)) hφ
  calc
    ∑ i, (∫ᵛ x, f x i ∂•μ) i = ∑ i, (∫ᵛ x, f x ∂[B i; μ]) :=
      Finset.sum_congr rfl fun i _ => hcoord i
    _ = ∫ᵛ x, f x ∂[innerSL ℝ; μ] := by
      rw [← hB, VectorMeasure.integral_finsetSum_cbm hφ]

/-- A vector measure is bounded on continuous fields by the sup norm times the mass. -/
theorem abs_sum_coord_integral_le {d : ℕ} (μ : VectorMeasure (𝔼 d) (𝔼 d))
    [IsFiniteMeasure μ.variation] {f : 𝔼 d → 𝔼 d} (hc : Continuous f)
    (hk : HasCompactSupport f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    |∑ i, (∫ᵛ x, f x i ∂•μ) i| ≤ C * (μ.variation univ).toReal := by
  rw [sum_coord_integral_eq μ hc hk, ← Real.norm_eq_abs]
  have hb : ∀ᵐ x ∂μ.variation, ‖f x‖ ≤ C := Filter.Eventually.of_forall hC
  have := VectorMeasure.norm_integral_le_of_norm_le_const
    (B := (innerSL ℝ : 𝔼 d →L[ℝ] 𝔼 d →L[ℝ] ℝ)) (f := f) hb
  refine this.trans ?_
  have h1 : ‖(innerSL ℝ : 𝔼 d →L[ℝ] 𝔼 d →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
  have hC0 : 0 ≤ C := by
    by_cases hd : Nonempty (𝔼 d)
    · obtain ⟨x⟩ := hd
      exact (norm_nonneg _).trans (hC x)
    · exact absurd ⟨0⟩ hd
  calc C * ‖(innerSL ℝ : 𝔼 d →L[ℝ] 𝔼 d →L[ℝ] ℝ)‖ * μ.variation.real univ
      ≤ C * 1 * μ.variation.real univ := by gcongr
    _ = C * (μ.variation univ).toReal := by simp [Measure.real]

/-! ### Riesz representation by test fields -/

/-- The bounded continuous function of a compactly supported continuous scalar function. -/
private def scalarBCF {d : ℕ} {Φ : 𝔼 d → ℝ} (c : Continuous Φ) (k : HasCompactSupport Φ) :
    𝔼 d →ᵇ ℝ :=
  (⟨⟨Φ, c⟩, k⟩ : C_c(𝔼 d, ℝ)).toBoundedContinuousFunction

/-- The bounded continuous field `x ↦ Φ x • eᵢ` of a compactly supported continuous `Φ`. -/
private def fieldBCF {d : ℕ} {Φ : 𝔼 d → ℝ} (c : Continuous Φ) (k : HasCompactSupport Φ)
    (i : Fin d) : 𝔼 d →ᵇ 𝔼 d :=
  (⟨⟨fun x => Φ x • EuclideanSpace.single i (1 : ℝ), c.smul continuous_const⟩,
    k.smul_right⟩ : C_c(𝔼 d, 𝔼 d)).toBoundedContinuousFunction

private theorem fieldBCF_apply {d : ℕ} {Φ : 𝔼 d → ℝ} (c : Continuous Φ)
    (k : HasCompactSupport Φ) (i : Fin d) (x : 𝔼 d) :
    fieldBCF c k i x = Φ x • EuclideanSpace.single i (1 : ℝ) := rfl

/-- The coordinate fields of a bounded continuous field with compact support. -/
private theorem sum_fieldBCF {d : ℕ} (f : 𝔼 d →ᵇ 𝔼 d) (hk : HasCompactSupport f) :
    f = ∑ i, fieldBCF
      ((EuclideanSpace.proj i : 𝔼 d →L[ℝ] ℝ).continuous.comp f.continuous)
      (hk.comp_left (g := fun v : 𝔼 d => v i) rfl) i := by
  ext x j
  simp [fieldBCF_apply, Pi.single_apply, mul_ite]

/-- The coordinate sum of the field `φ • eᵢ` is the `i`th coordinate of the integral of `φ`. -/
private theorem sum_coord_single {d : ℕ} (μ : VectorMeasure (𝔼 d) (𝔼 d)) (φ : 𝔼 d → ℝ)
    (i : Fin d) :
    ∑ j, (∫ᵛ x, (φ x • EuclideanSpace.single i (1 : ℝ)) j ∂•μ) j = (∫ᵛ x, φ x ∂•μ) i := by
  classical
  have h1 : ∀ x, (φ x • EuclideanSpace.single i (1 : ℝ)) i = φ x := fun x => by simp
  have h0 : ∀ j, j ≠ i → ∀ x, (φ x • EuclideanSpace.single i (1 : ℝ)) j = 0 := fun j hj x => by
    simp [hj]
  rw [Finset.sum_eq_single i]
  · simp only [h1]
  · intro j _ hj
    simp only [h0 j hj]
    simp
  · simp

/-- **Riesz representation by test fields.** Let `Ω ⊆ ℝ^d` be open and let `T` be a space of
bounded continuous fields with compact support in `Ω` that contains every `C_c^∞(Ω)` field. A
bounded linear functional `Λ` on `T` for the sup norm is `f ↦ ∑ᵢ (∫ fᵢ dD)ᵢ` for a vector measure
`D` of total variation `‖Λ‖` and without mass outside `Ω`, and `D` is the only finite vector
measure without mass outside `Ω` with this property. -/
theorem vector_riesz_open {d : ℕ} {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω)
    (T : Submodule ℝ (𝔼 d →ᵇ 𝔼 d))
    (hTΩ : ∀ f ∈ T, HasCompactSupport (f : 𝔼 d → 𝔼 d) ∧ tsupport (f : 𝔼 d → 𝔼 d) ⊆ Ω)
    (hT : ∀ g : 𝔼 d →ᵇ 𝔼 d, ContDiff ℝ ∞ (g : 𝔼 d → 𝔼 d) → HasCompactSupport (g : 𝔼 d → 𝔼 d) →
      tsupport (g : 𝔼 d → 𝔼 d) ⊆ Ω → g ∈ T)
    (Λ : T →L[ℝ] ℝ) :
    ∃ D : VectorMeasure (𝔼 d) (𝔼 d),
      D.variation univ = ENNReal.ofReal ‖Λ‖ ∧ D.variation Ωᶜ = 0 ∧
      (∀ f : T, Λ f = ∑ i, (∫ᵛ x, (f : 𝔼 d →ᵇ 𝔼 d) x i ∂•D) i) ∧
      ∀ D' : VectorMeasure (𝔼 d) (𝔼 d), D'.variation univ < ⊤ → D'.variation Ωᶜ = 0 →
        (∀ f : T, Λ f = ∑ i, (∫ᵛ x, (f : 𝔼 d →ᵇ 𝔼 d) x i ∂•D') i) → D' = D := by
  classical
  obtain ⟨L, hLΛ, hLn⟩ := exists_extension_norm_eq T Λ
  obtain ⟨D₀, hD₀, hrep⟩ := vector_riesz_representation L (norm_nonneg Λ) hLn.le
  have : IsFiniteMeasure D₀.variation := ⟨hD₀.trans_lt ENNReal.ofReal_lt_top⟩
  let D := D₀.restrict Ω
  have hDvar : D.variation = D₀.variation.restrict Ω :=
    VectorMeasure.variation_restrict hΩ.measurableSet
  have hmass : D.variation univ ≤ D₀.variation univ := by
    rw [hDvar, Measure.restrict_apply_univ]
    exact measure_mono (subset_univ Ω)
  have hle : D.variation univ ≤ ENNReal.ofReal ‖Λ‖ := hmass.trans hD₀
  have : IsFiniteMeasure D.variation := ⟨hle.trans_lt ENNReal.ofReal_lt_top⟩
  have hsuppD : D.variation Ωᶜ = 0 := by
    rw [hDvar, Measure.restrict_apply hΩ.measurableSet.compl]
    simp
  have hcoord : ∀ f : T, Λ f = ∑ i, (∫ᵛ x, (f : 𝔼 d →ᵇ 𝔼 d) x i ∂•D) i := by
    intro f
    obtain ⟨hk, hs⟩ := hTΩ f f.2
    set g : 𝔼 d →ᵇ 𝔼 d := (f : 𝔼 d →ᵇ 𝔼 d) with hg
    have hci : ∀ i : Fin d, Continuous fun x => g x i := fun i =>
      (EuclideanSpace.proj i : 𝔼 d →L[ℝ] ℝ).continuous.comp g.continuous
    have hki : ∀ i : Fin d, HasCompactSupport fun x => g x i := fun i =>
      hk.comp_left (g := fun v : 𝔼 d => v i) rfl
    have hres : ∀ i : Fin d, (∫ᵛ x, g x i ∂•D) = ∫ᵛ x, g x i ∂•D₀ := fun i =>
      VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hΩ.measurableSet
        (fun x hx => by
          have : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
          simp [this])
    have hri : ∀ i : Fin d, (∫ᵛ x, g x i ∂•D₀) i =
        L (fieldBCF (hci i) (hki i) i) := fun i =>
      hrep (scalarBCF (hci i) (hki i)) (fieldBCF (hci i) (hki i) i) i
        ((hki i).smul_right) (fun x => rfl)
    calc Λ f = L g := (hLΛ f).symm
      _ = L (∑ i, fieldBCF (hci i) (hki i) i) := by
        congr 1
        exact sum_fieldBCF g hk
      _ = ∑ i, L (fieldBCF (hci i) (hki i) i) := map_sum _ _ _
      _ = ∑ i, (∫ᵛ x, g x i ∂•D₀) i := Finset.sum_congr rfl fun i _ => (hri i).symm
      _ = ∑ i, (∫ᵛ x, g x i ∂•D) i := by simp_rw [hres]
  have hge : ‖Λ‖ ≤ (D.variation univ).toReal := by
    refine Λ.opNorm_le_bound ENNReal.toReal_nonneg fun f => ?_
    obtain ⟨hk, -⟩ := hTΩ f f.2
    rw [Real.norm_eq_abs, hcoord f, mul_comm]
    exact abs_sum_coord_integral_le D (f : 𝔼 d →ᵇ 𝔼 d).continuous hk
      (C := ‖f‖) (fun x => (f : 𝔼 d →ᵇ 𝔼 d).norm_coe_le_norm x)
  have heq : D.variation univ = ENNReal.ofReal ‖Λ‖ := by
    refine le_antisymm hle ?_
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)]
    exact ENNReal.ofReal_le_ofReal hge
  refine ⟨D, heq, hsuppD, hcoord, ?_⟩
  intro D' hfin hsupp' hrep'
  have : IsFiniteMeasure D'.variation := ⟨hfin⟩
  have : IsFiniteMeasure (D' - D).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hsub : (D' - D).variation Ωᶜ = 0 := by
    apply le_antisymm _ zero_le
    calc (D' - D).variation Ωᶜ ≤ (D'.variation + D.variation) Ωᶜ :=
          VectorMeasure.variation_sub_le Ωᶜ
      _ = 0 := by simp [hsupp', hsuppD]
  apply sub_eq_zero.mp
  apply measure_eq_zero_of_test hΩ (D' - D) hsub
  intro φ hφ hφk hφs
  have hiD' : D'.Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφk
  have hiD : D.Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφk
  rw [VectorMeasure.integral_sub_vectorMeasure hiD' hiD]
  apply sub_eq_zero.mpr
  ext i
  have hfld : fieldBCF hφ.continuous hφk i ∈ T :=
    hT _ (hφ.smul contDiff_const) hφk.smul_right
      ((tsupport_smul_subset_left φ (fun _ => EuclideanSpace.single i (1 : ℝ))).trans hφs)
  have e1 : Λ ⟨_, hfld⟩ = (∫ᵛ x, φ x ∂•D') i :=
    (hrep' ⟨_, hfld⟩).trans (sum_coord_single D' φ i)
  have e2 : Λ ⟨_, hfld⟩ = (∫ᵛ x, φ x ∂•D) i :=
    (hcoord ⟨_, hfld⟩).trans (sum_coord_single D φ i)
  exact e1.symm.trans e2

end

end AnalysisBase.FunctionalAnalysis
