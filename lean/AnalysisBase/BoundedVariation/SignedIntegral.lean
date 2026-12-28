/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Integrals against signed measures through the Jordan decomposition

The pairing of a real function `ζ` with a finite signed measure `μ` is written in this library as
the difference of the Bochner integrals of `ζ` against the two parts of the Jordan decomposition
of `μ`. This module names that pairing, `jordanIntegral`, and collects the facts about it that
the modules on bounded variation and the paper packages use.

Mathlib has the integral `∫ᵛ z, ζ z ∂•μ` against a vector measure, with its additivity in the
measure, `VectorMeasure.integral_toSignedMeasure` and `Measure.variation_withDensityᵥ`, but no
statement relating it to the Jordan decomposition, and none for the integral against
`withDensityᵥ`. Those are proved here from Mathlib's lemmas.

## Main declarations

* `jordanIntegral`: the pairing `∫ ζ ∂μ⁺ - ∫ ζ ∂μ⁻`.
* `integrable_jordan_iff`: `ζ` is integrable against `μ`, that is, against its total variation,
  if and only if it is integrable against both Jordan parts.
* `integral_eq_jordanIntegral`: the vector-measure integral of an integrable `ζ` is
  `jordanIntegral μ ζ`.
* `jordanIntegral_add`, `jordanIntegral_neg`, `jordanIntegral_map_equiv`: the pairing is additive
  and odd in the measure, and changes variables under a measurable equivalence.
* `jordan_compl_eq_zero`, `ae_mem_jordan`, `jordanIntegral_congr`: a signed measure that vanishes
  on every measurable set disjoint from `Ω` has Jordan parts carried by `Ω`, and its pairing only
  sees the values on `Ω`.
* `abs_jordanIntegral_le_variation_of_support`: a bound of the pairing by the total variation.
* `integrable_jordan_of_continuousOn_rect`: on the plane, a function continuous on a closed
  rectangle is integrable against a signed measure carried by the open rectangle.
* `integral_withDensityᵥ_eq_integral_mul`, `jordanIntegral_withDensityᵥ`: the pairing of a
  bounded function `f` with the signed measure `g dρ` is `∫ f g dρ`. For a density on a set `Ω`,
  take `ρ = volume.restrict Ω`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-! ### The pairing and the vector-measure integral -/

/-- The pairing of a real function `ζ` with a signed measure `μ`: the integral of `ζ` against the
positive part of the Jordan decomposition of `μ`, minus its integral against the negative part.
As for the Bochner integral, a part against which `ζ` isn't integrable contributes `0`. -/
def jordanIntegral {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (ζ : α → ℝ) : ℝ :=
  (∫ z, ζ z ∂μ.toJordanDecomposition.posPart) - ∫ z, ζ z ∂μ.toJordanDecomposition.negPart

/-- The total variation of a signed measure is a finite measure. -/
theorem isFiniteMeasure_variation_signed {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) : IsFiniteMeasure μ.variation := by
  rw [← μ.totalVariation_eq_variation]
  infer_instance

/-- A real function is integrable against a signed measure, that is, against its total variation,
if and only if it is integrable against both parts of its Jordan decomposition. -/
theorem integrable_jordan_iff {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (ζ : α → ℝ) :
    μ.Integrable ζ ↔
      Integrable ζ μ.toJordanDecomposition.posPart ∧
      Integrable ζ μ.toJordanDecomposition.negPart := by
  rw [VectorMeasure.Integrable, ← μ.totalVariation_eq_variation,
    SignedMeasure.totalVariation, integrable_add_measure]

private theorem lsmul_flip_eq :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
  ext
  simp

/-- The vector-measure integral of a real function against a finite measure, seen as a signed
measure, is its Bochner integral. This is `VectorMeasure.integral_toSignedMeasure` for the pairing
`∂•`, which is the one this library uses. -/
private theorem integral_smul_toSignedMeasure {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] (ζ : α → ℝ) :
    (∫ᵛ z, ζ z ∂•m.toSignedMeasure) = ∫ z, ζ z ∂m := by
  rw [← lsmul_flip_eq]
  change (∫ᵛ z, ζ z ∂<•m.toSignedMeasure) = _
  rw [VectorMeasure.integral_toSignedMeasure]

/-- The vector-measure integral of a real function `ζ` against a signed measure `μ` is the
difference of its integrals against the two Jordan parts of `μ`, when `ζ` is integrable against
`μ`. -/
theorem integral_eq_jordanIntegral {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) {ζ : α → ℝ} (hζ : μ.Integrable ζ) :
    (∫ᵛ z, ζ z ∂•μ) = jordanIntegral μ ζ := by
  let j := μ.toJordanDecomposition
  obtain ⟨hp, hn⟩ := (integrable_jordan_iff μ ζ).mp hζ
  have hp' : j.posPart.toSignedMeasure.Integrable ζ := by
    rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  have hn' : j.negPart.toSignedMeasure.Integrable ζ := by
    rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  have hμ : μ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
    μ.toSignedMeasure_toJordanDecomposition.symm
  conv_lhs => rw [hμ]
  rw [VectorMeasure.integral_sub_vectorMeasure hp' hn', integral_smul_toSignedMeasure,
    integral_smul_toSignedMeasure]
  rfl

/-- The pairing with a signed measure is additive in the measure. -/
theorem jordanIntegral_add {α : Type*} [MeasurableSpace α] {μ ν : SignedMeasure α} {ζ : α → ℝ}
    (hμ : μ.Integrable ζ) (hν : ν.Integrable ζ) :
    jordanIntegral (μ + ν) ζ = jordanIntegral μ ζ + jordanIntegral ν ζ := by
  rw [← integral_eq_jordanIntegral (μ + ν) (hμ.add_vectorMeasure hν),
    VectorMeasure.integral_add_vectorMeasure hμ hν, integral_eq_jordanIntegral μ hμ,
    integral_eq_jordanIntegral ν hν]

/-- The pairing with the opposite signed measure is the opposite pairing. -/
theorem jordanIntegral_neg {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) {ζ : α → ℝ}
    (h1 : (-μ).Integrable ζ) (h2 : μ.Integrable ζ) :
    jordanIntegral (-μ) ζ = -jordanIntegral μ ζ := by
  rw [← integral_eq_jordanIntegral (-μ) h1, ← integral_eq_jordanIntegral μ h2,
    VectorMeasure.integral_neg_vectorMeasure]

/-- Change of variables in the pairing: the pairing of `ζ` with the image of `μ` under a
measurable equivalence `e` is the pairing of `ζ ∘ e` with `μ`. -/
theorem jordanIntegral_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : SignedMeasure α) (e : α ≃ᵐ β) {ζ : β → ℝ}
    (h1 : (μ.map e).Integrable ζ) (h2 : μ.Integrable (ζ ∘ e)) :
    jordanIntegral (μ.map e) ζ = jordanIntegral μ (ζ ∘ e) := by
  rw [← integral_eq_jordanIntegral (μ.map e) h1, ← integral_eq_jordanIntegral μ h2,
    VectorMeasure.integral_map_equiv]
  rfl

/-! ### Signed measures carried by a set -/

/-- A signed measure that vanishes on every measurable set disjoint from `Ω` has total variation
zero off `Ω`. -/
theorem variation_compl_eq_zero {α : Type*} [MeasurableSpace α] {Ω : Set α}
    (hΩ : MeasurableSet Ω) {μ : SignedMeasure α}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A Ω → μ A = 0) :
    μ.variation Ωᶜ = 0 := by
  rw [VectorMeasure.variation_apply_eq_zero hΩ.compl]
  intro B hBsub hBm
  exact hdisj B hBm (disjoint_compl_left.mono_left hBsub)

/-- A signed measure that vanishes on every measurable set disjoint from `Ω` has both Jordan
parts zero off `Ω`. -/
theorem jordan_compl_eq_zero {α : Type*} [MeasurableSpace α] {Ω : Set α}
    (hΩ : MeasurableSet Ω) {μ : SignedMeasure α}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A Ω → μ A = 0) :
    μ.toJordanDecomposition.posPart Ωᶜ = 0 ∧ μ.toJordanDecomposition.negPart Ωᶜ = 0 := by
  have hv : μ.totalVariation Ωᶜ = 0 := by
    rw [μ.totalVariation_eq_variation]
    exact variation_compl_eq_zero hΩ hdisj
  rw [SignedMeasure.totalVariation, Measure.add_apply] at hv
  exact add_eq_zero.mp hv

/-- A signed measure that vanishes on every measurable set disjoint from `Ω` has both Jordan
parts carried by `Ω`: almost every point, for either part, is in `Ω`. -/
theorem ae_mem_jordan {α : Type*} [MeasurableSpace α] {Ω : Set α}
    (hΩ : MeasurableSet Ω) {μ : SignedMeasure α}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A Ω → μ A = 0) :
    (∀ᵐ z ∂μ.toJordanDecomposition.posPart, z ∈ Ω) ∧
    (∀ᵐ z ∂μ.toJordanDecomposition.negPart, z ∈ Ω) := by
  obtain ⟨hp, hn⟩ := jordan_compl_eq_zero hΩ hdisj
  exact ⟨ae_iff.mpr hp, ae_iff.mpr hn⟩

/-- The pairing with a signed measure carried by `Ω` only sees the values on `Ω`. -/
theorem jordanIntegral_congr {α : Type*} [MeasurableSpace α] {Ω : Set α}
    (hΩ : MeasurableSet Ω) {μ : SignedMeasure α}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A Ω → μ A = 0)
    {f g : α → ℝ} (h : EqOn f g Ω) : jordanIntegral μ f = jordanIntegral μ g := by
  obtain ⟨hpae, hnae⟩ := ae_mem_jordan hΩ hdisj
  have e1 : (∫ z, f z ∂μ.toJordanDecomposition.posPart) =
      ∫ z, g z ∂μ.toJordanDecomposition.posPart :=
    integral_congr_ae (by filter_upwards [hpae] with z hz using h hz)
  have e2 : (∫ z, f z ∂μ.toJordanDecomposition.negPart) =
      ∫ z, g z ∂μ.toJordanDecomposition.negPart :=
    integral_congr_ae (by filter_upwards [hnae] with z hz using h hz)
  unfold jordanIntegral
  rw [e1, e2]

/-- A bound of the pairing by the total variation: if `μ` is carried by `Ω` and `|ζ| ≤ C` on
`Ω ∩ S` while `ζ = 0` on `Ω \ S`, then `|jordanIntegral μ ζ| ≤ C |μ|(S)`. -/
theorem abs_jordanIntegral_le_variation_of_support {α : Type*} [MeasurableSpace α]
    {Ω S : Set α} (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    {μ : SignedMeasure α}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A Ω → μ A = 0)
    {ζ : α → ℝ} (hζp : Integrable ζ μ.toJordanDecomposition.posPart)
    (hζn : Integrable ζ μ.toJordanDecomposition.negPart)
    {C : ℝ} (hbound : ∀ z ∈ Ω, |ζ z| ≤ S.indicator (fun _ => C) z) :
    |jordanIntegral μ ζ| ≤ C * μ.variation.real S := by
  let := isFiniteMeasure_variation_signed μ
  obtain ⟨hpae, hnae⟩ := ae_mem_jordan hΩ hdisj
  have part_le : ∀ (ν : Measure α), IsFiniteMeasure ν → Integrable ζ ν →
      (∀ᵐ z ∂ν, z ∈ Ω) → |∫ z, ζ z ∂ν| ≤ C * ν.real S := by
    intro ν _ hζν hae
    calc
      |∫ z, ζ z ∂ν| ≤ ∫ z, |ζ z| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ z, S.indicator (fun _ => C) z ∂ν :=
        integral_mono_ae hζν.abs ((integrable_const C).indicator hS)
          (hae.mono fun z hz => hbound z hz)
      _ = C * ν.real S := by
        rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
  have hp_le := part_le _ inferInstance hζp hpae
  have hn_le := part_le _ inferInstance hζn hnae
  have hsum : μ.toJordanDecomposition.posPart.real S +
      μ.toJordanDecomposition.negPart.real S = μ.variation.real S := by
    rw [← μ.totalVariation_eq_variation, SignedMeasure.totalVariation]
    simp only [Measure.real, Measure.add_apply]
    exact (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)).symm
  calc
    |jordanIntegral μ ζ|
        ≤ |∫ z, ζ z ∂μ.toJordanDecomposition.posPart| +
          |∫ z, ζ z ∂μ.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ C * μ.toJordanDecomposition.posPart.real S +
        C * μ.toJordanDecomposition.negPart.real S := add_le_add hp_le hn_le
    _ = C * (μ.toJordanDecomposition.posPart.real S +
        μ.toJordanDecomposition.negPart.real S) := by ring
    _ = C * μ.variation.real S := by rw [hsum]

/-! ### Signed measures carried by an open planar rectangle -/

/-- A function continuous on `Icc a b ×ˢ Icc c d` is integrable with respect to both Jordan parts
of a signed measure vanishing outside `Ioo a b ×ˢ Ioo c d`. -/
theorem integrable_jordan_of_continuousOn_rect {a b c d : ℝ}
    {μ : SignedMeasure (ℝ × ℝ)}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ A = 0)
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b ×ˢ Icc c d)) :
    Integrable φ μ.toJordanDecomposition.posPart ∧
      Integrable φ μ.toJordanDecomposition.negPart := by
  have hΩ_meas : MeasurableSet (Ioo a b ×ˢ Ioo c d) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  obtain ⟨hpae, hnae⟩ := ae_mem_jordan hΩ_meas hdisj
  have hK_cpt : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn hφ
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have aux : ∀ (ν : Measure (ℝ × ℝ)), IsFiniteMeasure ν →
      (∀ᵐ z ∂ν, z ∈ Ioo a b ×ˢ Ioo c d) → Integrable φ ν := by
    intro ν _ hae
    have hmeas : AEStronglyMeasurable φ ν := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact (hφ.mono hsub).aestronglyMeasurable hΩ_meas
    exact Integrable.of_bound hmeas C (hae.mono fun z hz => hC z (hsub hz))
  exact ⟨aux _ inferInstance hpae, aux _ inferInstance hnae⟩

/-- A function continuous on `Icc a b ×ˢ Icc c d` is integrable against a signed measure
vanishing outside `Ioo a b ×ˢ Ioo c d`. -/
theorem integrable_signed_of_continuousOn_rect {a b c d : ℝ}
    {μ : SignedMeasure (ℝ × ℝ)}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ A = 0)
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b ×ˢ Icc c d)) :
    μ.Integrable φ :=
  (integrable_jordan_iff μ φ).mpr (integrable_jordan_of_continuousOn_rect hdisj hφ)

/-- A continuous function is integrable with respect to both Jordan parts of a signed measure
vanishing outside `Ioo a b ×ˢ Ioo c d`. -/
theorem integrable_jordan_of_continuous_rect {a b c d : ℝ}
    {μ : SignedMeasure (ℝ × ℝ)}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ A = 0)
    {ζ : ℝ × ℝ → ℝ} (hζ : Continuous ζ) :
    Integrable ζ μ.toJordanDecomposition.posPart ∧
      Integrable ζ μ.toJordanDecomposition.negPart :=
  integrable_jordan_of_continuousOn_rect hdisj hζ.continuousOn

/-! ### Signed measures with a density -/

/-- Integration of a bounded function `f` against the signed measure `g dρ`: `f` is integrable
against it, and its integral is `∫ f g dρ`. For the signed measure `g dz` on a set `Ω`, take
`ρ = volume.restrict Ω`, so that `hg` is `IntegrableOn g Ω volume` and the right-hand side is
`∫ z in Ω, f z * g z`. -/
theorem integral_withDensityᵥ_eq_integral_mul {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {g f : α → ℝ} (hg : Integrable g ρ) (hf : AEStronglyMeasurable f ρ) {C : ℝ}
    (hC : ∀ᵐ z ∂ρ, ‖f z‖ ≤ C) :
    (ρ.withDensityᵥ g).Integrable f ∧
      (∫ᵛ z, f z ∂•(ρ.withDensityᵥ g)) = ∫ z, f z * g z ∂ρ := by
  let σ : SignedMeasure α := ρ.withDensityᵥ g
  let m_pos : Measure α := ρ.withDensity (fun z => ENNReal.ofReal (g z))
  let m_neg : Measure α := ρ.withDensity (fun z => ENNReal.ofReal (-g z))
  let : IsFiniteMeasure m_pos := isFiniteMeasure_withDensity_ofReal hg.2
  let : IsFiniteMeasure m_neg := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hσ_eq : σ = m_pos.toSignedMeasure - m_neg.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg
  have hmi : ∀ (m : Measure α) [IsFiniteMeasure m], m ≪ ρ →
      m.toSignedMeasure.Integrable f := by
    intro m _ hm
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound (AEStronglyMeasurable.mono_ac hm hf) C
      (Filter.Eventually.filter_mono hm.ae_le hC)
  have h_pos_i : m_pos.toSignedMeasure.Integrable f :=
    hmi m_pos (withDensity_absolutelyContinuous _ _)
  have h_neg_i : m_neg.toSignedMeasure.Integrable f :=
    hmi m_neg (withDensity_absolutelyContinuous _ _)
  have hσi : σ.Integrable f := by
    rw [hσ_eq]
    exact h_pos_i.sub_vectorMeasure h_neg_i
  refine ⟨hσi, ?_⟩
  change (∫ᵛ z, f z ∂•σ) = _
  conv_lhs => rw [hσ_eq]
  rw [VectorMeasure.integral_sub_vectorMeasure h_pos_i h_neg_i, integral_smul_toSignedMeasure,
    integral_smul_toSignedMeasure]
  have hm_pos : AEMeasurable (fun z => ENNReal.ofReal (g z)) ρ :=
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hm_neg : AEMeasurable (fun z => ENNReal.ofReal (-g z)) ρ :=
    hg.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm_pos
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f,
    integral_withDensity_eq_integral_toReal_smul₀ hm_neg
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  have h_toReal_ofReal (r : ℝ) : (ENNReal.ofReal r).toReal = max r 0 := by
    by_cases hr : 0 ≤ r
    · rw [ENNReal.toReal_ofReal hr, max_eq_left hr]
    · push Not at hr
      rw [ENNReal.ofReal_of_nonpos hr.le, ENNReal.toReal_zero, max_eq_right hr.le]
  have hp_int : Integrable (fun z => (ENNReal.ofReal (g z)).toReal • f z) ρ := by
    have heq : (fun z => (ENNReal.ofReal (g z)).toReal • f z) = fun z => max (g z) 0 * f z := by
      ext z; simp [h_toReal_ofReal]
    rw [heq]
    simpa [mul_comm] using (hg.pos_part).bdd_mul hf hC
  have hn_int : Integrable (fun z => (ENNReal.ofReal (-g z)).toReal • f z) ρ := by
    have heq : (fun z => (ENNReal.ofReal (-g z)).toReal • f z) =
        fun z => max (-g z) 0 * f z := by
      ext z; simp [h_toReal_ofReal]
    rw [heq]
    simpa [mul_comm] using (hg.neg.pos_part).bdd_mul hf hC
  rw [← integral_sub hp_int hn_int]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [smul_eq_mul]
  by_cases hgz : 0 ≤ g z
  · have hngz : -g z ≤ 0 := by linarith
    rw [ENNReal.toReal_ofReal hgz, ENNReal.ofReal_of_nonpos hngz, ENNReal.toReal_zero]
    ring
  · push Not at hgz
    have hngz : 0 ≤ -g z := by linarith
    rw [ENNReal.ofReal_of_nonpos hgz.le, ENNReal.toReal_zero, ENNReal.toReal_ofReal hngz]
    ring

/-- The pairing of a bounded function `f` with the signed measure `g dρ` is `∫ f g dρ`. For the
signed measure `g dz` on a set `Ω`, take `ρ = volume.restrict Ω`. -/
theorem jordanIntegral_withDensityᵥ {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {g f : α → ℝ} (hg : Integrable g ρ) (hf : AEStronglyMeasurable f ρ) {C : ℝ}
    (hC : ∀ᵐ z ∂ρ, ‖f z‖ ≤ C) :
    (ρ.withDensityᵥ g).Integrable f ∧
      jordanIntegral (ρ.withDensityᵥ g) f = ∫ z, f z * g z ∂ρ := by
  obtain ⟨hi, he⟩ := integral_withDensityᵥ_eq_integral_mul hg hf hC
  exact ⟨hi, by rw [← integral_eq_jordanIntegral _ hi, he]⟩

/-- The pairing of a function `f` continuous on `Icc a b ×ˢ Icc c d` with the signed measure
`g dz` on `Ioo a b ×ˢ Ioo c d` is the integral of `f g` over the open rectangle. -/
theorem jordanIntegral_withDensityᵥ_of_continuousOn_rect {a b c d : ℝ} {g f : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b ×ˢ Ioo c d) volume)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ((volume.restrict (Ioo a b ×ˢ Ioo c d)).withDensityᵥ g).Integrable f ∧
      jordanIntegral ((volume.restrict (Ioo a b ×ˢ Ioo c d)).withDensityᵥ g) f =
        ∫ z in Ioo a b ×ˢ Ioo c d, f z * g z := by
  have hΩ : MeasurableSet (Ioo a b ×ˢ Ioo c d) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact jordanIntegral_withDensityᵥ hg ((hf.mono hsub).aestronglyMeasurable hΩ)
    (ae_restrict_of_forall_mem hΩ fun z hz => hC z (hsub hz))

end

end AnalysisBase.BoundedVariation
