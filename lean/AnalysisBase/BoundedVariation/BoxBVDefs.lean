/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxCylinder

/-!
# Anisotropic bounded variation on the box cylinder: the definition

The class of the value function of the first-order mean-field game with Neumann conditions on the
box `Ω = ∏ (aᵢ, bᵢ)`, on the cylinder `Q_T = (0, T) × Ω ⊆ ℝ × (Fin N → ℝ)` (time first).

`HasBoxBV a b T u g τ u0 uEnd uLat` says that `u ∈ L¹(Q_T)` has

* the spatial weak gradient `g ∈ L¹(Q_T; ℝᴺ)`,
* the time derivative `τ`, a finite signed measure carried by the open cylinder,
* the initial and terminal traces `u0`, `uEnd ∈ L¹(Ω)`,
* the lateral trace `uLat ∈ L¹(dt ⊗ σ)`,

all tied to `u` by two Green identities against every `C¹` function `φ` of `ℝ × ℝᴺ`, none of
which has to vanish anywhere:

* `∫∫ u ∂ₜφ = -∫ φ dτ + ∫_Ω uEnd φ(T) - ∫_Ω u0 φ(0)`,
* `∫∫ (u ∂ᵢφ + gᵢ φ) = ∫ uLat φ d(dt ⊗ σ_{xᵢ = bᵢ}) - ∫ uLat φ d(dt ⊗ σ_{xᵢ = aᵢ})`.

This is the library form of the field-by-field draft `IsAnisoBV` of
`docs/drafts/GomesRicciardi2026/MainTheorems.lean`; see `docs/proposals/GR-BV-1.md` for the
dictionary. The only difference of form is that the integral of a test against `τ` is the Mathlib
integral against a vector measure, `∫ᵛ z, φ z ∂•τ`, in place of the difference of the integrals
against the two parts of the Jordan decomposition (`integral_signed_eq_jordan` says they agree).

* `HasBoxBV`: the definition.
* `HasBoxBV.variation_compl_eq_zero`, `HasBoxBV.integrable_test`: every continuous function is
  integrable against `τ`, so the pairing in `green_time` is never the junk value `0`.
* `HasBoxBV.integrable_u_mul_fderiv`: the terms of the two identities are integrable, so the
  identities are not vacuous.
* `HasBoxBV.of_contDiff`: a function of class `C¹` on `ℝ × ℝᴺ` satisfies the definition with its
  classical derivatives and traces, so the definition is neither empty nor contradictory.
* `HasBoxBV.time_weak`, `HasBoxBV.space_weak`: the interior (distributional) forms of the two
  identities, for tests with compact support in the open cylinder.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- **Anisotropic bounded variation on the box cylinder** (library form of the draft
`IsAnisoBV`). `g` is the spatial gradient, `τ` the time derivative (a finite signed measure
carried by the open cylinder), `u0` and `uEnd` the traces at `t = 0` and `t = T`, `uLat` the lateral
trace on `(0,T) × ∂Ω`; all are tied to `u` by the two Green identities against every `C¹`
function of `ℝ × (Fin N → ℝ)`. -/
structure HasBoxBV {N : ℕ} (a b : Fin N → ℝ) (T : ℝ) (u : ℝ × (Fin N → ℝ) → ℝ)
    (g : ℝ × (Fin N → ℝ) → Fin N → ℝ) (τ : SignedMeasure (ℝ × (Fin N → ℝ)))
    (u0 uEnd : (Fin N → ℝ) → ℝ) (uLat : ℝ × (Fin N → ℝ) → ℝ) : Prop where
  /-- `u ∈ L¹(Q_T)`. -/
  integrable_u : Integrable u (boxCylinderMeasure a b T)
  /-- The spatial gradient is in `L¹(Q_T)`, componentwise. -/
  integrable_g : ∀ i, Integrable (fun z => g z i) (boxCylinderMeasure a b T)
  /-- The time measure charges nothing outside the open cylinder. -/
  carried : ∀ A : Set (ℝ × (Fin N → ℝ)), MeasurableSet A → Disjoint A (boxCylinder a b T) →
    τ A = 0
  /-- The initial trace is in `L¹(Ω)`. -/
  integrable_u0 : Integrable u0 (boxMeasure a b)
  /-- The terminal trace is in `L¹(Ω)`. -/
  integrable_uEnd : Integrable uEnd (boxMeasure a b)
  /-- The lateral trace is in `L¹(dt ⊗ σ)`. -/
  integrable_uLat : Integrable uLat (boxLateralMeasure a b T)
  /-- The Green identity in time. -/
  green_time : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ →
    ∫ z, u z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T =
      -(∫ᵛ z, φ z ∂•τ) + (∫ x, uEnd x * φ (T, x) ∂boxMeasure a b)
        - ∫ x, u0 x * φ (0, x) ∂boxMeasure a b
  /-- The Green identity in space, coordinate by coordinate. -/
  green_space : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → ∀ i : Fin N,
    ∫ z, (u z * fderiv ℝ φ z (0, Pi.single i 1) + g z i * φ z) ∂boxCylinderMeasure a b T =
      (∫ z, uLat z * φ z ∂boxLateralFaceMeasure a b T i true)
        - ∫ z, uLat z * φ z ∂boxLateralFaceMeasure a b T i false

/-! ### Integrals against a signed measure -/

section Signed

/-- The total variation of a finite signed measure is a finite measure. -/
instance boxBV_isFiniteMeasure_variation {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) :
    IsFiniteMeasure σ.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance

/-- A signed measure that vanishes on every measurable subset of a measurable set has zero
variation there. -/
theorem boxBV_variation_eq_zero_of_forall {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    {S : Set X} (hS : MeasurableSet S)
    (h : ∀ A : Set X, MeasurableSet A → A ⊆ S → σ A = 0) : σ.variation S = 0 := by
  have hfin : σ.variation S ≠ ⊤ := measure_ne_top _ _
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hP1, -, hP3, hP4⟩ := VectorMeasure.exists_variation_le_add' σ hS
    (ENNReal.coe_pos.mpr hε) hfin
  have : ∑ p ∈ P, ‖σ p‖ₑ = 0 :=
    Finset.sum_eq_zero fun p hp => by simp [h p (hP3 p hp) (hP1 p hp)]
  simpa [this] using hP4

/-- **The vector-measure integral against a signed measure is the difference of the integrals
against its Jordan parts** (the form used by the draft `integralSigned`). -/
theorem integral_signed_eq_jordan {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    {φ : X → ℝ} (hφ : Integrable φ σ.variation) :
    ∫ᵛ x, φ x ∂•σ = (∫ x, φ x ∂σ.toJordanDecomposition.posPart) -
      ∫ x, φ x ∂σ.toJordanDecomposition.negPart := by
  have hσ : σ = σ.toJordanDecomposition.posPart.toSignedMeasure -
      σ.toJordanDecomposition.negPart.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition σ).symm
  have hvar : σ.variation = σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hp : Integrable φ σ.toJordanDecomposition.posPart :=
    hφ.mono_measure (by rw [hvar]; exact Measure.le_add_right le_rfl)
  have hn : Integrable φ σ.toJordanDecomposition.negPart :=
    hφ.mono_measure (by rw [hvar]; exact Measure.le_add_left le_rfl)
  have hp' : (σ.toJordanDecomposition.posPart.toSignedMeasure).Integrable φ := by
    change Integrable φ _
    rw [Measure.variation_toSignedMeasure]; exact hp
  have hn' : (σ.toJordanDecomposition.negPart.toSignedMeasure).Integrable φ := by
    change Integrable φ _
    rw [Measure.variation_toSignedMeasure]; exact hn
  conv_lhs => rw [hσ]
  rw [VectorMeasure.integral_sub_vectorMeasure hp' hn']
  have flip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    simp [mul_comm]
  have e1 : ∀ ν : Measure X, [IsFiniteMeasure ν] →
      ∫ᵛ x, φ x ∂•ν.toSignedMeasure = ∫ x, φ x ∂ν := fun ν _ => by
    rw [← flip]
    exact VectorMeasure.integral_toSignedMeasure
  rw [e1, e1]

/-- **Integral against a signed measure with density.** For a finite measure `μ`, `f ∈ L¹(μ)` and
a bounded measurable `φ`, `∫ᵛ φ ∂•(μ.withDensityᵥ f) = ∫ φ f dμ`. -/
theorem boxBV_integral_withDensityᵥ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f φ : X → ℝ} (hf : Integrable f μ) (hφ : AEStronglyMeasurable φ μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    ∫ᵛ x, φ x ∂•(μ.withDensityᵥ f) = ∫ x, φ x * f x ∂μ := by
  have hp := isFiniteMeasure_withDensity_ofReal (μ := μ) hf.2
  have hn := isFiniteMeasure_withDensity_ofReal (μ := μ) hf.neg.2
  set νp : Measure X := μ.withDensity fun x => ENNReal.ofReal (f x) with hνp
  set νn : Measure X := μ.withDensity fun x => ENNReal.ofReal (-f x) with hνn
  have hdecomp := withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf
  have hint_p : (νp.toSignedMeasure).Integrable φ := by
    change Integrable φ νp.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound (hφ.mono_ac (withDensity_absolutelyContinuous μ _)) C
      ((withDensity_absolutelyContinuous μ _).ae_le hC)
  have hint_n : (νn.toSignedMeasure).Integrable φ := by
    change Integrable φ νn.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound (hφ.mono_ac (withDensity_absolutelyContinuous μ _)) C
      ((withDensity_absolutelyContinuous μ _).ae_le hC)
  rw [hdecomp, VectorMeasure.integral_sub_vectorMeasure hint_p hint_n]
  have flip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    simp [mul_comm]
  have e1 : ∀ ν : Measure X, [IsFiniteMeasure ν] →
      ∫ᵛ x, φ x ∂•ν.toSignedMeasure = ∫ x, φ x ∂ν := fun ν _ => by
    rw [← flip]
    exact VectorMeasure.integral_toSignedMeasure
  rw [e1 νp, e1 νn]
  have hpm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    hf.1.aemeasurable.ennreal_ofReal
  have hnm : AEMeasurable (fun x => ENNReal.ofReal (-f x)) μ :=
    hf.1.neg.aemeasurable.ennreal_ofReal
  rw [hνp, hνn, integral_withDensity_eq_integral_toReal_smul₀ hpm
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hnm
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hbp : Integrable (fun x => (ENNReal.ofReal (f x)).toReal • φ x) μ := by
    have : Integrable (fun x => max (f x) 0) μ := hf.pos_part
    refine (this.mul_bdd hφ hC).congr ?_
    exact Filter.Eventually.of_forall fun x => by simp [ENNReal.toReal_ofReal', mul_comm]
  have hbn : Integrable (fun x => (ENNReal.ofReal (-f x)).toReal • φ x) μ := by
    have : Integrable (fun x => max (-f x) 0) μ := hf.neg_part
    refine (this.mul_bdd hφ hC).congr ?_
    exact Filter.Eventually.of_forall fun x => by simp [ENNReal.toReal_ofReal', mul_comm]
  rw [← integral_sub hbp hbn]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  have : max (f x) 0 - max (-f x) 0 = f x := by
    rcases le_total 0 (f x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  calc max (f x) 0 * φ x - max (-f x) 0 * φ x = (max (f x) 0 - max (-f x) 0) * φ x := by ring
    _ = φ x * f x := by rw [this]; ring

end Signed

/-! ### Continuous functions on the cylinder -/

section Continuous

variable {N : ℕ} (a b : Fin N → ℝ) (T : ℝ)

/-- The open cylinder lies in the closed cylinder. -/
theorem boxBV_cylinder_subset_Icc : boxCylinder a b T ⊆ Icc 0 T ×ˢ Icc a b :=
  prod_mono Ioo_subset_Icc_self (boxOpen_subset_Icc a b)

/-- A function continuous on the closed cylinder is integrable on the open cylinder. -/
theorem boxBV_integrable_cylinder_of_continuousOn {f : ℝ × (Fin N → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ Icc a b)) : Integrable f (boxCylinderMeasure a b T) := by
  rw [boxCylinderMeasure_eq_prod]
  exact integrable_slab_of_continuousOn a b hf

/-- A continuous function is integrable against the variation of a finite signed measure carried
by the open cylinder. -/
theorem boxBV_integrable_variation_of_continuous {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hτ : τ.variation (boxCylinder a b T)ᶜ = 0) {φ : ℝ × (Fin N → ℝ) → ℝ}
    (hφ : Continuous φ) : Integrable φ τ.variation := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0 : ℝ) T ×ˢ Icc a b)).exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  have : ∀ᵐ z ∂τ.variation, z ∈ boxCylinder a b T := by
    rw [ae_iff]
    exact hτ
  filter_upwards [this] with z hz using hC z (boxBV_cylinder_subset_Icc a b T hz)

end Continuous

/-! ### A `C¹` function satisfies the definition -/

section Classical

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

private theorem boxBV_continuous_fderiv_apply {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (v : ℝ × (Fin (n + 1) → ℝ)) :
    Continuous fun z => fderiv ℝ φ z v :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem boxBV_fderiv_mul_apply {f h : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) (z v : ℝ × (Fin (n + 1) → ℝ)) :
    fderiv ℝ (fun y => f y * h y) z v = f z * fderiv ℝ h z v + h z * fderiv ℝ f z v := by
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero z) (hh.differentiable one_ne_zero z)]
  simp

/-- A continuous function on the closed cylinder is integrable for the lateral measure. -/
theorem boxBV_integrable_lateral_of_continuousOn (hab : ∀ i, a i < b i)
    {f : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hf : ContinuousOn f (Icc 0 T ×ˢ Icc a b)) :
    Integrable f (boxLateralMeasure a b T) := by
  rw [boxLateralMeasure_eq_sum]
  refine integrable_finsetSum_measure.2 fun i _ => ?_
  exact (integrable_lateralFace_of_continuousOn a b T (fun j => (hab j).le) i false hf).add_measure
    (integrable_lateralFace_of_continuousOn a b T (fun j => (hab j).le) i true hf)

/-- **A `C¹` function up to the boundary is of anisotropic bounded variation**, with the classical
gradient, the time measure `∂ₜu dx dt` on the cylinder, and the values of `u` as traces. (The
definition is neither empty nor contradictory.) -/
theorem HasBoxBV.of_contDiff (hab : ∀ i, a i < b i) (hT : 0 ≤ T)
    {u : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    HasBoxBV a b T u (fun z i => fderiv ℝ u z (0, Pi.single i 1))
      ((boxCylinderMeasure a b T).withDensityᵥ fun z => fderiv ℝ u z (1, 0))
      (fun x => u (0, x)) (fun x => u (T, x)) u := by
  have hcont : ∀ {f : ℝ × (Fin (n + 1) → ℝ) → ℝ}, Continuous f →
      Integrable f (boxCylinderMeasure a b T) := fun hf =>
    boxBV_integrable_cylinder_of_continuousOn a b T hf.continuousOn
  have hut : Integrable (fun z => fderiv ℝ u z (1, 0)) (boxCylinderMeasure a b T) :=
    hcont (boxBV_continuous_fderiv_apply hu _)
  refine ⟨hcont hu.continuous, fun i => hcont (boxBV_continuous_fderiv_apply hu _), ?_, ?_, ?_,
    boxBV_integrable_lateral_of_continuousOn hab hu.continuous.continuousOn, ?_, ?_⟩
  · intro A hA hAd
    rw [withDensityᵥ_apply hut hA, Measure.restrict_restrict hA,
      Set.disjoint_iff_inter_eq_empty.mp hAd]
    simp
  · exact integrable_boxMeasure_of_continuousOn a b
      (hu.continuous.comp (Continuous.prodMk_right 0)).continuousOn
  · exact integrable_boxMeasure_of_continuousOn a b
      (hu.continuous.comp (Continuous.prodMk_right T)).continuousOn
  · intro φ hφ
    have h := boxCylinder_ibp_time (a := a) (b := b) hT hu hφ
    have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have hb : ∃ C, ∀ z ∈ Icc 0 T ×ˢ Icc a b, ‖φ z‖ ≤ C :=
      hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨C, hC⟩ := hb
    have hvm : ∫ᵛ z, φ z ∂•((boxCylinderMeasure a b T).withDensityᵥ fun z => fderiv ℝ u z (1, 0))
        = ∫ z, φ z * fderiv ℝ u z (1, 0) ∂boxCylinderMeasure a b T := by
      refine boxBV_integral_withDensityᵥ_bounded hut hφ.continuous.aestronglyMeasurable (C := C) ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxCylinder a b T)] with z hz
      exact hC z (boxBV_cylinder_subset_Icc a b T hz)
    have h1 : Integrable (fun z => u z * fderiv ℝ φ z (1, 0)) (boxCylinderMeasure a b T) :=
      hcont (hu.continuous.mul (boxBV_continuous_fderiv_apply hφ _))
    have h2 : Integrable (fun z => φ z * fderiv ℝ u z (1, 0)) (boxCylinderMeasure a b T) :=
      hcont (hφ.continuous.mul (boxBV_continuous_fderiv_apply hu _))
    have h3 : ∫ z, (u z * fderiv ℝ φ z (1, 0) + φ z * fderiv ℝ u z (1, 0))
        ∂boxCylinderMeasure a b T = (∫ z, u z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T) +
          ∫ z, φ z * fderiv ℝ u z (1, 0) ∂boxCylinderMeasure a b T := integral_add h1 h2
    have h4 : ∫ z, (u z * fderiv ℝ φ z (1, 0) + φ z * fderiv ℝ u z (1, 0))
        ∂boxCylinderMeasure a b T = (∫ x, u (T, x) * φ (T, x) ∂boxMeasure a b) -
          ∫ x, u (0, x) * φ (0, x) ∂boxMeasure a b := h
    rw [hvm]
    linarith
  · intro φ hφ i
    have hphi := boxCylinder_space_green_lateral (a := a) (b := b) (T := T) hab (hu.mul hφ) i
    have h1 : Integrable (fun z => u z * fderiv ℝ φ z (0, Pi.single i 1))
        (boxCylinderMeasure a b T) :=
      hcont (hu.continuous.mul (boxBV_continuous_fderiv_apply hφ _))
    have h2 : Integrable (fun z => fderiv ℝ u z (0, Pi.single i 1) * φ z)
        (boxCylinderMeasure a b T) :=
      hcont ((boxBV_continuous_fderiv_apply hu _).mul hφ.continuous)
    rw [integral_add h1 h2]
    have : ∀ z, fderiv ℝ (fun y => u y * φ y) z (0, Pi.single i 1) =
        u z * fderiv ℝ φ z (0, Pi.single i 1) + fderiv ℝ u z (0, Pi.single i 1) * φ z := by
      intro z
      rw [boxBV_fderiv_mul_apply hu hφ]; ring
    simp_rw [this] at hphi
    rw [integral_add h1 h2] at hphi
    exact hphi

end Classical

namespace HasBoxBV

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 uEnd : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ}

/-- The variation of `τ` vanishes outside the open cylinder. -/
theorem variation_compl_eq_zero (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    τ.variation (boxCylinder a b T)ᶜ = 0 :=
  boxBV_variation_eq_zero_of_forall τ (measurableSet_boxCylinder a b T).compl fun A hA hAS =>
    h.carried A hA (disjoint_compl_left.mono_left hAS)

/-- Every continuous function is integrable against `τ`, so the pairing `∫ᵛ φ ∂•τ` in
`green_time` is a genuine integral. -/
theorem integrable_test (h : HasBoxBV a b T u g τ u0 uEnd uLat) {φ : ℝ × (Fin N → ℝ) → ℝ}
    (hφ : Continuous φ) : τ.Integrable φ :=
  boxBV_integrable_variation_of_continuous a b T h.variation_compl_eq_zero hφ

/-- The pairing with `τ` is the difference of the integrals against the Jordan parts. -/
theorem integral_test_eq_jordan (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    {φ : ℝ × (Fin N → ℝ) → ℝ} (hφ : Continuous φ) :
    ∫ᵛ z, φ z ∂•τ = (∫ z, φ z ∂τ.toJordanDecomposition.posPart) -
      ∫ z, φ z ∂τ.toJordanDecomposition.negPart :=
  integral_signed_eq_jordan τ (h.integrable_test hφ)

end HasBoxBV
/-- An integrable function times a continuous function is integrable on the cylinder. -/
theorem boxBV_integrable_mul_continuous {N : ℕ} (a b : Fin N → ℝ) (T : ℝ)
    {f ψ : ℝ × (Fin N → ℝ) → ℝ} (hf : Integrable f (boxCylinderMeasure a b T))
    (hψ : Continuous ψ) : Integrable (fun z => f z * ψ z) (boxCylinderMeasure a b T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0 : ℝ) T ×ˢ Icc a b)).exists_bound_of_continuousOn hψ.continuousOn
  refine hf.mul_bdd hψ.aestronglyMeasurable (c := C) ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxCylinder a b T)] with z hz
  exact hC z (boxBV_cylinder_subset_Icc a b T hz)

/-- The lateral face measure is carried by the points whose `i`-th space coordinate is the
coordinate of the face. -/
theorem boxBV_lateralFace_ae_coord {N : ℕ} (a b : Fin N → ℝ) (T : ℝ) (i : Fin N) (upper : Bool) :
    ∀ᵐ z ∂boxLateralFaceMeasure a b T i upper, z.2 i = if upper then b i else a i := by
  have hs : MeasurableSet {z : ℝ × (Fin N → ℝ) | z.2 i = if upper then b i else a i} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const
  unfold boxLateralFaceMeasure
  have h := (Measure.ae_prod_mem_iff_ae_ae_mem
    (μ := volume.restrict (Ioo 0 T)) (ν := faceMeasure a b i (if upper then b i else a i)) hs).2
    (Eventually.of_forall fun t => (faceMeasure_ae_mem a b i _).mono fun x hx => hx.1)
  exact h

/-- The lateral integral of a function that vanishes on the face is zero. -/
theorem boxBV_integral_lateralFace_eq_zero {N : ℕ} (a b : Fin N → ℝ) (T : ℝ) (i : Fin N)
    (upper : Bool) (F φ : ℝ × (Fin N → ℝ) → ℝ)
    (hφ : ∀ z : ℝ × (Fin N → ℝ), z.2 i = (if upper then b i else a i) → φ z = 0) :
    ∫ z, F z * φ z ∂boxLateralFaceMeasure a b T i upper = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [boxBV_lateralFace_ae_coord a b T i upper] with z hz
  simp [hφ z hz]

namespace HasBoxBV

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 uEnd : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ}

/-- **The time derivative in the interior.** For a `C¹` test vanishing at both time faces,
`∫∫ u ∂ₜφ = -∫ φ dτ`. -/
theorem time_weak (h : HasBoxBV a b T u g τ u0 uEnd uLat) {φ : ℝ × (Fin N → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (h0 : ∀ x, φ (0, x) = 0) (hT : ∀ x, φ (T, x) = 0) :
    ∫ z, u z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T = -(∫ᵛ z, φ z ∂•τ) := by
  have := h.green_time φ hφ
  simp only [h0, hT, mul_zero, integral_zero, add_zero, sub_zero] at this
  exact this

/-- `u ∂ᵥφ` is integrable on the cylinder for `φ` of class `C¹`. -/
theorem integrable_u_mul_fderiv (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    {φ : ℝ × (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (v : ℝ × (Fin N → ℝ)) :
    Integrable (fun z => u z * fderiv ℝ φ z v) (boxCylinderMeasure a b T) :=
  boxBV_integrable_mul_continuous a b T h.integrable_u
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- **The spatial gradient in the interior.** For a `C¹` test vanishing on the lateral boundary,
`∫∫ u ∂ᵢφ = -∫∫ gᵢ φ`. -/
theorem space_weak (h : HasBoxBV a b T u g τ u0 uEnd uLat) {φ : ℝ × (Fin N → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (i : Fin N)
    (hl : ∀ z : ℝ × (Fin N → ℝ), (z.2 i = a i ∨ z.2 i = b i) → φ z = 0) :
    ∫ z, u z * fderiv ℝ φ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T =
      -∫ z, g z i * φ z ∂boxCylinderMeasure a b T := by
  have h1 := h.green_space φ hφ i
  rw [boxBV_integral_lateralFace_eq_zero a b T i true uLat φ
      (fun z hz => hl z (Or.inr (by simpa using hz))),
    boxBV_integral_lateralFace_eq_zero a b T i false uLat φ
      (fun z hz => hl z (Or.inl (by simpa using hz))), sub_zero] at h1
  rw [integral_add (h.integrable_u_mul_fderiv hφ _)
    (boxBV_integrable_mul_continuous a b T (h.integrable_g i) hφ.continuous)] at h1
  linarith

end HasBoxBV


end

end AnalysisBase.BoundedVariation
