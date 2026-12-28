/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVTransferMax
import AnalysisBase.BoundedVariation.CylinderBVMaxOrder

/-!
# Transfer to the box: the lower bound for the time measure of a maximum

The time measure of the maximum of two `HasBoxBV` functions whose time measures have nonnegative
singular parts is bounded below by the pointwise maximum of the densities of the two absolutely
continuous parts (`gap:maximum`; this order is what the uniqueness argument tests). The singular
part of the time measure of the maximum is then nonnegative, and its density dominates the
pointwise maximum.

The proof is the transfer: the extension of a time measure with nonnegative singular part is
above the extension of its density (`boxExtSigned_ge_withDensity`), the periodic lower bound
(`HasAnisotropicBV.max_ge`) is pulled back (`boxPullSigned_ge_withDensity`), and the order of the
pulled back density is read off.

* `boxExtSigned_apply`, `boxPullSigned_apply`: values on measurable sets.
* `boxExtSigned_ge_withDensity`, `boxPullSigned_ge_withDensity`: the order is transferred.
* `HasBoxBV.exists_max_ge`: the lower bound.
* `HasBoxBV.exists_max_singularPart`: the nonnegative singular part and the density bound.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Apply

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

local instance (ν : Measure (ℝ × UnitAddTorus (Fin N))) [IsFiniteMeasure ν] :
    IsFiniteMeasure (boxPullPos a b ν) := isFiniteMeasure_boxPullPos ν

/-- The value of a signed measure on a measurable set, by its Jordan parts. -/
theorem signed_apply_eq_jordan {X : Type*} [MeasurableSpace X] (τ : SignedMeasure X) {A : Set X}
    (hA : MeasurableSet A) :
    τ A = (τ.toJordanDecomposition.posPart A).toReal -
      (τ.toJordanDecomposition.negPart A).toReal := by
  conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition τ]
  simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hA,
    measureReal_def]

/-- **The extended time measure on a measurable set**: `periodVol⁻¹` times the sum over the cells
of the values of `τ` on the preimages. -/
theorem boxExtSigned_apply (hlt : ∀ i, a i < b i) (τ : SignedMeasure (ℝ × (Fin N → ℝ)))
    {A : Set (ℝ × UnitAddTorus (Fin N))} (hA : MeasurableSet A) :
    boxExtSigned a b τ A = (periodVol a b)⁻¹ *
      ∑ s ∈ rightSigns N, τ (boxCylCellQuot a b s ⁻¹' A) := by
  have hv : (periodVol a b)⁻¹ ≥ 0 := (inv_pos.2 (periodVol_pos hlt)).le
  have key : ∀ ν : Measure (ℝ × (Fin N → ℝ)), [IsFiniteMeasure ν] →
      (boxExtPos a b ν A).toReal =
        (periodVol a b)⁻¹ * ∑ s ∈ rightSigns N, (ν (boxCylCellQuot a b s ⁻¹' A)).toReal :=
    fun ν _ => by
      rw [boxExtPos_apply ν hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal hv,
        ENNReal.toReal_sum (fun s _ => measure_ne_top _ _)]
  unfold boxExtSigned diffSigned
  rw [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, measureReal_def, measureReal_def,
    key, key, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [signed_apply_eq_jordan τ ((measurable_boxCylCellQuot s) hA)]

/-- The pull back on a measurable set. -/
theorem boxPullSigned_apply (hlt : ∀ i, a i < b i) (σ : SignedMeasure (ℝ × UnitAddTorus (Fin N)))
    {A : Set (ℝ × (Fin N → ℝ))} (hA : MeasurableSet A) :
    boxPullSigned a b σ A =
      (periodVol a b) * σ (centralStrip a b ∩ boxPullMap a b ⁻¹' A) := by
  have hv : (0 : ℝ) ≤ periodVol a b := (periodVol_pos hlt).le
  have hB : MeasurableSet (centralStrip a b ∩ boxPullMap a b ⁻¹' A) :=
    measurableSet_centralStrip.inter (measurable_boxPullMap hA)
  have key : ∀ ν : Measure (ℝ × UnitAddTorus (Fin N)), [IsFiniteMeasure ν] →
      (boxPullPos a b ν A).toReal =
        (periodVol a b) * (ν (centralStrip a b ∩ boxPullMap a b ⁻¹' A)).toReal :=
    fun ν _ => by
      rw [boxPullPos_apply ν hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal hv]
  unfold boxPullSigned diffSigned
  rw [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, measureReal_def, measureReal_def,
    key, key, ← mul_sub, signed_apply_eq_jordan σ hB]

end Apply

section Order

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- The cell map `c_s` is quasi measure preserving from the box cylinder to the torus cylinder:
the pushforward of the box cylinder measure is at most `periodVol` times the torus one. -/
theorem map_boxCylCellQuot_le (hlt : ∀ i, a i < b i) {s : Fin N → SignType}
    (hs : s ∈ rightSigns N) :
    (boxCylinderMeasure a b T).map (boxCylCellQuot a b s) ≤
      ENNReal.ofReal (periodVol a b) • cylinderMeasure N T := by
  rw [cylinderMeasure_eq_sum hlt, smul_smul, ← ENNReal.ofReal_mul (periodVol_pos hlt).le,
    mul_inv_cancel₀ (periodVol_pos hlt).ne', ENNReal.ofReal_one, one_smul]
  refine Measure.le_iff'.2 fun A => ?_
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun s' => ((boxCylinderMeasure a b T).map
    (boxCylCellQuot a b s')) A) (fun _ _ => zero_le) hs

/-- Almost everywhere on the torus cylinder gives almost everywhere on the box cylinder through a
cell map. -/
theorem ae_boxCylCellQuot {P : ℝ × UnitAddTorus (Fin N) → Prop}
    (hlt : ∀ i, a i < b i) (h : ∀ᵐ z ∂cylinderMeasure N T, P z) {s : Fin N → SignType}
    (hs : s ∈ rightSigns N) : ∀ᵐ w ∂boxCylinderMeasure a b T, P (boxCylCellQuot a b s w) := by
  have hqmp : QuasiMeasurePreserving (boxCylCellQuot a b s) (boxCylinderMeasure a b T)
      (cylinderMeasure N T) := by
    refine ⟨measurable_boxCylCellQuot s, ?_⟩
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have := map_boxCylCellQuot_le (T := T) hlt hs A
    rw [Measure.smul_apply, h0, smul_zero] at this
    exact le_antisymm this bot_le
  exact hqmp.ae h

/-- The extension of a measure above its density is above the extension of the density. -/
theorem boxExtSigned_ge_withDensity (hlt : ∀ i, a i < b i) {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
    {ρ : ℝ × (Fin N → ℝ) → ℝ} (hρ : Integrable ρ (boxCylinderMeasure a b T))
    (hle : (boxCylinderMeasure a b T).withDensityᵥ ρ ≤ τ) :
    (cylinderMeasure N T).withDensityᵥ (boxExt a b ρ) ≤ boxExtSigned a b τ := by
  intro A hA
  have hρe : Integrable (boxExt a b ρ) (cylinderMeasure N T) := integrable_boxExt hlt hρ
  rw [withDensityᵥ_apply hρe hA, boxExtSigned_apply hlt τ hA,
    ← integral_indicator hA,
    integral_cylinder_eq_sum hlt ((integrable_indicator_iff hA).2 hρe.integrableOn)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (periodVol_pos hlt)).le
  refine Finset.sum_le_sum fun s hs => ?_
  have hm : MeasurableSet (boxCylCellQuot a b s ⁻¹' A) := measurable_boxCylCellQuot s hA
  have h1 := hle _ hm
  rw [withDensityᵥ_apply hρ hm] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← integral_indicator hm]
  refine integral_congr_ae (ae_mem_cell _ fun z hz => ?_)
  simp only [indicator, mem_preimage, boxExt_cell hlt ρ hs hz.2]
  rfl

/-- The integral over a box set of a density composed with the central cell map is `periodVol`
times the integral over the torus set. -/
theorem integral_pull_withDensity (hlt : ∀ i, a i < b i) {f : ℝ × UnitAddTorus (Fin N) → ℝ}
    (hf : Integrable f (cylinderMeasure N T)) {A : Set (ℝ × (Fin N → ℝ))} (hA : MeasurableSet A) :
    ∫ w in A, f (boxCylCellQuot a b 0 w) ∂boxCylinderMeasure a b T =
      periodVol a b * ∫ z in centralStrip a b ∩ boxPullMap a b ⁻¹' A, f z ∂cylinderMeasure N T := by
  have hf0 : Integrable (fun w => f (boxCylCellQuot a b 0 w)) (boxCylinderMeasure a b T) :=
    integrable_cell_of_integrable hlt hf zero_mem_rightSigns
  have hB : MeasurableSet (centralStrip a b ∩ boxPullMap a b ⁻¹' A) :=
    measurableSet_centralStrip.inter (measurable_boxPullMap hA)
  have hpv : 0 < periodVol a b := periodVol_pos hlt
  rw [← integral_indicator hA, ← integral_indicator hB]
  have e : (centralStrip a b ∩ boxPullMap a b ⁻¹' A).indicator f =
      (centralStrip a b).indicator (fun z => (A.indicator
        (fun w => f (boxCylCellQuot a b 0 w))) (boxPullMap a b z)) := by
    funext z
    by_cases hz : z ∈ centralStrip a b
    · by_cases hzA : boxPullMap a b z ∈ A
      · rw [indicator_of_mem (show z ∈ centralStrip a b ∩ boxPullMap a b ⁻¹' A from ⟨hz, hzA⟩),
          indicator_of_mem hz, indicator_of_mem hzA, boxCylCellQuot_zero_boxPullMap hlt]
      · rw [indicator_of_notMem (show z ∉ centralStrip a b ∩ boxPullMap a b ⁻¹' A from
            fun h => hzA h.2), indicator_of_mem hz, indicator_of_notMem hzA]
    · rw [indicator_of_notMem (show z ∉ centralStrip a b ∩ boxPullMap a b ⁻¹' A from
        fun h => hz h.1), indicator_of_notMem hz]
  rw [e, integral_indicator measurableSet_centralStrip,
    integral_strip_boxPullMap hlt (hf0.indicator hA).aestronglyMeasurable,
    ← mul_assoc, mul_inv_cancel₀ hpv.ne', one_mul]

/-- The pull back of a measure above a density is above the pull back of the density. -/
theorem boxPullSigned_ge_withDensity (hlt : ∀ i, a i < b i)
    {σ : SignedMeasure (ℝ × UnitAddTorus (Fin N))} {f : ℝ × UnitAddTorus (Fin N) → ℝ}
    (hf : Integrable f (cylinderMeasure N T))
    (hle : (cylinderMeasure N T).withDensityᵥ f ≤ σ) :
    (boxCylinderMeasure a b T).withDensityᵥ (fun w => f (boxCylCellQuot a b 0 w)) ≤
      boxPullSigned a b σ := by
  intro A hA
  have hf0 : Integrable (fun w => f (boxCylCellQuot a b 0 w)) (boxCylinderMeasure a b T) :=
    integrable_cell_of_integrable hlt hf zero_mem_rightSigns
  have hB : MeasurableSet (centralStrip a b ∩ boxPullMap a b ⁻¹' A) :=
    measurableSet_centralStrip.inter (measurable_boxPullMap hA)
  rw [withDensityᵥ_apply hf0 hA, boxPullSigned_apply hlt σ hA]
  have h1 := hle _ hB
  rw [withDensityᵥ_apply hf hB] at h1
  rw [integral_pull_withDensity hlt hf hA]
  exact mul_le_mul_of_nonneg_left h1 (periodVol_pos hlt).le

end Order

section MaxLower

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}
  {u₁ u₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ} {g₁ g₂ : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {τ₁ τ₂ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))}
  {u0₁ u0₂ uEnd₁ uEnd₂ : (Fin (n + 1) → ℝ) → ℝ} {uLat₁ uLat₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ}

/-- The lower density of the maximum on the box cylinder: `ρ₁` where `u₂ < u₁` and `ρ₂`
elsewhere. -/
def boxMaxDensity (u₁ u₂ ρ₁ ρ₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ) : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  fun z => if u₂ z < u₁ z then ρ₁ z else ρ₂ z

theorem integrable_boxMaxDensity (hu₁ : Integrable u₁ (boxCylinderMeasure a b T))
    (hu₂ : Integrable u₂ (boxCylinderMeasure a b T)) {ρ₁ ρ₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hρ₁ : Integrable ρ₁ (boxCylinderMeasure a b T))
    (hρ₂ : Integrable ρ₂ (boxCylinderMeasure a b T)) :
    Integrable (boxMaxDensity u₁ u₂ ρ₁ ρ₂) (boxCylinderMeasure a b T) := by
  classical
  refine (hρ₁.norm.add hρ₂.norm).mono' ?_ (Eventually.of_forall fun z => ?_)
  · have hs : NullMeasurableSet {z | u₂ z < u₁ z} (boxCylinderMeasure a b T) :=
      nullMeasurableSet_lt hu₂.aemeasurable hu₁.aemeasurable
    have := AEStronglyMeasurable.piecewise hs hρ₁.aestronglyMeasurable.restrict
      hρ₂.aestronglyMeasurable.restrict
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [Set.piecewise, boxMaxDensity]
  · unfold boxMaxDensity
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)

/-- A time measure with nonnegative singular part is above its density. -/
theorem withDensityᵥ_rnDeriv_le_of_singularPart_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] (τ : SignedMeasure X)
    (hs : ∀ A, MeasurableSet A → 0 ≤ τ.singularPart μ A) :
    μ.withDensityᵥ (τ.rnDeriv μ) ≤ τ := by
  intro A hA
  have := congrArg (fun m => m A)
    (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ))
  simp only [VectorMeasure.add_apply] at this
  linarith [hs A hA]

/-- **Lower bound for the time measure of a maximum on the box** (`gap:maximum`): if the singular
parts of `τ₁` and `τ₂` are nonnegative, the maximum of the two functions is `HasBoxBV` with a time
measure `τm` bounded below by `b dz`, `b = ρ₁` on `{u₂ < u₁}` and `ρ₂` elsewhere, where `ρⱼ` is the
density of the absolutely continuous part of `τⱼ`. -/
theorem HasBoxBV.exists_max_ge (hlt : ∀ i, a i < b i) (hT : 0 < T)
    (h₁ : HasBoxBV a b T u₁ g₁ τ₁ u0₁ uEnd₁ uLat₁) (h₂ : HasBoxBV a b T u₂ g₂ τ₂ u0₂ uEnd₂ uLat₂)
    (hs₁ : ∀ A, MeasurableSet A → 0 ≤ τ₁.singularPart (boxCylinderMeasure a b T) A)
    (hs₂ : ∀ A, MeasurableSet A → 0 ≤ τ₂.singularPart (boxCylinderMeasure a b T) A) :
    ∃ (τm : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))) (uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ),
      HasBoxBV a b T (fun z => max (u₁ z) (u₂ z)) (boxMaxGrad u₁ u₂ g₁ g₂) τm
        (fun x => max (u0₁ x) (u0₂ x)) (fun x => max (uEnd₁ x) (uEnd₂ x)) uLat ∧
      (boxCylinderMeasure a b T).withDensityᵥ (boxMaxDensity u₁ u₂
        (τ₁.rnDeriv (boxCylinderMeasure a b T)) (τ₂.rnDeriv (boxCylinderMeasure a b T))) ≤ τm := by
  set μ := boxCylinderMeasure a b T with hμ
  set ν := cylinderMeasure (n + 1) T with hν
  have hρ₁ : Integrable (τ₁.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ₁ μ
  have hρ₂ : Integrable (τ₂.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ₂ μ
  have hge₁ := boxExtSigned_ge_withDensity hlt hρ₁
    (withDensityᵥ_rnDeriv_le_of_singularPart_nonneg τ₁ hs₁)
  have hge₂ := boxExtSigned_ge_withDensity hlt hρ₂
    (withDensityᵥ_rnDeriv_le_of_singularPart_nonneg τ₂ hs₂)
  obtain ⟨hsx₁, hb₁⟩ := singularPart_nonneg_and_le_rnDeriv (μ := ν) (boxExtSigned a b τ₁)
    (integrable_boxExt hlt hρ₁) hge₁
  obtain ⟨hsx₂, hb₂⟩ := singularPart_nonneg_and_le_rnDeriv (μ := ν) (boxExtSigned a b τ₂)
    (integrable_boxExt hlt hρ₂) hge₂
  obtain ⟨τm', hmax, hge⟩ := HasAnisotropicBV.max_ge (h₁.hasAnisotropicBV_ext hlt hT)
    (h₂.hasAnisotropicBV_ext hlt hT) hsx₁ hsx₂
  obtain ⟨lat, hB⟩ := HasBoxBV.pull_max hlt hT h₁ h₂ hmax
  refine ⟨boxPullSigned a b τm', lat, hB, ?_⟩
  have hu₁e := integrable_boxExt hlt h₁.integrable_u
  have hu₂e := integrable_boxExt hlt h₂.integrable_u
  have hbt := integrable_maxDensity hu₁e hu₂e
    (SignedMeasure.integrable_rnDeriv (boxExtSigned a b τ₁) ν)
    (SignedMeasure.integrable_rnDeriv (boxExtSigned a b τ₂) ν)
  refine le_trans ?_ (boxPullSigned_ge_withDensity hlt hbt hge)
  refine withDensityᵥ_mono (integrable_boxMaxDensity h₁.integrable_u h₂.integrable_u hρ₁ hρ₂)
    (integrable_cell_of_integrable hlt hbt zero_mem_rightSigns) ?_
  filter_upwards [ae_boxCylCellQuot hlt (hb₁.and hb₂) zero_mem_rightSigns,
    ae_mem_cell (a := a) (b := b) (T := T) (fun z => z.2 ∈ boxOpen a b) (fun z hz => hz.2)]
    with w hw hw'
  rw [boxExt_cell hlt (τ₁.rnDeriv μ) zero_mem_rightSigns hw',
    boxExt_cell hlt (τ₂.rnDeriv μ) zero_mem_rightSigns hw'] at hw
  simp only [boxMaxDensity, maxDensity, boxExt_cell hlt u₁ zero_mem_rightSigns hw',
    boxExt_cell hlt u₂ zero_mem_rightSigns hw']
  split_ifs
  · exact hw.1
  · exact hw.2

end MaxLower

end

end AnalysisBase.BoundedVariation
