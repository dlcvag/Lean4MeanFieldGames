/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderMeasure

/-!
# Jordan parts against Lebesgue decomposition, on the cube cylinder

Two facts about a signed measure `ν` and a σ-finite measure `λ`:

* if the negative Jordan part of `ν` has a density `n` with respect to `λ`, then the singular
  part of `ν` with respect to `λ` is a nonnegative measure and `-ν.rnDeriv λ ≤ max n 0`
  (`singularPart_nonneg_of_negPart`, `neg_rnDeriv_le_of_negPart`);
* the same after subtracting a measure with a density `F` (the "positive part of `-ν + F λ`"
  of the challenge's `HJUpperIntegrability`): `singularPart_nonneg_of_negPart_sub`,
  `neg_rnDeriv_add_le_of_negPart_sub`.

Then the transfers along the section `cylSecIco`: the negative Jordan part of `signedToCube τ`
is the Lebesgue-density measure carried by the cell cylinder, with the density of the negative
part of `τ` composed with `cylQ` (`negPart_signedToCube`), and `signedToCube` of a measure with
density is the Lebesgue measure with the composed density (`signedToCube_withDensityᵥ`).
-/

open MeasureTheory Set AnalysisBase.Sobolev.Cylinder
open scoped ENNReal

namespace AnalysisBase.Domains

noncomputable section

section Abstract

variable {X : Type*} [MeasurableSpace X]

/-- If the negative part of `ν` is absolutely continuous with respect to `μ`, the singular part
of `ν` with respect to `μ` is nonnegative. -/
theorem singularPart_nonneg_of_negPart (ν : SignedMeasure X) (μ : Measure X) [SigmaFinite μ]
    (h : ν.toJordanDecomposition.negPart ≪ μ) :
    ∀ A : Set X, MeasurableSet A → 0 ≤ ν.singularPart μ A := by
  intro A hA
  have h0 : ν.toJordanDecomposition.negPart.singularPart μ = 0 :=
    Measure.singularPart_eq_zero_of_ac h
  rw [SignedMeasure.singularPart, VectorMeasure.sub_apply,
    Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA]
  rw [h0]
  simp [measureReal_def]

/-- If the negative part of `ν` has the density `n` with respect to `μ`, then
`-ν.rnDeriv μ ≤ max n 0` almost everywhere. -/
theorem neg_rnDeriv_le_of_negPart (ν : SignedMeasure X) (μ : Measure X) [SigmaFinite μ]
    {n : X → ℝ} (hn : AEMeasurable n μ)
    (h : ν.toJordanDecomposition.negPart = μ.withDensity (fun x => ENNReal.ofReal (n x))) :
    ∀ᵐ x ∂μ, -ν.rnDeriv μ x ≤ max (n x) 0 := by
  have hd := Measure.rnDeriv_withDensity₀ μ (f := fun x => ENNReal.ofReal (n x))
    hn.ennreal_ofReal
  rw [← h] at hd
  filter_upwards [hd] with x hx
  rw [SignedMeasure.rnDeriv, hx, ENNReal.toReal_ofReal']
  have := ENNReal.toReal_nonneg (a := ν.toJordanDecomposition.posPart.rnDeriv μ x)
  linarith

/-- The singular part of `ν - F μ` is that of `ν`, for an integrable `F`. -/
theorem singularPart_sub_withDensityᵥ (ν : SignedMeasure X) (μ : Measure X) [SigmaFinite μ]
    {F : X → ℝ} (hF : Integrable F μ) :
    (ν - μ.withDensityᵥ F).singularPart μ = ν.singularPart μ := by
  have h0 : SignedMeasure.singularPart (μ.withDensityᵥ F) μ = 0 := by
    symm
    exact SignedMeasure.eq_singularPart (s := μ.withDensityᵥ F) (0 : SignedMeasure X) F
      (VectorMeasure.MutuallySingular.zero_left) (by rw [zero_add])
  rw [SignedMeasure.singularPart_sub, h0, sub_zero]

/-- The Radon–Nikodym derivative of `ν - F μ` is that of `ν` minus `F`. -/
theorem rnDeriv_sub_withDensityᵥ (ν : SignedMeasure X) (μ : Measure X) [SigmaFinite μ]
    {F : X → ℝ} (hF : Integrable F μ) :
    (ν - μ.withDensityᵥ F).rnDeriv μ =ᵐ[μ] fun x => ν.rnDeriv μ x - F x := by
  have h1 : SignedMeasure.rnDeriv (μ.withDensityᵥ F) μ =ᵐ[μ] F := by
    symm
    exact SignedMeasure.eq_rnDeriv (s := μ.withDensityᵥ F) (0 : SignedMeasure X) F hF
      (VectorMeasure.MutuallySingular.zero_left) (by rw [zero_add])
  filter_upwards [SignedMeasure.rnDeriv_sub ν (μ.withDensityᵥ F) μ, h1] with x hx h1x
  rw [hx, Pi.sub_apply, h1x]

/-- Subtracting a measure with an integrable density does not change the sign of the singular
part: if the negative part of `ν - F μ` has a density `n`, the singular part of `ν` is
nonnegative. -/
theorem singularPart_nonneg_of_negPart_sub (ν : SignedMeasure X) (μ : Measure X) [SigmaFinite μ]
    {F : X → ℝ} (hF : Integrable F μ) {n : X → ℝ}
    (h : (ν - μ.withDensityᵥ F).toJordanDecomposition.negPart =
      μ.withDensity (fun x => ENNReal.ofReal (n x))) :
    ∀ A : Set X, MeasurableSet A → 0 ≤ ν.singularPart μ A := by
  rw [← singularPart_sub_withDensityᵥ ν μ hF]
  exact singularPart_nonneg_of_negPart _ μ (h ▸ withDensity_absolutelyContinuous _ _)

/-- Under the hypothesis of `singularPart_nonneg_of_negPart_sub`,
`-ν.rnDeriv μ + F ≤ max n 0` almost everywhere. -/
theorem neg_rnDeriv_add_le_of_negPart_sub (ν : SignedMeasure X) (μ : Measure X) [SigmaFinite μ]
    {F : X → ℝ} (hF : Integrable F μ) {n : X → ℝ} (hn : AEMeasurable n μ)
    (h : (ν - μ.withDensityᵥ F).toJordanDecomposition.negPart =
      μ.withDensity (fun x => ENNReal.ofReal (n x))) :
    ∀ᵐ x ∂μ, -ν.rnDeriv μ x + F x ≤ max (n x) 0 := by
  filter_upwards [neg_rnDeriv_le_of_negPart (ν - μ.withDensityᵥ F) μ hn h,
    rnDeriv_sub_withDensityᵥ ν μ hF] with x hx hx'
  rw [hx'] at hx
  linarith

/-- A signed measure with nonnegative values has a vanishing negative Jordan part. -/
theorem negPart_eq_zero_of_nonneg (t : SignedMeasure X) (ht : ∀ A, MeasurableSet A → 0 ≤ t A) :
    t.toJordanDecomposition.negPart = 0 := by
  obtain ⟨i, hi₁, hi₂, hi₃, -, hneg⟩ := t.toJordanDecomposition_spec
  rw [hneg]
  ext A hA
  rw [SignedMeasure.toMeasureOfLEZero_apply (s := t) (i := iᶜ) hi₃ hi₁.compl hA]
  have h1 : t (iᶜ ∩ A) ≤ 0 := by
    have := (VectorMeasure.restrict_le_restrict_iff _ _ hi₁.compl).1 hi₃
      (hi₁.compl.inter hA) inter_subset_left
    simpa using this
  have h2 := ht (iᶜ ∩ A) (hi₁.compl.inter hA)
  have h3 : -t (iᶜ ∩ A) = 0 := by linarith
  simp [h3]

/-- **The converse of `singularPart_nonneg_of_negPart`**: if the singular part of `ν` with
respect to `μ` is nonnegative, the negative Jordan part of `ν` is `μ` with density
`(-ν.rnDeriv μ)⁺`. -/
theorem negPart_eq_withDensity_of_singularPart_nonneg (ν : SignedMeasure X) (μ : Measure X)
    [SigmaFinite μ] (h : ∀ A : Set X, MeasurableSet A → 0 ≤ ν.singularPart μ A) :
    ν.toJordanDecomposition.negPart =
      μ.withDensity (fun x => ENNReal.ofReal (-(ν.rnDeriv μ x))) := by
  have key := SignedMeasure.toJordanDecomposition_eq_of_eq_add_withDensity (s := ν)
    (t := ν.singularPart μ) (μ := μ) (SignedMeasure.measurable_rnDeriv ν μ)
    (SignedMeasure.integrable_rnDeriv ν μ) (SignedMeasure.mutuallySingular_singularPart ν μ)
    (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := ν) μ).symm
  have h0 := negPart_eq_zero_of_nonneg _ h
  have := congrArg JordanDecomposition.negPart key
  simpa [h0] using this

end Abstract

section Transfer

variable {d : ℕ} {T : ℝ}

/-- The negative Jordan part of `signedToCube τ` is Lebesgue measure with density `n ∘ cylQ`
on the cell cylinder, if that of `τ` has density `n` with respect to the cylinder measure. -/
theorem negPart_signedToCube (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) {n : _ → ℝ}
    (h : τ.toJordanDecomposition.negPart =
      (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (n z))) :
    (signedToCube d τ).toJordanDecomposition.negPart =
      (volume : Measure (ℝ × (Fin d → ℝ))).withDensity
        ((Ioo 0 T ×ˢ cubeIco d).indicator (fun z => ENNReal.ofReal (n (cylQ d z)))) := by
  have hS : MeasurableSet (Ioo 0 T ×ˢ cubeIco d) :=
    measurableSet_Ioo.prod (measurableSet_cubeIco d)
  rw [signedToCube, (toJordanDecomposition_map τ (measurableEmbedding_cylSecIco d)).2, h,
    withDensity_indicator hS]
  ext A hA
  rw [Measure.map_apply (measurableEmbedding_cylSecIco d).measurable hA,
    withDensity_apply _ ((measurableEmbedding_cylSecIco d).measurable hA),
    withDensity_apply _ hA]
  have := (cylSecIco_measurePreserving d T).setLIntegral_comp_preimage_emb
    (measurableEmbedding_cylSecIco d) (fun z => ENNReal.ofReal (n (cylQ d z))) A
  simpa [cylQ_cylSecIco] using this

/-- `signedToCube` of a measure with an integrable density is Lebesgue measure with the density
composed with `cylQ`, restricted to the cell cylinder. -/
theorem signedToCube_withDensityᵥ {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : Integrable F (cylinderMeasure d T)) :
    signedToCube d ((cylinderMeasure d T).withDensityᵥ F) =
      (volume : Measure (ℝ × (Fin d → ℝ))).withDensityᵥ
        ((Ioo 0 T ×ˢ cubeIco d).indicator (fun z => F (cylQ d z))) := by
  have hS : MeasurableSet (Ioo 0 T ×ˢ cubeIco d) :=
    measurableSet_Ioo.prod (measurableSet_cubeIco d)
  have hG : Integrable (fun z => F (cylQ d z)) (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) :=
    (cylQ_measurePreserving d T).integrable_comp_of_integrable hF
  have hI : Integrable ((Ioo 0 T ×ˢ cubeIco d).indicator (fun z => F (cylQ d z)))
      (volume : Measure (ℝ × (Fin d → ℝ))) := (integrable_indicator_iff hS).2 hG
  ext A hA
  rw [signedToCube_apply _ hA,
    withDensityᵥ_apply hF ((measurableEmbedding_cylSecIco d).measurable hA),
    withDensityᵥ_apply hI hA, setIntegral_indicator hS, ← Measure.restrict_restrict hA]
  have := (cylSecIco_measurePreserving d T).setIntegral_preimage_emb
    (measurableEmbedding_cylSecIco d) (fun z => F (cylQ d z)) A
  simpa [cylQ_cylSecIco, Measure.restrict_restrict hA] using this

end Transfer

end

end AnalysisBase.Domains
