/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Transport.RichSpace
import AnalysisBase.Transport.LawOfL2

/-!
# Realizing laws on a rich probability space

On a rich probability space `(Ω, P)` (one carrying a measurable uniform `[0, 1]` random variable,
`AnalysisBase.Transport.IsRichSpace`), every law of a standard Borel space is the law of a random
variable, every `μ ∈ 𝒫₂(E)` is the law `ℒ(X)` of some `X ∈ L²(P; E)`, and every pair `μ, ν ∈ 𝒫₂(E)`
is realized by `X, Y ∈ L²(P; E)` with `W₂(μ, ν)² = E‖X - Y‖²`.

## Main declarations

* `AnalysisBase.Transport.IsRichSpace.exists_measurable_map_eq`: any probability law on a standard
  Borel space is the law of a measurable random variable.
* `AnalysisBase.Transport.exists_memLp_lawOfFun_eq`: surjectivity of `X ↦ ℒ(X)` onto `𝒫₂(E)`.
* `AnalysisBase.Transport.exists_memLp_lawOfFun_eq_dist`: optimal couplings are realized.

The proofs push the uniform variable through Mathlib's measurable map from `[0, 1]` onto a standard
Borel law (`Measure.exists_measurable_map_eq`), and for a pair through an optimal coupling
(`TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist`) on `E × E`.
-/

open MeasureTheory TauCeti Set
open scoped ENNReal

namespace AnalysisBase.Transport

noncomputable section

/-- The projection onto `[0, 1]` is measurable. -/
theorem measurable_projIcc_unit : Measurable (projIcc (0 : ℝ) 1 zero_le_one) :=
  continuous_projIcc.measurable

/-- Lebesgue measure on `[0, 1]`, restricted from `ℝ`, is carried to the Lebesgue measure of the
unit interval by the projection onto `[0, 1]`. -/
theorem map_projIcc_restrict_volume :
    (volume.restrict (Icc (0 : ℝ) 1)).map (projIcc (0 : ℝ) 1 zero_le_one) =
      (volume : Measure unitInterval) := by
  ext s hs
  rw [Measure.map_apply measurable_projIcc_unit hs,
    Measure.restrict_apply (measurable_projIcc_unit hs), Measure.Subtype.volume_def]
  refine Eq.trans ?_ (comap_subtype_coe_apply measurableSet_Icc _ s).symm
  congr 1
  ext x
  constructor
  · rintro ⟨hxs, hx⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    simpa [projIcc_of_mem _ hx] using hxs
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa [projIcc_val] using hy, y.2⟩

section Realization

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- A measurable map whose law has finite second moment is in `L²`. -/
theorem memLp_two_of_hasFiniteMoment_map {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    (hX : Measurable X) (h : HasFiniteMoment 2 (P.map X)) : MemLp X 2 P := by
  have h1 := (hasFiniteMoment_map_iff_memLp_edist hX.aemeasurable 0).1 h
  exact (memLp_congr_enorm hX.aestronglyMeasurable
    (measurable_edist_left.comp hX).aestronglyMeasurable
    (.of_forall fun x ↦ by simp [edist_eq_enorm_sub])).2 h1

end Realization

/-- **Realization of laws.** On a rich probability space, every Borel probability measure on a
standard Borel space is the law of a measurable random variable. -/
theorem IsRichSpace.exists_measurable_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsRichSpace P) {G : Type*}
    [MeasurableSpace G] [StandardBorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] :
    ∃ X : Ω → G, Measurable X ∧ P.map X = μ := by
  obtain ⟨Γ, hΓ, hmap⟩ := hP
  have : Nonempty G := nonempty_of_isProbabilityMeasure μ
  obtain ⟨f, hf, hfμ⟩ := μ.exists_measurable_map_eq
  refine
      ⟨fun ω ↦ f (projIcc (0 : ℝ) 1 zero_le_one (Γ ω)), hf.comp (measurable_projIcc_unit.comp hΓ),
    ?_⟩
  have h1 : (fun ω ↦ f (projIcc (0 : ℝ) 1 zero_le_one (Γ ω))) =
      f ∘ (projIcc (0 : ℝ) 1 zero_le_one ∘ Γ) := rfl
  rw [h1, ← Measure.map_map hf (measurable_projIcc_unit.comp hΓ),
    ← Measure.map_map measurable_projIcc_unit hΓ, hmap, map_projIcc_restrict_volume, hfμ]

/-- **Surjectivity of the law map on a rich space.** On a rich probability space, every
`μ ∈ 𝒫₂(E)` is the law of some `X ∈ L²(P; E)`. -/
theorem exists_memLp_lawOfFun_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P] (hP : IsRichSpace P)
    (μ : WassersteinSpace 2 E) :
    ∃ (X : Ω → E) (hX : MemLp X 2 P), lawOfFun P X hX = μ := by
  obtain ⟨X, hXm, hXμ⟩ := hP.exists_measurable_map_eq ((μ : ProbabilityMeasure E) : Measure E)
  have hX : MemLp X 2 P :=
    memLp_two_of_hasFiniteMoment_map hXm (hXμ ▸ WassersteinSpace.hasFiniteMoment μ)
  refine ⟨X, hX, WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)⟩
  rw [lawOfFun_toMeasure, hXμ]

/-- **Optimal coupling on a rich space.** On a rich probability space, every pair
`μ, ν ∈ 𝒫₂(E)` is the pair of laws of `X, Y ∈ L²(P; E)` with `W₂(μ, ν)² = E‖X - Y‖²`. -/
theorem exists_memLp_lawOfFun_eq_dist {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P] (hP : IsRichSpace P)
    (μ ν : WassersteinSpace 2 E) :
    ∃ (X Y : Ω → E) (hX : MemLp X 2 P) (hY : MemLp Y 2 P),
      lawOfFun P X hX = μ ∧ lawOfFun P Y hY = ν ∧
        dist μ ν ^ 2 = ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  set μ₀ : Measure E := ((μ : ProbabilityMeasure E) : Measure E) with hμ₀
  set ν₀ : Measure E := ((ν : ProbabilityMeasure E) : Measure E) with hν₀
  obtain ⟨π, hπ, hπeq⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 2) two_ne_zero
    ENNReal.ofNat_ne_top μ₀ ν₀ ⟨μ₀.prod ν₀, isCoupling_prod μ₀ ν₀⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨Z, hZm, hZπ⟩ := hP.exists_measurable_map_eq π
  have hXmap : P.map (fun ω ↦ (Z ω).1) = μ₀ := by
    have := hπ.measurePreserving_fst.map_eq
    rw [← this, ← hZπ, Measure.map_map measurable_fst hZm]
    rfl
  have hYmap : P.map (fun ω ↦ (Z ω).2) = ν₀ := by
    have := hπ.measurePreserving_snd.map_eq
    rw [← this, ← hZπ, Measure.map_map measurable_snd hZm]
    rfl
  have hXm : Measurable fun ω ↦ (Z ω).1 := measurable_fst.comp hZm
  have hYm : Measurable fun ω ↦ (Z ω).2 := measurable_snd.comp hZm
  have hX : MemLp (fun ω ↦ (Z ω).1) 2 P :=
    memLp_two_of_hasFiniteMoment_map hXm (hXmap ▸ WassersteinSpace.hasFiniteMoment μ)
  have hY : MemLp (fun ω ↦ (Z ω).2) 2 P :=
    memLp_two_of_hasFiniteMoment_map hYm (hYmap ▸ WassersteinSpace.hasFiniteMoment ν)
  refine ⟨_, _, hX, hY, ?_, ?_, ?_⟩
  · refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    rw [lawOfFun_toMeasure, hXmap]
  · refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    rw [lawOfFun_toMeasure, hYmap]
  · -- the distance is the cost of the optimal coupling
    have hcont : Continuous fun z : E × E ↦ z.1 - z.2 := continuous_fst.sub continuous_snd
    have hW : eLpNorm (fun z : E × E ↦ z.1 - z.2) 2 π =
        wassersteinEDist 2 μ₀ ν₀ := by
      rw [← hπeq, ← eLpNorm_enorm (f := fun z : E × E ↦ z.1 - z.2)
        hcont.aestronglyMeasurable]
      refine eLpNorm_congr_ae (.of_forall fun z ↦ ?_)
      simp only [edist_eq_enorm_sub]
    have hlt : eLpNorm (fun z : E × E ↦ z.1 - z.2) 2 π < ∞ := by
      rw [hW]
      exact lt_top_iff_ne_top.2 (WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)
    have hmem : MemLp (fun z : E × E ↦ z.1 - z.2) 2 π := hlt
    have hint := toReal_eLpNorm_two_sq hmem
    rw [hW] at hint
    rw [WassersteinSpace.dist_def, hint, ← hZπ, integral_map hZm.aemeasurable
      (by exact (hcont.norm.pow 2).aestronglyMeasurable)]

end

end AnalysisBase.Transport
