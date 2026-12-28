/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.ActionConjugateBridge
import AnalysisBase.Convex.ActionConjugateEquality
import AnalysisBase.Convex.ActionConjugateMeasurable
import AnalysisBase.Convex.ActionConjugateSingular

/-!
# The conjugate of an integral functional against signed measures: the plan statements

The three statements of group G8 of `docs/GR_VARIATIONAL_PLAN.md` that concern the integral
functional `J(u) = ∫ j(x, u(x)) dμ` on `C(K, ℝⁿ)` and functionals `ℓ` represented by signed
measures `ν i` (paper lines 1255–1262), with the plan's hypotheses: `j · z` a.e. strongly
measurable, `j x` continuous for a.e. `x`, and integrable domination on every ball. A null-set
modification (`exists_measurable_modification`) reduces them to the jointly measurable versions
of `ActionConjugateEquality` and `ActionConjugateSingular`.

* `conjugate_continuous_integral_of_absolutelyContinuous`: `J*(ℓ) = ∫ j*(x, dν/dμ) dμ` when all
  `ν i` are absolutely continuous.
* `finite_conjugate_excludes_singular_part`: `J*(ℓ) < ∞` forces `(ν i).singularPart μ = 0`.
* `finite_integral_conjugate_iff`: `J*(ℓ) < ∞` iff all `ν i` are absolutely continuous and the
  integral of the pointwise conjugate is finite.

Convexity of `j x` (the hypothesis `hjconv` of the plan) is not needed by any of the three.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AnalysisBase.Convex

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
/-- Absolute continuity of a signed measure with respect to a positive measure, in the form used
by Mathlib's Radon–Nikodym theorem, is absolute continuity of its total variation. -/
theorem vectorAbsolutelyContinuous_iff (μ : Measure K) (σ : SignedMeasure K) :
    σ ≪ᵥ μ.toENNRealVectorMeasure ↔ σ.totalVariation ≪ μ := by
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]

/-- The singular part of an absolutely continuous signed measure vanishes, and conversely. -/
theorem singularPart_eq_zero_iff (μ : Measure K) [IsFiniteMeasure μ] (σ : SignedMeasure K) :
    σ.singularPart μ = 0 ↔ σ ≪ᵥ μ.toENNRealVectorMeasure := by
  constructor
  · intro h
    have h1 := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := σ) (μ := μ)
    rw [h, zero_add] at h1
    rw [← h1]
    exact Measure.withDensityᵥ_absolutelyContinuous _ _
  · intro h
    have h1 := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := σ) (μ := μ)
    have h2 := SignedMeasure.withDensityᵥ_rnDeriv_eq σ μ h
    rw [h2] at h1
    exact (add_eq_right.mp h1)

section Euclidean

variable {n : ℕ}

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
/-- The density vector of a tuple of signed measures is measurable. -/
theorem measurable_densityVector (μ : Measure K) (ν : Fin n → SignedMeasure K) :
    Measurable (fun x => (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x) :
      EuclideanSpace ℝ (Fin n))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp ?_
  exact measurable_pi_iff.mpr fun i => SignedMeasure.measurable_rnDeriv _ _

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
/-- The density vector of a tuple of signed measures is integrable. -/
theorem integrable_densityVector (μ : Measure K) (ν : Fin n → SignedMeasure K) :
    Integrable (fun x => (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x) :
      EuclideanSpace ℝ (Fin n))) μ := by
  have : (fun x => (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x) : EuclideanSpace ℝ (Fin n))) =
      fun x => ∑ i, (ν i).rnDeriv μ x • EuclideanSpace.single i (1 : ℝ) := by
    funext x
    ext k
    simp [Pi.single_apply]
  rw [this]
  exact integrable_finsetSum _ fun i _ =>
    (SignedMeasure.integrable_rnDeriv (ν i) μ).smul_const _

/-- **The conjugate formula, joint-measurability version.** -/
theorem conjugate_continuous_integral_eq_of_measurable (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → EuclideanSpace ℝ (Fin n) → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x)
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n))) (ν : Fin n → SignedMeasure K)
    (hν : ∀ u : C(K, EuclideanSpace ℝ (Fin n)), ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i))
    (habs : ∀ i, ν i ≪ᵥ μ.toENNRealVectorMeasure) :
    conjugate (fun u : C(K, EuclideanSpace ℝ (Fin n)) => ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ =
      erealIntegral μ (fun x => conjugate (fun z => (j x z : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x)))) := by
  refine conjugate_continuous_integral_eq μ j hj hcont hbound ℓ _
    (measurable_densityVector μ ν) (integrable_densityVector μ ν) fun u => ?_
  rw [hν u, pairing_eq_integral_inner n μ ν habs u]

omit [BorelSpace K] in
/-- The functional `J` only depends on `j` up to a null set of base points. -/
theorem conjugate_integral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure K) (j j' : K → E → ℝ) (h : ∀ᵐ x ∂μ, j' x = j x)
    (ℓ : StrongDual ℝ C(K, E)) :
    conjugate (fun u : C(K, E) => ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ =
      conjugate (fun u : C(K, E) => ((∫ x, j' x (u x) ∂μ : ℝ) : EReal)) ℓ := by
  have : ∀ u : C(K, E), ∫ x, j x (u x) ∂μ = ∫ x, j' x (u x) ∂μ := fun u =>
    integral_congr_ae (h.mono fun x hx => by change j x (u x) = j' x (u x); rw [hx])
  simp only [conjugate, this]

/-- **Conjugation of an integral functional against an absolutely continuous functional**
(paper lines 1255–1262; plan `conjugate_continuous_integral_of_absolutelyContinuous`). For a finite
measure on a compact metric space, a Carathéodory integrand `j` with integrable domination on
bounded balls, and a functional `ℓ` represented by signed measures `ν i` with
`|ν i| ≪ μ`, the conjugate of `J(u) = ∫ j(x, u(x)) dμ` at `ℓ` is the extended integral of the
pointwise conjugate at the density `dν/dμ`. Convexity of `j x`, a hypothesis of the plan, is not
needed. -/
theorem conjugate_continuous_integral_of_absolutelyContinuous (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → EuclideanSpace ℝ (Fin n) → ℝ)
    (hjmeas : ∀ z, AEStronglyMeasurable (fun x => j x z) μ)
    (hjcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hjdom : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → |j x z| ≤ b x)
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n))) (ν : Fin n → SignedMeasure K)
    (hν : ∀ u : C(K, EuclideanSpace ℝ (Fin n)), ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i))
    (habs : ∀ i, (ν i).totalVariation ≪ μ) :
    conjugate (fun u : C(K, EuclideanSpace ℝ (Fin n)) => ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ =
      erealIntegral μ (fun x => conjugate (fun z => (j x z : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x)))) := by
  obtain ⟨j', hj'm, hj'c, hj'ae⟩ := exists_measurable_modification μ j hjmeas hjcont
  have hbound' : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j' x z‖ ≤ b x := by
    intro R hR
    obtain ⟨b, hb, hbd⟩ := hjdom R hR
    refine ⟨b, hb, ?_⟩
    filter_upwards [hbd, hj'ae] with x hx hx'
    intro z hz
    rw [hx', Real.norm_eq_abs]
    exact hx z hz
  rw [conjugate_integral_congr μ j j' hj'ae ℓ,
    conjugate_continuous_integral_eq_of_measurable μ j' hj'm (Eventually.of_forall hj'c) hbound'
      ℓ ν hν fun i => (vectorAbsolutelyContinuous_iff μ (ν i)).mpr (habs i)]
  refine erealIntegral_congr_ae ?_
  filter_upwards [hj'ae] with x hx
  simp only [hx]

/-- **Finiteness of the conjugate excludes singular parts** (paper lines 1255–1262; plan
`finite_conjugate_excludes_singular_part`). If `J*(ℓ) < ∞`, then `ν i` has no singular part
with respect to `μ`, for each coordinate `i`. Neither convexity nor superlinearity of `j` is
used: only the integrable domination on bounded balls `hjdom`. -/
theorem finite_conjugate_excludes_singular_part (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → EuclideanSpace ℝ (Fin n) → ℝ)
    (hjmeas : ∀ z, AEStronglyMeasurable (fun x => j x z) μ)
    (hjcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hjdom : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → |j x z| ≤ b x)
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n))) (ν : Fin n → SignedMeasure K)
    (hν : ∀ u : C(K, EuclideanSpace ℝ (Fin n)), ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i))
    (hfinite : conjugate (fun u : C(K, EuclideanSpace ℝ (Fin n)) =>
      ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ < ⊤) :
    ∀ i, (ν i).singularPart μ = 0 := by
  obtain ⟨j', hj'm, hj'c, hj'ae⟩ := exists_measurable_modification μ j hjmeas hjcont
  have hbound' : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j' x z‖ ≤ b x := by
    intro R hR
    obtain ⟨b, hb, hbd⟩ := hjdom R hR
    refine ⟨b, hb, ?_⟩
    filter_upwards [hbd, hj'ae] with x hx hx'
    intro z hz
    rw [hx', Real.norm_eq_abs]
    exact hx z hz
  rw [conjugate_integral_congr μ j j' hj'ae ℓ] at hfinite
  intro i
  exact (singularPart_eq_zero_iff μ (ν i)).mpr
    (absolutelyContinuous_of_conjugate_lt_top n μ j' hj'm (Eventually.of_forall hj'c) hbound'
      ℓ ν hν hfinite i)

/-- **The finiteness criterion** (paper line 1262; plan `finite_integral_conjugate_iff`): `J*(ℓ)`
is finite exactly when every `ν i` is absolutely continuous with respect to `μ` and the integral
of the pointwise conjugate at the density `dν/dμ` is finite. -/
theorem finite_integral_conjugate_iff (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → EuclideanSpace ℝ (Fin n) → ℝ)
    (hjmeas : ∀ z, AEStronglyMeasurable (fun x => j x z) μ)
    (hjcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hjdom : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → |j x z| ≤ b x)
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n))) (ν : Fin n → SignedMeasure K)
    (hν : ∀ u : C(K, EuclideanSpace ℝ (Fin n)), ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i)) :
    conjugate (fun u : C(K, EuclideanSpace ℝ (Fin n)) => ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ <
        ⊤ ↔
      (∀ i, (ν i).totalVariation ≪ μ) ∧
        erealIntegral μ (fun x => conjugate (fun z => (j x z : EReal))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x)))) < ⊤ := by
  constructor
  · intro hfin
    have hsing := finite_conjugate_excludes_singular_part μ j hjmeas hjcont hjdom ℓ ν hν hfin
    have habs : ∀ i, (ν i).totalVariation ≪ μ := fun i =>
      (vectorAbsolutelyContinuous_iff μ (ν i)).mp ((singularPart_eq_zero_iff μ (ν i)).mp (hsing i))
    refine ⟨habs, ?_⟩
    rw [← conjugate_continuous_integral_of_absolutelyContinuous μ j hjmeas hjcont hjdom ℓ ν hν
      habs]
    exact hfin
  · rintro ⟨habs, hlt⟩
    rwa [conjugate_continuous_integral_of_absolutelyContinuous μ j hjmeas hjcont hjdom ℓ ν hν
      habs]

end Euclidean

end AnalysisBase.Convex
