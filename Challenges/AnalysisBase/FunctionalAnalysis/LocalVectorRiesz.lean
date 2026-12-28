/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the Riesz representation theorem with a polar density

Evans–Gariepy, revised edition, Section 1.8, Theorem 1.38 and Definition 1.30, printed
pp. 59–63: a linear functional on `C_c(ℝⁿ; ℝᵐ)` that is bounded on each compact set is
`f ↦ ∫ f · σ dμ` for a Radon measure `μ` and a `μ`-measurable `σ` with `|σ| = 1` `μ`-a.e.,
and `μ(V)` is the supremum of `L f` over `|f| ≤ 1`, `spt f ⊆ V` for open `V`.

Three contracts. The first is the theorem as printed, on `ℝⁿ`. The second is the uniqueness
of `(μ, σ)`, which the book uses without stating it. The third is the same theorem on any
second countable locally compact Hausdorff space, for instance an open subset of `ℝⁿ` with
its subspace topology: the book applies Theorem 1.38 to an open set `U` in the proof of
Theorem 5.1 (printed p. 195), where its statement is for `ℝⁿ`.

A *Radon measure* on a locally compact second countable Hausdorff space is a Borel measure
that is finite on compact sets, equivalently (there) a regular one: `μ.Regular`. Borel
regularity in the sense of the book holds for every Mathlib measure.
The integrals of `f · σ` are not junk values: the first conjunct of each representation says
`f · σ` is integrable.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

/-- The Euclidean space `ℝ^d`. -/
local notation "𝔼 " d:max => EuclideanSpace ℝ (Fin d)

/-- **Riesz representation theorem** (Evans–Gariepy, Theorem 1.38 and Definition 1.30,
pp. 59–60). Let `L : C_c(ℝⁿ; ℝᵐ) → ℝ` be linear with `sup {L f | |f| ≤ 1, spt f ⊆ K} < ∞`
for each compact `K`. Then there are a Radon measure `μ` and a `μ`-measurable `σ` with
`|σ| = 1` `μ`-a.e. such that `L f = ∫ f · σ dμ` for all `f`, and `μ V` is the supremum of
`L g` over `g` with `|g| ≤ 1` and `spt g ⊆ V` for every open `V`. -/
theorem riesz_representation_radon {n m : ℕ} (L : C_c(𝔼 n, 𝔼 m) →ₗ[ℝ] ℝ)
    (hL : ∀ K : Set (𝔼 n), IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(𝔼 n, 𝔼 m),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : 𝔼 n → 𝔼 m) ⊆ K → L f ≤ C) :
    ∃ (μ : Measure (𝔼 n)) (σ : 𝔼 n → 𝔼 m),
      μ.Regular ∧ AEStronglyMeasurable σ μ ∧ (∀ᵐ x ∂μ, ‖σ x‖ = 1) ∧
      (∀ f : C_c(𝔼 n, 𝔼 m),
        Integrable (fun x => inner ℝ (f x) (σ x)) μ ∧
          L f = ∫ x, inner ℝ (f x) (σ x) ∂μ) ∧
      ∀ V : Set (𝔼 n), IsOpen V →
        μ V = ⨆ g : {g : C_c(𝔼 n, 𝔼 m) // (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : 𝔼 n → 𝔼 m) ⊆ V},
          ENNReal.ofReal (L g) := by
  sorry

/-- **Uniqueness in the Riesz representation theorem.** If `(μ, σ)` and `(μ', σ')` both
represent `L` as in Theorem 1.38, with `μ, μ'` finite on compact sets and `|σ| = 1`
`μ`-a.e., `|σ'| = 1` `μ'`-a.e., then `μ = μ'` and `σ = σ'` `μ`-a.e. No local bound on `L` is
assumed: it follows from the representation. -/
theorem riesz_representation_unique {n m : ℕ} (L : C_c(𝔼 n, 𝔼 m) →ₗ[ℝ] ℝ)
    {μ μ' : Measure (𝔼 n)} {σ σ' : 𝔼 n → 𝔼 m}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts μ']
    (hσ : AEStronglyMeasurable σ μ) (hσ1 : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hL : ∀ f : C_c(𝔼 n, 𝔼 m), L f = ∫ x, inner ℝ (f x) (σ x) ∂μ)
    (hσ' : AEStronglyMeasurable σ' μ') (hσ1' : ∀ᵐ x ∂μ', ‖σ' x‖ = 1)
    (hL' : ∀ f : C_c(𝔼 n, 𝔼 m), L f = ∫ x, inner ℝ (f x) (σ' x) ∂μ') :
    μ = μ' ∧ σ =ᵐ[μ] σ' := by
  sorry

/-- **Riesz representation theorem on a locally compact space.** The statement of
`riesz_representation_radon` with `ℝⁿ` replaced by a second countable locally compact
Hausdorff space `X`; for `X = ↥U` with `U ⊆ ℝⁿ` open it is the form used for Theorem 5.1. -/
theorem riesz_representation_radon_locallyCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} (L : C_c(X, 𝔼 m) →ₗ[ℝ] ℝ)
    (hL : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(X, 𝔼 m),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : X → 𝔼 m) ⊆ K → L f ≤ C) :
    ∃ (μ : Measure X) (σ : X → 𝔼 m),
      μ.Regular ∧ AEStronglyMeasurable σ μ ∧ (∀ᵐ x ∂μ, ‖σ x‖ = 1) ∧
      (∀ f : C_c(X, 𝔼 m),
        Integrable (fun x => inner ℝ (f x) (σ x)) μ ∧
          L f = ∫ x, inner ℝ (f x) (σ x) ∂μ) ∧
      ∀ V : Set X, IsOpen V →
        μ V = ⨆ g : {g : C_c(X, 𝔼 m) // (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : X → 𝔼 m) ⊆ V},
          ENNReal.ofReal (L g) := by
  sorry

end AnalysisBase.FunctionalAnalysis
