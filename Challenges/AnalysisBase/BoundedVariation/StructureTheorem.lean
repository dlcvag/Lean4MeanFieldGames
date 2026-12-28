/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: the structure theorem for `BV_loc`

Evans–Gariepy, revised edition, Section 5.1, Definition 5.2, Theorem 5.1 and the notation and
remarks that follow it, printed pp. 194–197.

A function `f` is in `BV_loc(U)` when `f ∈ L¹_loc(U)` and, for every open `V ⊂⊂ U`, the
supremum of `∫_V f div φ` over `φ ∈ C¹_c(V; ℝⁿ)` with `|φ| ≤ 1` is finite. Here this is
`MemBV V f` for every open `V` with `closure V` compact and contained in `U` (the library's
`MemBV`, `variation`, `div`, `UnitField`); `bvLoc_iff_memBV` proves the two readings equal.

A *Radon measure on `U`* is a Borel measure `μ` on `ℝⁿ` with `μ (Uᶜ) = 0` that is finite on
every compact subset of `U`. Mathlib's vector measures are finite, so the derivative of a
`BV_loc` function is not stated as a `VectorMeasure` on `U`: it is a positive Radon measure `μ`
with a density `σ`, and `[Df] = σ μ`. On a set `V` with `μ V < ∞` it is the finite vector
measure `(μ.restrict V).withDensityᵥ σ`, see `bvLoc_hasBVGradient`.
Integrability: `f` is integrable on every compact subset of `U`, so `f * div φ` is integrable
on `U` for `φ ∈ C¹_c(U; ℝⁿ)`; and `φ · σ` is `μ`-integrable because `|σ| = 1` `μ`-a.e. and
`μ` is finite on `tsupport φ`. The second fact is the first conjunct of the representation.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

/-- **`BV_loc` in the library's terms** (Evans–Gariepy, Definition 5.2(i), p. 194): `f` is
locally integrable in `U` and has finite supremum `sup ∫_V f div φ` on each open `V ⊂⊂ U` if
and only if `MemBV V f` for each open `V` with compact closure inside `U`. -/
theorem bvLoc_iff_memBV {d : ℕ} {U : Set (E d)} (hU : IsOpen U) (f : E d → ℝ) :
    (LocallyIntegrableOn f U volume ∧
      ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∃ C : ℝ, ∀ φ : UnitField d V, ∫ x in V, f x * div φ.val x ≤ C) ↔
    ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U → MemBV V f := by
  sorry

/-- **Structure theorem for `BV_loc` functions** (Evans–Gariepy, Theorem 5.1, p. 194, with
Remark (iii), p. 197). If `f ∈ BV_loc(U)` there are a Radon measure `μ` on `U` and a
`μ`-measurable `σ` with `|σ| = 1` `μ`-a.e. such that
`∫_U f div φ = -∫ φ · σ dμ` for all `φ ∈ C¹_c(U; ℝⁿ)`, and `μ V` is the variation of `f`
on `V` for every open `V ⊆ U`. The printed remark has `V ⊂⊂ U`; the supremum formula holds
for all open `V ⊆ U` (Definition 1.30 with the density of `C¹_c` in `C_c`). -/
theorem bvLoc_structure {d : ℕ} {U : Set (E d)} (hU : IsOpen U) {f : E d → ℝ}
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U → MemBV V f) :
    ∃ (μ : Measure (E d)) (σ : E d → E d),
      μ Uᶜ = 0 ∧ (∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤) ∧
      AEStronglyMeasurable σ μ ∧ (∀ᵐ x ∂μ, ‖σ x‖ = 1) ∧
      (∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        Integrable (fun x => inner ℝ (φ x) (σ x)) μ ∧
          (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ) ∧
      ∀ V : Set (E d), IsOpen V → V ⊆ U → μ V = variation V f := by
  sorry

/-- **Uniqueness in the structure theorem.** For a locally integrable `f`, two pairs
`(μ, σ)` and `(μ', σ')` as in Theorem 5.1 have `μ = μ'` and `σ = σ'` `μ`-a.e. (so the
variation measure `‖Df‖` and the polar density are determined by `f`). -/
theorem bvLoc_structure_unique {d : ℕ} {U : Set (E d)} (hU : IsOpen U) {f : E d → ℝ}
    (hf : LocallyIntegrableOn f U volume)
    {μ μ' : Measure (E d)} {σ σ' : E d → E d}
    (hμ : μ Uᶜ = 0) (hμK : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hμ' : μ' Uᶜ = 0) (hμK' : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ' K < ⊤)
    (hσm' : AEStronglyMeasurable σ' μ') (hσ' : ∀ᵐ x ∂μ', ‖σ' x‖ = 1)
    (hrep' : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ' x) ∂μ') :
    μ = μ' ∧ σ =ᵐ[μ] σ' := by
  sorry

/-- **Lebesgue decomposition of `[Df]`** (Evans–Gariepy, "More notation", pp. 196–197, with
Theorem 1.31). Let `μ` be a Radon measure on the open set `U` and `σ` a `μ`-measurable function with
`|σ| = 1` `μ`-a.e. There are a Lebesgue-null Borel set `N` and `g ∈ L¹_loc(U; ℝⁿ)` such that
`μ` restricted to `Nᶜ` is absolutely continuous with respect to Lebesgue measure and
`∫_{A ∩ Nᶜ} σ dμ = ∫_A g dx` for every measurable `A` inside a compact subset of `U`. So
`σ μ = ℒⁿ g + σ (μ restricted to N)` is the decomposition into an absolutely continuous and a
singular vector measure, and `g` is the printed `Df`. -/
theorem bvLoc_lebesgue_decomposition {d : ℕ} {U : Set (E d)} (hU : IsOpen U)
    {μ : Measure (E d)} {σ : E d → E d} (hμ : μ Uᶜ = 0)
    (hμK : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1) :
    ∃ (g : E d → E d) (N : Set (E d)), MeasurableSet N ∧ volume N = 0 ∧
      LocallyIntegrableOn g U volume ∧ μ.restrict Nᶜ ≪ volume ∧
      ∀ K : Set (E d), IsCompact K → K ⊆ U → ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
        (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x := by
  sorry

/-- **Agreement with the library's finite BV derivative.** If `(μ, σ)` satisfies the
integration by parts formula of Theorem 5.1 on `U`, then on every open `V ⊆ U` with
`μ V < ∞` and `f` integrable on `V` (for instance `V` bounded with closure in `U`, when
`f ∈ BV_loc(U)`), the finite vector measure `σ μ` restricted to `V` is the `HasBVGradient`
of `f` on `V`, and its total variation is `μ V`. -/
theorem bvLoc_hasBVGradient {d : ℕ} {U : Set (E d)} {f : E d → ℝ}
    {μ : Measure (E d)} {σ : E d → E d}
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    {V : Set (E d)} (hV : IsOpen V) (hVU : V ⊆ U) (hμV : μ V < ⊤)
    (hfV : Integrable f (volume.restrict V)) :
    HasBVGradient V f ((μ.restrict V).withDensityᵥ σ) ∧
      ((μ.restrict V).withDensityᵥ σ).variation univ = μ V := by
  sorry

end AnalysisBase.BoundedVariation
