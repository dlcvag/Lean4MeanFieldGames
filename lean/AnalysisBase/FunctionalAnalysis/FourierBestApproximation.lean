/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.HilbertBasisCountable

/-!
# Best approximation by Fourier partial sums, and the separable Hilbert space

Following Friedman, *Foundations of Modern Analysis* (Dover 1982), Section 6.4 (pp. 213-216), for
a Hilbert space `E` over `ℝ` or `ℂ` (`RCLike 𝕜`):

* `norm_sub_sum_sq` (Theorem 6.4.2, p. 213, the identity in its proof): for an orthonormal family
  `v`, a finite set `s` of indices and any scalars `l i`, with Fourier coefficients
  `c i = ⟪v i, x⟫` (the book's `(x, x_i)`),
  `‖x - ∑ l i • v i‖² = ‖x‖² - ∑ ‖c i‖² + ∑ ‖c i - l i‖²`.
* `norm_sub_sum_le`, `norm_sub_sum_eq_iff` (Theorem 6.4.2): `‖x - ∑ c i • v i‖ ≤ ‖x - ∑ l i • v i‖`,
  with equality iff `l i = c i` for all `i ∈ s`. The minimum value is
  `‖x - ∑ c i • v i‖² = ‖x‖² - ∑ ‖c i‖²` (`norm_sub_sum_fourier_sq`).
* `nonempty_linearIsometryEquiv_of_separable` (Theorem 6.4.8, p. 216): any two infinite-dimensional
  separable Hilbert spaces are isometrically isomorphic.

Friedman's inner product is linear in the first variable, Mathlib's is conjugate linear in the
first, so the book's `(x, x_i)` is `⟪v i, x⟫` below. The book states Theorem 6.4.2 for an
orthonormal sequence `x_1, …, x_m` and the first `m` terms; the statement here is for any finite
set of indices of any orthonormal family, which contains the book's case (`s = {1, …, m}`).
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

section FourierBestApproximation

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {v : ι → E}

private lemma inner_sub_sum_right (hv : Orthonormal 𝕜 v) (x : E) (s : Finset ι) {i : ι}
    (hi : i ∈ s) : ⟪v i, x - ∑ j ∈ s, ⟪v j, x⟫_𝕜 • v j⟫_𝕜 = 0 := by
  rw [inner_sub_right, hv.inner_right_sum (fun j => ⟪v j, x⟫_𝕜) hi, sub_self]

private lemma inner_sub_sum_sum (hv : Orthonormal 𝕜 v) (x : E) (s : Finset ι) (d : ι → 𝕜) :
    ⟪x - ∑ j ∈ s, ⟪v j, x⟫_𝕜 • v j, ∑ i ∈ s, d i • v i⟫_𝕜 = 0 := by
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [inner_smul_right, inner_eq_zero_symm.1 (inner_sub_sum_right hv x s hi), mul_zero]

private lemma norm_sq_sum (hv : Orthonormal 𝕜 v) (d : ι → 𝕜) (s : Finset ι) :
    ‖∑ i ∈ s, d i • v i‖ ^ 2 = ∑ i ∈ s, ‖d i‖ ^ 2 := by
  have h1 : ((‖∑ i ∈ s, d i • v i‖ ^ 2 : ℝ) : 𝕜) = ((∑ i ∈ s, ‖d i‖ ^ 2 : ℝ) : 𝕜) := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (∑ i ∈ s, d i • v i)
    push_cast
    rw [← this, hv.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.conj_mul]
  exact_mod_cast h1

/-- Friedman, Theorem 6.4.2 (p. 213), the identity in the proof: for an orthonormal family `v`, a
finite set `s` of indices and scalars `l i`,
`‖x - ∑ l i • v i‖² = ‖x‖² - ∑ |(x, x_i)|² + ∑ |(x, x_i) - l i|²`. -/
theorem norm_sub_sum_sq (hv : Orthonormal 𝕜 v) (x : E) (s : Finset ι) (l : ι → 𝕜) :
    ‖x - ∑ i ∈ s, l i • v i‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 + ∑ i ∈ s, ‖⟪v i, x⟫_𝕜 - l i‖ ^ 2 := by
  set y : E := x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i with hy
  have e1 : x = y + ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i := by simp [hy]
  have e2 : x - ∑ i ∈ s, l i • v i = y + ∑ i ∈ s, (⟪v i, x⟫_𝕜 - l i) • v i := by
    simp only [hy, sub_smul, Finset.sum_sub_distrib]
    abel
  have p1 : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
    conv_lhs => rw [e1]
    rw [norm_add_sq (𝕜 := 𝕜), inner_sub_sum_sum hv x s _, norm_sq_sum hv]
    simp
  have p2 : ‖x - ∑ i ∈ s, l i • v i‖ ^ 2 = ‖y‖ ^ 2 + ∑ i ∈ s, ‖⟪v i, x⟫_𝕜 - l i‖ ^ 2 := by
    rw [e2, norm_add_sq (𝕜 := 𝕜), inner_sub_sum_sum hv x s _, norm_sq_sum hv]
    simp
  linarith

/-- Friedman, Theorem 6.4.2 (p. 213): the minimum value. The distance from `x` to the Fourier
partial sum `∑ (x, x_i) x_i` satisfies `‖x - ∑ c i • v i‖² = ‖x‖² - ∑ |c i|²`. -/
theorem norm_sub_sum_fourier_sq (hv : Orthonormal 𝕜 v) (x : E) (s : Finset ι) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have := norm_sub_sum_sq hv x s (fun i => ⟪v i, x⟫_𝕜)
  simpa using this

/-- Friedman, Theorem 6.4.2 (p. 213): among all combinations `∑ l i • v i` of an orthonormal family
over a finite index set `s`, the Fourier partial sum `∑ (x, x_i) • v i` is the closest to `x`. -/
theorem norm_sub_sum_le (hv : Orthonormal 𝕜 v) (x : E) (s : Finset ι) (l : ι → 𝕜) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i‖ ≤ ‖x - ∑ i ∈ s, l i • v i‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sum_fourier_sq hv x s, norm_sub_sum_sq hv x s l]
  have : 0 ≤ ∑ i ∈ s, ‖⟪v i, x⟫_𝕜 - l i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

/-- Friedman, Theorem 6.4.2 (p. 213): the Fourier partial sum is the *only* minimizer, that is,
`‖x - ∑ l i • v i‖ = ‖x - ∑ (x, x_i) • v i‖` if and only if `l i = (x, x_i)` for all `i ∈ s`. -/
theorem norm_sub_sum_eq_iff (hv : Orthonormal 𝕜 v) (x : E) (s : Finset ι) (l : ι → 𝕜) :
    ‖x - ∑ i ∈ s, l i • v i‖ = ‖x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i‖ ↔ ∀ i ∈ s, l i = ⟪v i, x⟫_𝕜 := by
  have key : ‖x - ∑ i ∈ s, l i • v i‖ = ‖x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i‖ ↔
      ‖x - ∑ i ∈ s, l i • v i‖ ^ 2 = ‖x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i‖ ^ 2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.trans ⟨fun h => h.elim id fun h => by
      have := norm_nonneg (x - ∑ i ∈ s, l i • v i)
      have := norm_nonneg (x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i)
      linarith [h], Or.inl⟩).symm
  rw [key, norm_sub_sum_fourier_sq hv x s, norm_sub_sum_sq hv x s l]
  have hnn : ∀ i ∈ s, 0 ≤ ‖⟪v i, x⟫_𝕜 - l i‖ ^ 2 := fun i _ => by positivity
  rw [show ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 + ∑ i ∈ s, ‖⟪v i, x⟫_𝕜 - l i‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 ↔ ∑ i ∈ s, ‖⟪v i, x⟫_𝕜 - l i‖ ^ 2 = 0 by
    constructor <;> intro h <;> linarith, Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine forall₂_congr fun i hi => ?_
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

end FourierBestApproximation

section SeparableHilbert

universe u

variable {𝕜 : Type*} [RCLike 𝕜]

/-- An infinite-dimensional separable Hilbert space has a Hilbert basis indexed by a countably
infinite type. -/
private theorem exists_countable_infinite_hilbertBasis (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    ∃ (ι : Type u) (_ : Countable ι) (_ : Infinite ι), Nonempty (HilbertBasis ι 𝕜 E) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis 𝕜 E
  have hon : Orthonormal 𝕜 ((↑) : w → E) := hb ▸ b.orthonormal
  have hcount : Countable w := (countable_of_orthonormal_set hon).to_subtype
  refine ⟨w, hcount, ?_, ⟨b⟩⟩
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := hfin
  apply hE
  have hspan : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range b)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range b)
  have hcl : IsClosed (Submodule.span 𝕜 (Set.range b) : Set E) :=
    Submodule.closed_of_finiteDimensional _
  have htop : Submodule.span 𝕜 (Set.range b) = ⊤ := by
    have := b.dense_span
    rwa [hcl.submodule_topologicalClosure_eq] at this
  rw [htop] at hspan
  exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := 𝕜) (M := E))

/-- Friedman, Theorem 6.4.8 (p. 216): any two infinite-dimensional separable Hilbert spaces (over
the same `𝕜 = ℝ` or `ℂ`) are isometrically isomorphic. Infinite-dimensional is stated as
`¬ FiniteDimensional 𝕜 E`. -/
theorem nonempty_linearIsometryEquiv_of_separable (E F : Type u) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] (hE : ¬ FiniteDimensional 𝕜 E)
    (hF : ¬ FiniteDimensional 𝕜 F) : Nonempty (E ≃ₗᵢ[𝕜] F) := by
  obtain ⟨ι₁, _, _, ⟨b₁⟩⟩ := exists_countable_infinite_hilbertBasis (𝕜 := 𝕜) E hE
  obtain ⟨ι₂, _, _, ⟨b₂⟩⟩ := exists_countable_infinite_hilbertBasis (𝕜 := 𝕜) F hF
  obtain ⟨σ⟩ : Nonempty (ι₁ ≃ ι₂) := nonempty_equiv_of_countable
  let b₃ : HilbertBasis ι₁ 𝕜 F :=
    HilbertBasis.mk (v := fun i => b₂ (σ i)) (b₂.orthonormal.comp σ σ.injective) (by
      have hr : Set.range (fun i => b₂ (σ i)) = Set.range b₂ :=
        σ.surjective.range_comp b₂
      rw [hr]
      exact (b₂.dense_span).ge)
  exact ⟨b₁.repr.trans b₃.repr.symm⟩

end SeparableHilbert

end AnalysisBase.FunctionalAnalysis
