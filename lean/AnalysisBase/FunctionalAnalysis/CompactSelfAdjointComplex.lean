/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.FunctionalAnalysis.CompactNormal

/-!
# Compact self-adjoint operators on a complex Hilbert space

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Section 11.4, Proposition 11.34 (p. 369): a compact self-adjoint operator `T` on a separable
Hilbert space over `ℂ` has a Hilbert basis composed of eigenvectors of `T`, and the corresponding
eigenvalues are real.

A self-adjoint operator is normal, so the existence of the basis is Proposition 11.36
(`exists_countable_hilbertBasis_eigenvectors`); the eigenvalues are real because
`μ ‖x‖² = ⟪T x, x⟫ = ⟪x, T x⟫ = conj μ ‖x‖²`.
-/

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

universe u

namespace AnalysisBase.FunctionalAnalysis

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An eigenvalue of a self-adjoint operator on a complex Hilbert space is real. -/
private lemma eigenvalue_real_of_adjoint_eq {T : H →L[ℂ] H} (hT : adjoint T = T) {μ : ℂ} {x : H}
    (hx : ‖x‖ = 1) (hμ : T x = μ • x) : ∃ r : ℝ, μ = (r : ℂ) := by
  have h1 : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ := by
    rw [← adjoint_inner_left, hT]
  rw [hμ, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hx] at h1
  simp only [RCLike.ofReal_one, one_pow, mul_one] at h1
  exact ⟨μ.re, Complex.conj_eq_iff_re.1 h1 |>.symm⟩

/-- **Compact self-adjoint operators** (Brezis, Proposition 11.34, p. 369), without separability:
a compact self-adjoint operator `T` (`T* = T`) on a complex Hilbert space `H` has a Hilbert basis
`b` of eigenvectors, with real eigenvalues `μ i` (`T (b i) = μ i • b i`). -/
theorem exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_adjoint_eq {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) (hs : adjoint T = T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (μ : ι → ℝ), ∀ i, T (b i) = (μ i : ℂ) • b i := by
  obtain ⟨ι, b, hb⟩ := exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_normal hT
    (by rw [hs])
  choose c hc using hb
  have hr : ∀ i, ∃ r : ℝ, c i = (r : ℂ) := fun i =>
    eigenvalue_real_of_adjoint_eq hs (b.orthonormal.1 i) (hc i)
  choose r hr using hr
  exact ⟨ι, b, r, fun i => by rw [hc i, hr i]⟩

/-- **Compact self-adjoint operators** (Brezis, Proposition 11.34, p. 369): let `H` be a
separable Hilbert space over `ℂ` and `T` a compact self-adjoint operator (`T* = T`). Then there
is a Hilbert basis, indexed by a countable type, composed of eigenvectors of `T`, and the
corresponding eigenvalues are real. -/
theorem exists_countable_hilbertBasis_eigenvectors_of_adjoint_eq
    [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) (hs : adjoint T = T) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (μ : ι → ℝ),
      ∀ i, T (b i) = (μ i : ℂ) • b i := by
  obtain ⟨ι, hι, b, hb⟩ := exists_countable_hilbertBasis_eigenvectors hT (by rw [hs])
  choose c hc using hb
  have hr : ∀ i, ∃ r : ℝ, c i = (r : ℂ) := fun i =>
    eigenvalue_real_of_adjoint_eq hs (b.orthonormal.1 i) (hc i)
  choose r hr using hr
  exact ⟨ι, hι, b, r, fun i => by rw [hc i, hr i]⟩

end AnalysisBase.FunctionalAnalysis
