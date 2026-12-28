/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import NumericsBase.Spec.Schemes.MonotoneSchemes

/-!
# Challenge: convergence of monotone approximation schemes

Targets from `NumericsBase.Schemes.MonotoneSchemes`, for Theorem 3.16 (`chapter3-HJ.tex`, lines
861–867) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NumericsBase.Schemes

/-- **Theorem 3.16** (`thm:monotone approximation`, Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter3-HJ.tex`, lines 861–890):

If `(X_k, M_k)` is a locally finite, dense, local, monotone, and consistent approximation scheme
for `F(x, u, Du) = 0` in an open set `U ⊆ ℝⁿ`, `u_k` solves `M_k u_k = 0` on `X_k ∩ U`, and
`u_k ∘ π_k` converges locally uniformly in `U` to a continuous function `u`, then `u` is a static
viscosity solution of `F(x, u, Du) = 0` in `U`. The maps `π_k` are also assumed to reach every
point of `X_k ∩ U` (`hπ_onto`), which the book's proof uses without stating it. -/
theorem monotoneScheme_limit_isStaticViscositySolution {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {M : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hfin : ∀ k, IsLocallyFiniteSet (X k))
    (hloc : IsLocalScheme U X M)
    (hmono : IsMonotoneScheme U X M)
    (hcons : IsConsistentScheme U F X M)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hπ : ∀ k, ∀ x ∈ U, π k x ∈ X k ∩ U ∧ dist (π k x) x < δ k)
    (hπ_onto : ∀ k, ∀ z ∈ X k ∩ U, ∃ x ∈ U, π k x = z)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ k, ∀ x ∈ X k ∩ U, M k (uSeq k) x = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    (hloc_unif : ∀ K ⊆ U, IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uSeq k (π k x) - u x| < ε) :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution U F u := by
  sorry

end NumericsBase.Schemes

end
