/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Spectral Theory of Bounded and Compact Self-Adjoint Operators

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Section 6.4: Proposition 6.9, Corollary 6.10, Theorem 6.11, and Theorem 6.12.
-/

namespace AnalysisBase.FunctionalAnalysis

open scoped InnerProductSpace Topology ENNReal
open Set Filter MeasureTheory TopologicalSpace

/-- **Brezis Proposition 6.9 and Corollary 6.10** (p. 165): spectrum bounds and operator norm of a
bounded self-adjoint operator on a nontrivial real Hilbert space. -/
theorem selfAdjoint_spectrum_bounds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) :
    let m := ⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
    let M := ⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
    spectrum ℝ T ⊆ Set.Icc m M ∧
      m ∈ spectrum ℝ T ∧
      M ∈ spectrum ℝ T ∧
      ‖T‖ = max |m| |M| := by
  sorry

/-- **Brezis Theorem 6.11** (p. 167): a separable real Hilbert space admits a countable Hilbert
basis composed of eigenvectors of any compact self-adjoint operator. -/
theorem compact_selfAdjoint_has_hilbertBasis_of_eigenvectors
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (T : H →L[ℝ] H) (hT_compact : IsCompactOperator T) (hT_sa : IsSelfAdjoint T) :
    ∃ (w : Set H) (b : HilbertBasis w ℝ H),
      w.Countable ∧ ⇑b = ((↑) : w → H) ∧
      ∀ u : w, ∃ μ : ℝ, Module.End.HasEigenvector (T : H →ₗ[ℝ] H) μ (b u) := by
  sorry

/-- Every Hilbert–Schmidt operator on a real Hilbert space (a bounded linear operator `T` with
`Summable fun i => ‖T (b i)‖ ^ 2` for some Hilbert basis `b`) is a compact operator. -/
theorem isCompactOperator_of_summable_norm_sq_hilbertBasis
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (h_sum : Summable fun i : ι => ‖T (b i)‖ ^ 2) :
    IsCompactOperator T := by
  sorry

/-- **Brezis Theorem 6.12** (p. 169): a square-integrable kernel `K` on a σ-finite product space
defines a bounded compact Hilbert–Schmidt integral operator on `L²(Ω, μ)` with `‖T‖ ≤ ‖K‖₂`. -/
theorem hilbertSchmidt_integralOperator_isCompactOperator
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (K : Ω × Ω → ℝ) (hK : MemLp K 2 (μ.prod μ)) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      (∀ u : Lp ℝ 2 μ, (T u : Ω → ℝ) =ᵐ[μ] fun x => ∫ y, K (x, y) * (u : Ω → ℝ) y ∂μ) ∧
      ‖T‖ ≤ ‖hK.toLp K‖ ∧
      IsCompactOperator T ∧
      ∀ (w : Set (Lp ℝ 2 μ)) (b : HilbertBasis w ℝ (Lp ℝ 2 μ)),
        Summable fun i : w => ‖T (b i)‖ ^ 2 := by
  sorry

end AnalysisBase.FunctionalAnalysis
