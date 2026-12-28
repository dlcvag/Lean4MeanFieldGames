/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Annihilator Dimensions, Separability of Sequence Spaces, and the Dual of `c`

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Chapter 11: Propositions 11.13, 11.14, 11.16, and 11.20.
-/

open Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis Proposition 11.13** (p. 355): dimension and codimension of a closed subspace `M` and
its annihilator `Mperp`. -/
theorem annihilator_finiteDimensional_and_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : Submodule ℝ E) (hM : IsClosed (M : Set E))
    (Mperp : Submodule ℝ (StrongDual ℝ E))
    (hMperp : ∀ f : StrongDual ℝ E, f ∈ Mperp ↔ ∀ x ∈ M, f x = 0) :
    ((FiniteDimensional ℝ M ↔ FiniteDimensional ℝ (StrongDual ℝ E ⧸ Mperp)) ∧
      Module.finrank ℝ M = Module.finrank ℝ (StrongDual ℝ E ⧸ Mperp)) ∧
    ((FiniteDimensional ℝ (E ⧸ M) ↔ FiniteDimensional ℝ Mperp) ∧
      Module.finrank ℝ (E ⧸ M) = Module.finrank ℝ Mperp) := by
  sorry

/-- **Brezis Proposition 11.14** (p. 356): dimension and codimension of a closed dual subspace `N`
and its preannihilator `Nperp`. -/
theorem preannihilator_finiteDimensional_and_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (N : Submodule ℝ (StrongDual ℝ E)) (hN : IsClosed (N : Set (StrongDual ℝ E)))
    (Nperp : Submodule ℝ E)
    (hNperp : ∀ x : E, x ∈ Nperp ↔ ∀ f ∈ N, f x = 0) :
    ((FiniteDimensional ℝ N ↔ FiniteDimensional ℝ (E ⧸ Nperp)) ∧
      Module.finrank ℝ N = Module.finrank ℝ (E ⧸ Nperp)) ∧
    (FiniteDimensional ℝ (StrongDual ℝ E ⧸ N) →
      FiniteDimensional ℝ Nperp ∧
        Module.finrank ℝ Nperp ≤ Module.finrank ℝ (StrongDual ℝ E ⧸ N)) := by
  sorry

/-- **Brezis Proposition 11.16** (p. 358): the sequence spaces `ℓ^p` (`1 ≤ p < ∞`), `c₀`, and `c`
are separable. -/
theorem separableSpace_lp_and_c0_and_c
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) p) ∧
      TopologicalSpace.SeparableSpace
        {x : lp (fun _ : ℕ => ℝ) ⊤ // Tendsto (fun n : ℕ => x n) atTop (𝓝 0)} ∧
      TopologicalSpace.SeparableSpace
        {x : lp (fun _ : ℕ => ℝ) ⊤ // ∃ l : ℝ, Tendsto (fun n : ℕ => x n) atTop (𝓝 l)} := by
  sorry

/-- **Brezis Proposition 11.20** (p. 359): unique isometric representation of `StrongDual ℝ C`
for the subspace `C ⊆ ℓ^∞` of convergent real sequences by `ℓ^1 × ℝ`. -/
theorem convergentSequences_strongDual_representation
    (C : Submodule ℝ (lp (fun _ : ℕ => ℝ) ⊤))
    (hC : ∀ x : lp (fun _ : ℕ => ℝ) ⊤,
      x ∈ C ↔ ∃ l : ℝ, Tendsto (fun n : ℕ => x n) atTop (𝓝 l))
    (φ : StrongDual ℝ C) :
    ∃ u : lp (fun _ : ℕ => ℝ) 1, ∃ l₀ : ℝ,
      (∀ (x : C) (l : ℝ),
        Tendsto (fun n : ℕ => (x : lp (fun _ : ℕ => ℝ) ⊤) n) atTop (𝓝 l) →
        φ x = (∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k) + l₀ * l) ∧
      ‖u‖ + |l₀| = ‖φ‖ ∧
      ∀ (u' : lp (fun _ : ℕ => ℝ) 1) (l₀' : ℝ),
        (∀ (x : C) (l : ℝ),
          Tendsto (fun n : ℕ => (x : lp (fun _ : ℕ => ℝ) ⊤) n) atTop (𝓝 l) →
          φ x = (∑' k : ℕ, u' k * (x : lp (fun _ : ℕ => ℝ) ⊤) k) + l₀' * l) →
        u' = u ∧ l₀' = l₀ := by
  sorry

end AnalysisBase.FunctionalAnalysis
