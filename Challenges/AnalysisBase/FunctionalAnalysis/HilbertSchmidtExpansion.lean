/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.HilbertSchmidtKernel

/-!
# Challenge: the Hilbert–Schmidt expansion theorem

Target for `AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion`: a Hermitian-symmetric kernel
`K ∈ L²(μ × μ)` with uniformly square-integrable sections has an orthonormal system of
eigenfunctions along which the integral operator `hilbertSchmidtOperator μ μ K hK` expands, with
absolutely and uniformly convergent series (Friedman, *Foundations of Modern Analysis*,
Theorem 6.9.1).
-/

namespace AnalysisBase.FunctionalAnalysis

open scoped InnerProductSpace Topology ComplexConjugate ENNReal
open MeasureTheory Filter Set

/-- **Friedman Theorem 6.9.1 (p. 238), the Hilbert–Schmidt expansion theorem**
(`Hilbert-Schmidt-Expansion`):
Let `(X, μ)` be a `σ`-finite measure space, let `K ∈ L²(μ × μ)` be a Hermitian-symmetric kernel
satisfying the uniform `L²`-section bound `∀ x, MemLp (fun y => K (x, y)) 2 μ` and
`∃ C : ℝ, ∀ x, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ≤ C` (eq. (6.9.2)), and let
`A = hilbertSchmidtOperator μ μ K hK`.

Then there exist an index set `S ⊆ ℕ` (either `S = {0, ..., N - 1}` or `S = ℕ`), non-zero real
eigenvalues `lam : S → ℝ` ordered with `|lam m| ≥ |lam n|` for `m ≤ n`, and orthonormal
eigenfunctions `φ : S → X → 𝕜` (`hφ : ∀ m, MemLp (φ m) 2 μ`) satisfying the pointwise integral
eigenvalue equation `∫ y, K (x, y) * φ m y ∂μ = (lam m : 𝕜) * φ m x` at every `x : X`, such that
for every `g ∈ L²(μ)`, setting `f = A g` and `c m = ⟪(hφ m).toLp (φ m), f⟫_𝕜`:
1. `∑ m, ‖c m * φ m x‖` is summable at every `x : X` and converges uniformly on `X`,
2. `∑ m, c m * φ m x` converges uniformly on `X`,
3. `∑ m, c m • φ_m` converges in `L²(μ)` to `f`, and
4. the uniform limit `x ↦ ∑' m, c m * φ m x` represents `f` (`=ᵐ[μ] f` and
   `=ᵐ[μ] fun x => ∫ y, K (x, y) * g y ∂μ`). -/
theorem hilbertSchmidt_expansion
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ]
    (K : X × X → 𝕜) (hK : MemLp K 2 (μ.prod μ))
    (hK_symm : K =ᵐ[μ.prod μ] fun p => conj (K p.swap))
    (hK_sec : ∀ x : X, MemLp (fun y => K (x, y)) 2 μ)
    (hK_bdd : ∃ C : ℝ, ∀ x : X, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ≤ C) :
    let A := hilbertSchmidtOperator μ μ K hK
    ∃ (S : Set ℕ) (lam : S → ℝ) (φ : S → X → 𝕜) (hφ : ∀ m : S, MemLp (φ m) 2 μ),
      ((∃ N : ℕ, S = Set.Iio N) ∨ S = Set.univ) ∧
      (∀ m : S, lam m ≠ 0) ∧
      Antitone (fun m : S => |lam m|) ∧
      Orthonormal 𝕜 (fun m : S => (hφ m).toLp (φ m)) ∧
      (∀ m : S, A ((hφ m).toLp (φ m)) = (lam m : 𝕜) • (hφ m).toLp (φ m)) ∧
      (∀ (m : S) (x : X), Integrable (fun y => K (x, y) * φ m y) μ ∧
        ∫ y, K (x, y) * φ m y ∂μ = (lam m : 𝕜) * φ m x) ∧
      ∀ g : Lp 𝕜 2 μ,
        let f := A g
        let c : S → 𝕜 := fun m => ⟪(hφ m).toLp (φ m), f⟫_𝕜
        (∀ x : X, Summable fun m : S => ‖c m * φ m x‖) ∧
        TendstoUniformly
          (fun s : Finset S => fun x => ∑ m ∈ s, ‖c m * φ m x‖)
          (fun x => ∑' m : S, ‖c m * φ m x‖) atTop ∧
        TendstoUniformly
          (fun s : Finset S => fun x => ∑ m ∈ s, c m * φ m x)
          (fun x => ∑' m : S, c m * φ m x) atTop ∧
        HasSum (fun m : S => c m • (hφ m).toLp (φ m)) f ∧
        (∀ x : X, Integrable (fun y => K (x, y) * (g : X → 𝕜) y) μ) ∧
        (fun x => ∑' m : S, c m * φ m x) =ᵐ[μ] (f : X → 𝕜) ∧
        (fun x => ∑' m : S, c m * φ m x) =ᵐ[μ]
          fun x => ∫ y, K (x, y) * (g : X → 𝕜) y ∂μ := by
  sorry

end AnalysisBase.FunctionalAnalysis
