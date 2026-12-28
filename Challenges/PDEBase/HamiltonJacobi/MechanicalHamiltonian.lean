/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Challenge: the mechanical and the power Hamiltonians

Targets from `PDEBase.HamiltonJacobi.MechanicalHamiltonian`, for Examples 2.1, 2.12 and 2.15 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`). Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Filter Set AnalysisBase.Convex
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Example 2.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 31–41):

The classical mechanics Hamiltonian `H(x, p) = ½‖p‖² + V(x)` satisfies
`½‖p‖² + V(x) = ⨆ q, (⟪p, q⟫ − ½‖q‖² + V(x))`, with the supremum attained at `q = p`. -/
theorem mechanicalHamiltonian_eq_iSup {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖p‖ ^ 2 + V x =
      ⨆ q : EuclideanSpace ℝ (Fin n), (inner ℝ p q - (1 / 2 : ℝ) * ‖q‖ ^ 2 + V x) := by
  sorry

/-- **Example 2.15(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 502–512):

The parameter-dependent Legendre transform of the mechanical Hamiltonian
`H(x, p) = ½‖p‖² + V(x)` is `L(x, v) = ½‖v‖² − V(x)`. -/
theorem lagrangianOfHamiltonian_mechanical {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian (fun y p => (1 / 2 : ℝ) * ‖p‖ ^ 2 + V y) x v =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 - V x := by
  sorry

/-- **Example 2.15(b)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, line 513):

Applying `lagrangianOfHamiltonian` twice to the mechanical Hamiltonian
`H(x, p) = ½‖p‖² + V(x)` recovers `H(x, p)`. -/
theorem lagrangianOfHamiltonian_mechanical_biconjugate {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian
      (lagrangianOfHamiltonian (fun y q => (1 / 2 : ℝ) * ‖q‖ ^ 2 + V y)) x p =
      (1 / 2 : ℝ) * ‖p‖ ^ 2 + V x := by
  sorry

/-- **Example 2.12(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 475–477):

In dimension `n ≥ 1`, for `m > 0` and any `V : ℝⁿ → ℝ`, `p ↦ ‖p‖^m + V(x)` is convex on `ℝⁿ`
if and only if `m ≥ 1`. -/
theorem powerHamiltonian_convexOn_iff {n : ℕ} (hn : 1 ≤ n)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    {m : ℝ} (hm : 0 < m) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ m + V x) ↔ 1 ≤ m := by
  sorry

/-- **Example 2.12(b), `K`–`R` form** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 475–479):

For `m > 1` and bounded `V : ℝⁿ → ℝ`, `H(x, p) = ‖p‖^m + V(x)` is uniformly superlinear in `p`. -/
theorem powerHamiltonian_uniform_superlinear {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∃ C, ∀ x, |V x| ≤ C)
    {m : ℝ} (hm : 1 < m) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ x p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ ‖p‖ ^ m + V x := by
  sorry

/-- **Example 2.12(b), `iInf` limit form** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 470 and 475–479):

For `m > 1` and bounded `V : ℝⁿ → ℝ`,
`lim_{|p| → ∞} (⨅ x, (‖p‖^m + V(x)) / ‖p‖) = +∞`. -/
theorem powerHamiltonian_tendsto_iInf_div_norm {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∃ C, ∀ x, |V x| ≤ C)
    {m : ℝ} (hm : 1 < m) :
    Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) =>
        ⨅ x : EuclideanSpace ℝ (Fin n), (‖p‖ ^ m + V x) / ‖p‖)
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  sorry

/-- **Example 2.12(c), coercivity for `m = 1`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 475–480):

For `m = 1` and bounded `V : ℝⁿ → ℝ`, `H(x, p) = ‖p‖^1 + V(x)` is uniformly coercive:
`lim_{|p| → ∞} (⨅ x, (‖p‖^1 + V(x))) = +∞`. -/
theorem powerHamiltonian_one_coercive {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∃ C, ∀ x, |V x| ≤ C) :
    Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) =>
        ⨅ x : EuclideanSpace ℝ (Fin n), (‖p‖ ^ (1 : ℝ) + V x))
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  sorry

/-- **Example 2.12(c), failure of superlinearity for `m = 1`** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter2-HJ.tex`, lines 475–480):

In dimension `n ≥ 1`, for `m = 1` and bounded `V : ℝⁿ → ℝ`, `H(x, p) = ‖p‖^1 + V(x)` is not
superlinear in `p`. -/
theorem powerHamiltonian_one_not_superlinear {n : ℕ} (hn : 1 ≤ n)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∃ C, ∀ x, |V x| ≤ C) :
    ¬ Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) =>
        ⨅ x : EuclideanSpace ℝ (Fin n), (‖p‖ ^ (1 : ℝ) + V x) / ‖p‖)
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  sorry

end PDEBase.HamiltonJacobi
