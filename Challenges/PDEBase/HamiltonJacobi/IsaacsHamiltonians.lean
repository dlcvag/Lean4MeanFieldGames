/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians

/-!
# Challenge: the Hamiltonians of a differential game

Targets from `PDEBase.HamiltonJacobi.IsaacsHamiltonians`, for Lemmas 3.3 and 3.10
(`chapter3-HJ.tex`, lines 153–166 and 548–567) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Metric Topology Filter
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Lemma 3.3** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, lines 153–166):

Let `A` and `B` be compact nonempty spaces, and let `f : ℝ^n × A × B → ℝ^n` and
`h : ℝ^n × A × B → ℝ` be continuous, bounded by `C ≥ 0`, and `C`-Lipschitz in `x` uniformly in
`(a, b)`. Then:
1. Both `H⁻` and `H⁺` satisfy `|H^±(x, p) - H^±(x, q)| ≤ C ‖p - q‖` and
   `|H^±(x, p) - H^±(y, p)| ≤ C (1 + ‖p‖) ‖x - y‖`.
2. `H⁻(x, p) ≤ H⁺(x, p)` for all `x, p`. -/
theorem isaacsHamiltonians_lipschitz_and_le
    {n : ℕ} {A B : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {C : ℝ} (hC : 0 ≤ C)
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => f q.1 q.2.1 q.2.2))
    (hf_bdd : ∀ x a b, ‖f x a b‖ ≤ C)
    (hf_lip : ∀ x y a b, ‖f x a b - f y a b‖ ≤ C * ‖x - y‖)
    (hh_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => h q.1 q.2.1 q.2.2))
    (_hh_bdd : ∀ x a b, |h x a b| ≤ C)
    (hh_lip : ∀ x y a b, |h x a b - h y a b| ≤ C * ‖x - y‖) :
    (∀ x p q, |lowerIsaacsHamiltonian f h x p - lowerIsaacsHamiltonian f h x q| ≤ C * ‖p - q‖) ∧
    (∀ x y p, |lowerIsaacsHamiltonian f h x p - lowerIsaacsHamiltonian f h y p| ≤
      C * (1 + ‖p‖) * ‖x - y‖) ∧
    (∀ x p q, |upperIsaacsHamiltonian f h x p - upperIsaacsHamiltonian f h x q| ≤ C * ‖p - q‖) ∧
    (∀ x y p, |upperIsaacsHamiltonian f h x p - upperIsaacsHamiltonian f h y p| ≤
      C * (1 + ‖p‖) * ‖x - y‖) ∧
    (∀ x p, lowerIsaacsHamiltonian f h x p ≤ upperIsaacsHamiltonian f h x p) := by
  sorry

/-- **Lemma 3.10** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, lines 548–567):

Let `H : ℝ^n × ℝ^n → ℝ` be `C`-Lipschitz in `p` (`0 ≤ C`), and fix `R ≥ 0`. Then for every
`x ∈ ℝ^n` and every `p ∈ closedBall 0 R`,
`H(x, p) = sup_{a ∈ closedBall 0 R} inf_{b ∈ closedBall 0 1} (H(x, a) + C ⟪p - a, b⟫_ℝ)`,
where both the inner infimum and the outer supremum are attained.

Note: `chapter3-HJ.tex` line 549 invokes all of (3.20) (`con:H-Lip-terminal formula`), but the proof
at lines 558–567 uses only the `p`-Lipschitz bound stated here. -/
theorem lipschitz_hamiltonian_eq_max_min
    {n : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hLip : ∀ x p q, |H x p - H x q| ≤ C * ‖p - q‖)
    (x : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    H x p =
      ⨆ a : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ⨅ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          (H x a.1 + C * inner ℝ (p - a.1) b.1) := by
  sorry

end PDEBase.HamiltonJacobi

end
