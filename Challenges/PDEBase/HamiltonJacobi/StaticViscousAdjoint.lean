/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Challenge: the rate `ε` for averages in the uniformly convex case, by the adjoint method

Targets for Theorem 1.47 and Lemma 1.48 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter1-HJ.tex`, lines 2405–2502): for `H` uniformly convex in `p`, the solutions
`u^ε` of `u + H(x, Du) = εΔu` and the viscosity solution `u` of `u + H(x, Du) = 0` satisfy
`|∫ (u^ε - u)(x) r(x + y) dx| ≤ C (1 + ‖Dr‖_{L¹})^{1/2} ε`, and the solution `σ^ε` of the adjoint
equation `σ - div(D_pH(x, Du^ε) σ) - εΔσ = r(· + y)` controls `∫ |D²u^ε|² σ^ε`. The statements are
open targets, with `sorry` for their proofs.

The hypotheses are the book's `Lec11-coercivity of H` and `Lec11-convexity of H`, with the
library's `IsBoundedHamiltonian 3` for the bounds on slabs, as in Theorem 1.42
(`StaticViscousFinal`). The viscous problem is taken for `0 < ε` and `εn ≤ 1`, the range in which
its solutions and their gradient bound are constructed (row 30 of
`paper_registry/misprints/Tran2021.md`).
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace

open PDEBase.Parabolic

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 1.47** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`Rate of convergence for static problem convex`, `chapter1-HJ.tex`, lines 2419–2428). Let
`0 < n`, and let `H` be `C^∞`, with `IsBoundedHamiltonian 3`, `|D_xH(x, p)| ≤ C₁(1 + |p|)`,
uniformly superlinear, and uniformly convex, `D²_ppH ≥ θ I` with `θ > 0`. Then

* the static problem `u + H(x, Du) = 0` has a bounded continuous viscosity solution;
* for `0 < ε` with `εn ≤ 1`, `w + H(x, Dw) = εΔw` has a bounded `C²` solution with bounded
  gradient;
* there is `C ≥ 0` such that for every kernel `r ∈ C_c^∞(ℝⁿ)` with `r ≥ 0` and `∫ r = 1`, every
  such `ε`, every bounded `C²` solution `w` of the viscous problem with bounded gradient, every
  bounded continuous viscosity solution `u` of the static problem and every `y`,
  `|∫ (w(x) - u(x)) r(x + y) dx| ≤ C (1 + ∫ |Dr|)^{1/2} ε`. -/
theorem tran_theorem_1_47 {n : ℕ} {H : Eucl n → Eucl n → ℝ} (hn : 0 < n)
    (hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (hamF H)) (hH : IsBoundedHamiltonian 3 H)
    (hH_dx : ∃ C₁ : ℝ, ∀ x p : Eucl n, ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p : Eucl n, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {θ : ℝ} (hθ : 0 < θ)
    (hH_conv : ∀ x p ξ : Eucl n, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H x)) p ξ ξ) :
    (∃ u : Eucl n → ℝ, Continuous u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) ∧
    (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : Eucl n → ℝ, ContDiff ℝ 2 w ∧
      (∃ C, ∀ x, |w x| ≤ C) ∧ (∃ G, ∀ x, ‖gradient w x‖ ≤ G) ∧
      ∀ x : Eucl n, w x + H x (gradient w x) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : Eucl n → ℝ, ContDiff ℝ (⊤ : ℕ∞) r → HasCompactSupport r → (∀ x, 0 ≤ r x) →
        ∫ x, r x = 1 →
      ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 →
      ∀ w u : Eucl n → ℝ, ContDiff ℝ 2 w → (∃ C, ∀ x, |w x| ≤ C) →
        (∃ G, ∀ x, ‖gradient w x‖ ≤ G) →
        (∀ x : Eucl n, w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) →
        Continuous u → (∃ C, ∀ x, |u x| ≤ C) →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u →
      ∀ y : Eucl n,
        |∫ x, (w x - u x) * r (x + y)| ≤ C * Real.sqrt (1 + ∫ x, ‖fderiv ℝ r x‖) * ε := by
  sorry

/-- **Lemma 1.48** (Tran, label `lem: new estimate in convex setting`, `chapter1-HJ.tex`,
lines 2441–2447). Under the hypotheses of Theorem 1.47 there is `C ≥ 0` such that for every
kernel `r ∈ C_c^∞(ℝⁿ)` with `r ≥ 0` and `∫ r = 1`, every `0 < ε` with `εn ≤ 1`, every bounded
`C²` solution `w` of `w + H(x, Dw) = εΔw` with bounded gradient, every `y`, and every
nonnegative integrable `C²` solution `σ` of the adjoint equation
`σ - div(D_pH(x, Dw) σ) - εΔσ = r(· + y)` (the book's `eq: sig-ep convex`),
`|D²w|² σ` is integrable and `∫ |D²w|² σ ≤ C (1 + ∫ |Dr|)`, where `|D²w|²` is the sum of the
squares of the second partial derivatives. -/
theorem tran_lemma_1_48 {n : ℕ} {H : Eucl n → Eucl n → ℝ} (hn : 0 < n)
    (hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (hamF H)) (hH : IsBoundedHamiltonian 3 H)
    (hH_dx : ∃ C₁ : ℝ, ∀ x p : Eucl n, ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p : Eucl n, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {θ : ℝ} (hθ : 0 < θ)
    (hH_conv : ∀ x p ξ : Eucl n, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H x)) p ξ ξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : Eucl n → ℝ, ContDiff ℝ (⊤ : ℕ∞) r → HasCompactSupport r → (∀ x, 0 ≤ r x) →
        ∫ x, r x = 1 →
      ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 →
      ∀ w : Eucl n → ℝ, ContDiff ℝ 2 w → (∃ C, ∀ x, |w x| ≤ C) →
        (∃ G, ∀ x, ‖gradient w x‖ ≤ G) →
        (∀ x : Eucl n, w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) →
      ∀ (y : Eucl n) (σ : Eucl n → ℝ), ContDiff ℝ 2 σ → (∀ x, 0 ≤ σ x) → Integrable σ →
        (∀ x : Eucl n, σ x -
          ∑ i : Fin n, fderiv ℝ (fun z => σ z * (gradient (H z) (gradient w z)) i) x
            (EuclideanSpace.single i 1) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ σ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = r (x + y)) →
      Integrable (fun x => (∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) *
          σ x) ∧
        ∫ x, (∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) *
          σ x ≤ C * (1 + ∫ x, ‖fderiv ℝ r x‖) := by
  sorry

end PDEBase.HamiltonJacobi

end
