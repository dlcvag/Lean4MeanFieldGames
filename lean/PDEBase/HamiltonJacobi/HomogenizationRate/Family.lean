/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetDifferentials

/-!
# Corrector families

The doubling argument of Theorems 4.37 and 4.40 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter-periodic.tex`, lines 2375–2700) uses a family `v(ξ, p)` of
functions of `ξ`, which is Lipschitz in `ξ` and in `p`, and which solves the cell problem at `p`
up to an error `δ`. For Theorem 4.37 this is the discounted corrector `v^λ(ξ, p)` with `λ = ε^{1/3}`
and `δ = K λ`, for Theorem 4.40 a Lipschitz selection of correctors with `δ = 0`. This file defines
the predicate `IsCorrectorFamily` and its reflection `v ↦ -v(·, -·)`, which turns the second half
of the proof into the first.

## Main declarations

* `PDEBase.HamiltonJacobi.IsCorrectorFamily`
* `PDEBase.HamiltonJacobi.IsCorrectorFamily.neg`
-/

set_option autoImplicit false

open Set Filter Topology Metric

namespace PDEBase.HamiltonJacobi

/-- A family `v(ξ, p)` of **approximate correctors for `H` with effective Hamiltonian `c`** on the
ball `‖p‖ ≤ R`, with error `δ`: it is Lipschitz in `ξ` with constant `Lξ` and in `p` with
constant `M`, it is bounded by `B`, and at every Fréchet subgradient `q` of `v(·, p)` at `ξ`
(supergradient) one has `c p - δ ≤ H ξ (p + q)` (`H ξ (p + q) ≤ c p + δ`). -/
structure IsCorrectorFamily {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (R δ Lξ M B : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  lip : ∀ ξ ξ' p p', ‖p‖ ≤ R → ‖p'‖ ≤ R → |v ξ p - v ξ' p'| ≤ Lξ * ‖ξ - ξ'‖ + M * ‖p - p'‖
  bdd : ∀ ξ p, ‖p‖ ≤ R → |v ξ p| ≤ B
  sub : ∀ ξ p q, ‖p‖ ≤ R → AnalysisBase.Convex.IsSubgradient (fun ξ => v ξ p) ξ q →
    c p - δ ≤ H ξ (p + q)
  sup : ∀ ξ p q, ‖p‖ ≤ R → AnalysisBase.Convex.IsSupergradient (fun ξ => v ξ p) ξ q →
    H ξ (p + q) ≤ c p + δ

/-- The reflection of a corrector family: `-v(ξ, -p)` is a corrector family for
`-H(y, -p)` with effective Hamiltonian `-c(-p)`. -/
theorem IsCorrectorFamily.neg {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {R δ Lξ M B : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsCorrectorFamily H c R δ Lξ M B v) :
    IsCorrectorFamily (fun y p => -H y (-p)) (fun p => -c (-p)) R δ Lξ M B
      (fun ξ p => -v ξ (-p)) where
  lip ξ ξ' p p' hp hp' := by
    have := h.lip ξ ξ' (-p) (-p') (by simpa using hp) (by simpa using hp')
    have e : |(-v ξ (-p)) - (-v ξ' (-p'))| = |v ξ (-p) - v ξ' (-p')| := by
      rw [← abs_neg]; congr 1; ring
    have e2 : ‖-p - -p'‖ = ‖p - p'‖ := by rw [← norm_neg]; congr 1; abel
    rw [e2] at this
    rw [e]
    exact this
  bdd ξ p hp := by
    have := h.bdd ξ (-p) (by simpa using hp)
    simpa using this
  sub ξ p q hp hq := by
    have hq' : AnalysisBase.Convex.IsSupergradient (fun ξ => v ξ (-p)) ξ (-q) := by
      rw [AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg]
      simpa using hq
    have := h.sup ξ (-p) (-q) (by simpa using hp) hq'
    have e : -p + -q = -(p + q) := by abel
    rw [e] at this
    show -c (-p) - δ ≤ -H ξ (-(p + q))
    linarith
  sup ξ p q hp hq := by
    have hq' : AnalysisBase.Convex.IsSubgradient (fun ξ => v ξ (-p)) ξ (-q) := by
      have := (AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg
        (fun ξ => -v ξ (-p)) ξ q).mp hq
      simpa using this
    have := h.sub ξ (-p) (-q) (by simpa using hp) hq'
    have e : -p + -q = -(p + q) := by abel
    rw [e] at this
    show -H ξ (-(p + q)) ≤ -c (-p) + δ
    linarith

end PDEBase.HamiltonJacobi
