---
type: "definition"
title: "Actions of loops on the torus of duration more than $\\delta$"
summary: "The set of actions ∫₀ᵗ (L(γ, γ') + c) ds of absolutely continuous loops on the torus at y of duration t > δ, given in the lift as paths ending at y and starting at y + k, k ∈ Z^n."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations", "weak-kam", "aubry-set"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.loopActionValues"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $c, \delta \in \mathbb{R}$ and $y \in \mathbb{R}^n$. The set of **loop actions at $y$ of duration more than $\delta$** is the set of real numbers
$$
\int_0^t \bigl(L(\gamma(s), \omega(s)) + c\bigr)\, ds
$$
over all $t > \delta$ and all velocities $\omega$ that are admissible for the Cauchy action on $[0, t]$ ending at $y$ (see [[Cauchy-Value-Function]]), where $\gamma(s) = y + \int_t^s \omega$ is the [[Velocity-Path]] with $\gamma(t) = y$, and such that $\gamma(0) = y + k$ for some $k \in \mathbb{Z}^n$.

## Why it matters

These are the costs of travelling around closed curves of the torus through $y$. A point is in the Aubry set exactly when long loops through it can be made almost free ([[Projected-Aubry-Set-By-Loops]], [[Projected-Aubry-Set-Loop-Characterization]]), the geometric description of the Aubry set in weak KAM theory.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the set in the display `eq: y in Aubry` of Theorem 7.42, `chapter-weakkam.tex`, lines 1800–1808, and in `eq: def y in Aubry` of Definition 7.44, lines 1952–1959.
2. Differences from the book:
   - The book's loops are $\gamma \in \mathrm{AC}([0, t], \mathbb{T}^n)$ with $\gamma(0) = \gamma(t) = y$. In the lift a loop ends at $y$ and starts at a translate $y + k$, $k \in \mathbb{Z}^n$; absolutely continuous curves are paths of integrable velocities ([[Velocity-Path]], finding `TRAN-DEF-2-22-AC`).
   - The integrability of the action integrand is required, as in [[Cauchy-Value-Function]].
   - The durations are $t > \delta$, as printed in the statements of Theorem 7.42 and Definition 7.44; the proof and Remark 7.43 use $T \ge \delta$, which gives the same infimum (row 74 of `paper_registry/misprints/Tran2021.md`).
   - The level $c$ is a parameter; the book has $\overline{H}(0)$.
3. Misprints: row 74 of `paper_registry/misprints/Tran2021.md` ($t > \delta$ against $T \ge \delta$); the formal definition uses $t > \delta$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.loopActionValues`, in `PDEBase.Spec.HamiltonJacobi.AubrySetLoops`

```lean
PDEBase.HamiltonJacobi.loopActionValues {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c δ : ℝ)
  (y : EuclideanSpace ℝ (Fin n)) : Set ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
