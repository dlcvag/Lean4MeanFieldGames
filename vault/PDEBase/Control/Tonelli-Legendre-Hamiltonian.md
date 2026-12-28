---
type: "definition"
title: "Hamiltonian of a Tonelli Lagrangian through the Legendre inversion"
summary: "velOfMom L y p is the velocity v with D_v L(y, v) = p (and 0 if there is none), and H(y, p) = p . v - L(y, v) at that velocity."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.velOfMom", "PDEBase.Control.hamOfTonelli"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

For $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $y, p \in \mathbb{R}^n$, let $v(y, p)$ be a velocity with $D_v L(y, v) = p$, chosen when one exists, and $0$ otherwise, with $D_v L$ as in [[Lagrangian-Gradients]]. The **Hamiltonian** of $L$ is
$$
H(y, p) = p \cdot v(y, p) - L(y, v(y, p)).
$$

## Why it matters

It is the Hamiltonian of the Hamiltonian system that minimizers satisfy, and whose energy they conserve ([[Periodic-Action-Minimizer-Regularity]]).

## Behaviour

For a [[Periodic-Tonelli-Lagrangian]], $v \mapsto D_v L(y, v)$ is strongly monotone and onto, so $v(y, p)$ is the unique solution, $C^1$ in $(y, p)$, and $H(y, p) = \sup_v (p \cdot v - L(y, v))$ is the Legendre transform of $L$ in $v$, with $D_p H = v$ and $D_x H = -D_x L(\cdot, v)$. Without the Tonelli condition the choice may not be unique and the value $0$ is a junk value; no theorem uses that case.

## Fidelity

Tran (2021), Appendix D, `appendix-minimizers.tex`, lines 216–230, where $H$ is the Hamiltonian associated with $L$ by the Legendre transform. Moved unchanged from `PDEBase.Control.MinimizerRegularity` to `PDEBase.Spec.Control.PeriodicTonelli` on 11 December 2026 (`docs/SPEC_CHANGES.md`). The Lean defines $H$ through the inverse of $D_v L$ rather than as a supremum; under the Tonelli condition the two agree, which is the classical Legendre duality. The equality with the supremum is the library's `hamOfTonelli_eq_iSup` (`PDEBase.Control.MinimizerRegularity`), which is not a target here.

Vacuity check: the junk value is discussed above and is excluded by the Tonelli hypothesis of every theorem.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.velOfMom`, in `PDEBase.Spec.Control.PeriodicTonelli`

```lean
PDEBase.Control.velOfMom {n : ℕ} (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (y p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
