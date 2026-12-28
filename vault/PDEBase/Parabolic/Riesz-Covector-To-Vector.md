---
type: "definition"
title: "The vector of a covector on $\\mathbb{R}^n$"
summary: "The inverse of the Riesz isomorphism, as a continuous linear map from the dual of ℝⁿ to ℝⁿ: it sends the differential of a function to its gradient."
tags: ["pde", "hamilton-jacobi", "functional-analysis"]
aliases: []
lean: ["PDEBase.Parabolic.rieszSymm"]
sources: []
authored_by: ["claude"]
---

## Statement

For $n \in \mathbb{N}$, the map $J_n$ is the continuous linear map $(\mathbb{R}^n)^* \to \mathbb{R}^n$ that sends a continuous linear functional $\ell$ to the unique vector $v$ with $\ell(w) = \langle v, w \rangle$ for all $w \in \mathbb{R}^n$. It is the inverse of the Riesz isomorphism of the Euclidean space $\mathbb{R}^n$ ([[Bounded-Hamiltonian]] for the notation), packaged as a real-linear continuous map of norm at most $1$.

## Why it matters

The Hamiltonians of the viscous equations are functions $H(x, p)$ of a vector $p$, the gradient, while the viscosity solutions of [[Viscosity-Solution]] evaluate the Hamiltonian at a covector, the differential. [[Vanishing-Viscosity-Cauchy-Existence]] (Theorem 1.13) passes between the two: its limit solves $u_t + H_s(\mathrm{rieszSymm}\,\ell) = 0$, which is $u_t + H_s(Du) = 0$ with $Du$ the gradient.

## Behaviour

For a differentiable $f : \mathbb{R}^n \to \mathbb{R}$, `rieszSymm n (fderiv ℝ f x)` is `gradient f x` (`rieszSymm_gradient`), and the norm of `rieszSymm n ℓ` is the operator norm of $\ell$ (`norm_rieszSymm`). On $\mathbb{R}^1$ it sends $\ell$ to the number $\ell(1)$.

## Fidelity

In Lean, $J_n$ is `rieszSymm n`, Mathlib's `(InnerProductSpace.toDual ℝ (Eucl n)).symm` as a continuous linear map. The book has no such map: it identifies the differential with the gradient throughout. The definition is a packaging of Mathlib's Riesz isomorphism, and nothing about it is a choice. Its value carries the proofs of linearity and of the norm bound, which it needs to elaborate. It was moved unchanged from `PDEBase.Parabolic.ViscousHJLocalForcing` to `PDEBase.Spec.Parabolic.ViscousHJ` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.rieszSymm`, in `PDEBase.Spec.Parabolic.ViscousHJ`

```lean
PDEBase.Parabolic.rieszSymm (n : ℕ) :
  (PDEBase.Parabolic.Eucl n →L[ℝ] ℝ) →L[ℝ] PDEBase.Parabolic.Eucl n
```

## Lean dependencies

- [[Bounded-Hamiltonian]]
<!-- generated:end -->
