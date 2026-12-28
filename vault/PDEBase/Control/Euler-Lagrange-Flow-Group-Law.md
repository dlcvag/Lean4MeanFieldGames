---
type: "theorem"
title: "The group law of the Euler–Lagrange flow"
summary: "For a periodic Tonelli Lagrangian the Euler–Lagrange flow satisfies Φ_{s+t} = Φ_s ∘ Φ_t."
tags: ["pde", "calculus-of-variations", "weak-kam", "lagrangian", "dynamical-systems"]
aliases: []
lean: ["PDEBase.Control.eulerLagrangeFlow_add"]
challenge: "Challenges.PDEBase.Control.EulerLagrangeFlow"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-CH7-EL-FLOW-ADD"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $\Phi$ be the [[Euler-Lagrange-Flow]] of $L$. For all $s, t \in \mathbb{R}$ and $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$,
$$
\Phi_{s + t}(x, v) = \Phi_s(\Phi_t(x, v)) .
$$

## Why it matters

The proof of Theorem 7.9 uses it to show that time averages along a backward characteristic are invariant in the limit ([[Mather-Minimization-Flow-Invariant]]), and every invariance argument of Mather theory composes time-$t$ maps.

## Proof idea

If $\gamma$ is the Euler–Lagrange curve through $(x, v)$, then $s \mapsto \gamma(s + t)$ is an Euler–Lagrange curve through $\Phi_t(x, v)$, and by uniqueness ([[Euler-Lagrange-Curve-Existence-Uniqueness]]) it is the one the flow chooses.

## Fidelity

1. Project lemma with no number: Tran (2021), `chapter-weakkam.tex`, lines 320–324, and its use in the proof of Theorem 7.9, lines 389–397. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.1.
2. Differences from the book: The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ (a [[Periodic-Tonelli-Lagrangian]] with $\theta = 1$) the flow is $\Phi_t(x, v) = (x + tv, v)$, for which the statement can be checked by hand; it is not the identity.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.EulerLagrangeFlow`

**Lean:** `PDEBase.Control.eulerLagrangeFlow_add`, in `PDEBase.Control.EulerLagrangeFlow`

```lean
PDEBase.Control.eulerLagrangeFlow_add {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) (s t : ℝ)
  (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
  PDEBase.Control.eulerLagrangeFlow L (s + t) z =
    PDEBase.Control.eulerLagrangeFlow L s (PDEBase.Control.eulerLagrangeFlow L t z)
```

**Proof record:** [[Euler-Lagrange-Flow-Group-Law.proof]]

## Lean dependencies

- [[Euler-Lagrange-Flow]]
- [[Periodic-Tonelli-Lagrangian]]
<!-- generated:end -->
