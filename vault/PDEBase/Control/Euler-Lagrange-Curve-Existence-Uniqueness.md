---
type: "theorem"
title: "Existence and uniqueness of Euler–Lagrange curves"
summary: "For a periodic Tonelli Lagrangian L and every (x, v) ∈ ℝⁿ × ℝⁿ there is exactly one C¹ Euler–Lagrange curve γ on ℝ with γ(0) = x and γ'(0) = v."
tags: ["pde", "calculus-of-variations", "weak-kam", "lagrangian", "dynamical-systems"]
aliases: ["global existence for eq: EL initial value"]
lean: ["PDEBase.Control.existsUnique_eulerLagrangeCurve"]
challenge: "Challenges.PDEBase.Control.EulerLagrangeFlow"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-CH7-EL-EXISTS-UNIQUE"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). For every $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$ there is exactly one [[Euler-Lagrange-Curve]] $\gamma : \mathbb{R} \to \mathbb{R}^n$ of $L$ with
$$
\gamma(0) = x, \qquad \gamma'(0) = v .
$$

## Why it matters

It makes the [[Euler-Lagrange-Flow]] the flow the book means, rather than its default value, the identity. Every statement about flow-invariant measures depends on it: with the identity as flow every measure would be invariant, and Theorem 7.9 would fail. It is therefore a target before any measure statement.

## Proof idea

Since $L$ is $C^2$ and $D^2_{vv} L \ge \theta I$, the map $v \mapsto D_v L(x, v)$ is a $C^1$ diffeomorphism with $C^1$ inverse (`contDiff_velOfMom`), and $H$ is $C^2$. A $C^1$ curve $\gamma$ is an Euler–Lagrange curve exactly when $(\gamma, p)$ with $p = D_v L(\gamma, \gamma')$ solves Hamilton's system $\gamma' = D_p H(\gamma, p)$, $p' = -D_x H(\gamma, p)$, whose vector field is $C^1$: Picard–Lindelöf gives local existence and uniqueness. The energy $H(\gamma, p)$ is conserved, and by uniform convexity and periodicity it bounds $\lvert p\rvert$, so solutions do not blow up and exist on all of $\mathbb{R}$.

## Fidelity

1. Project lemma with no number: Tran (2021) solves `eq: EL initial value` on $\mathbb{R}$ without comment, `chapter-weakkam.tex`, lines 314–324. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.1, which puts it first in batch C.
2. Differences from the book: The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$. Uniqueness is among $C^1$ curves whose momentum is differentiable ([[Euler-Lagrange-Curve]]); written as a second-order system in $(x, v)$ the right side is only continuous for $C^2$ $L$, so uniqueness goes through the Hamiltonian form.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ (a [[Periodic-Tonelli-Lagrangian]] with $\theta = 1$) the flow is $\Phi_t(x, v) = (x + tv, v)$, for which the statement can be checked by hand; it is not the identity.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.EulerLagrangeFlow`

**Lean:** `PDEBase.Control.existsUnique_eulerLagrangeCurve`, in `PDEBase.Control.EulerLagrangeFlow`

```lean
PDEBase.Control.existsUnique_eulerLagrangeCurve {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
  ∃! γ, PDEBase.Control.IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2
```

**Proof record:** [[Euler-Lagrange-Curve-Existence-Uniqueness.proof]]

## Lean dependencies

- [[Euler-Lagrange-Curve]]
- [[Periodic-Tonelli-Lagrangian]]
<!-- generated:end -->
