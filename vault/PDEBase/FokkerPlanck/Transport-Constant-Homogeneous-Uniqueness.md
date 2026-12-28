---
type: "theorem"
title: "Uniqueness for the homogeneous constant-coefficient transport equation"
summary: "Any C¹ solution of u_t + Du(b) = 0 on ℝⁿ × [0, ∞) with initial value u(x, 0) = g(x) equals g(x - t b) for all x ∈ ℝⁿ and t ≥ 0."
tags: ["pde", "transport", "fokker-planck"]
aliases: []
lean: ["PDEBase.FokkerPlanck.transport_homogeneous_unique"]
challenge: "Challenges.PDEBase.FokkerPlanck.TransportConstant"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$, let $E = \mathbb{R}^n$ with its Euclidean norm, let $b \in E$, and let $g : E \to \mathbb{R}$. Suppose $u : E \to \mathbb{R} \to \mathbb{R}$ is such that $(x, t) \mapsto u(x, t)$ is of class $C^1$ on $E \times [0, \infty)$, $u(x, 0) = g(x)$ for every $x \in E$, and for every $x \in E$ and every $t > 0$ there exist $u_t \in \mathbb{R}$ and a continuous linear functional $Du : E \to \mathbb{R}$ such that $u_t$ is the derivative of $s \mapsto u(x, s)$ at $t$, $Du$ is the Fréchet derivative of $y \mapsto u(y, t)$ at $x$, and
$$
u_t + Du(b) = 0.
$$
Then
$$
u(x, t) = g(x - t b)
$$
for every $x \in E$ and every $t \ge 0$.

## Why it matters

This shows that the characteristic formula of [[Transport-Constant-Homogeneous-Solution]] is the only $C^1$ solution on $E \times [0, \infty)$ for a given initial datum $g$, and in particular implies that no $C^1$ solution exists if $g$ is not $C^1$.

## Proof idea

For $t = 0$ the claim is the initial condition. For $t > 0$, consider $z(s) = u(x + s b, t + s)$ for $s \in [-t, 0]$. Since $u$ is $C^1$ on $E \times [0, \infty)$, $z$ is continuous on $[-t, 0]$ and, by the multivariable chain rule and the PDE, satisfies $z'(s) = u_t(x + s b, t + s) + Du(x + s b, t + s)(b) = 0$ for all $s \in (-t, 0)$. By the fundamental theorem of calculus, $z(0) - z(-t) = 0$, giving $u(x, t) = u(x - t b, 0) = g(x - t b)$.

## Fidelity

This formalizes Evans (2010), §2.1.1, equations (2)–(3), printed p. 18. As in [[Transport-Constant-Homogeneous-Solution]], Lean states it on $\mathbb{R}^n$ as Evans does (the owner's decision R5 of 2 December 2026 (`pending_decisions.md`); an earlier version was stated on any real normed space), expresses $C^1$ regularity on $E \times [0, \infty)$ via `ContDiffOn ℝ 1` of `Function.uncurry u` on `{p | 0 ≤ p.2}`, and states partial derivatives via `HasDerivAt` and `HasFDerivAt`.

Vacuity check: the hypotheses are satisfiable (any solution from [[Transport-Constant-Homogeneous-Solution]] satisfies them, e.g., $E = \mathbb{R}$, $b = 1$, $g \equiv 0$, $u \equiv 0$). Partial derivatives are given via `HasDerivAt` and `HasFDerivAt`, no integrals or divisions appear, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.TransportConstant`

**Lean:** `PDEBase.FokkerPlanck.transport_homogeneous_unique`, in `PDEBase.FokkerPlanck.TransportConstant`

```lean
PDEBase.FokkerPlanck.transport_homogeneous_unique {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
  {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
  (hu_reg : ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2})
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin n)), u x 0 = g x)
  (hu_pde :
    ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 < t →
        ∃ ut Du,
          HasDerivAt (fun s => u x s) ut t ∧ HasFDerivAt (fun y => u y t) Du x ∧ ut + Du b = 0)
  (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : 0 ≤ t → u x t = g (x - t • b)
```

**Proof record:** [[Transport-Constant-Homogeneous-Uniqueness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
