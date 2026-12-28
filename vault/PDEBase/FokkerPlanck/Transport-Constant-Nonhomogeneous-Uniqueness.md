---
type: "theorem"
title: "Uniqueness for the nonhomogeneous constant-coefficient transport equation"
summary: "For continuous f on ℝⁿ × [0, ∞), any C¹ solution of u_t + Du(b) = f on ℝⁿ × [0, ∞) with u(x, 0) = g(x) is given by Duhamel's formula for all x ∈ ℝⁿ and t ≥ 0."
tags: ["pde", "transport", "fokker-planck"]
aliases: []
lean: ["PDEBase.FokkerPlanck.transport_nonhomogeneous_unique"]
challenge: "Challenges.PDEBase.FokkerPlanck.TransportConstant"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$, let $E = \mathbb{R}^n$ with its Euclidean norm, let $b \in E$, let $g : E \to \mathbb{R}$, and let $f : E \to \mathbb{R} \to \mathbb{R}$ be such that $(x, t) \mapsto f(x, t)$ is continuous on $E \times [0, \infty)$. Suppose $u : E \to \mathbb{R} \to \mathbb{R}$ is such that $(x, t) \mapsto u(x, t)$ is of class $C^1$ on $E \times [0, \infty)$, $u(x, 0) = g(x)$ for every $x \in E$, and for every $x \in E$ and every $t > 0$ there exist $u_t \in \mathbb{R}$ and a continuous linear functional $Du : E \to \mathbb{R}$ such that $u_t$ is the derivative of $s \mapsto u(x, s)$ at $t$, $Du$ is the Fréchet derivative of $y \mapsto u(y, t)$ at $x$, and
$$
u_t + Du(b) = f(x, t).
$$
Then
$$
u(x, t) = g(x - t b) + \int_0^t f(x + (s - t) b, s)\,ds
$$
for every $x \in E$ and every $t \ge 0$.

## Why it matters

This proves that Duhamel's formula from [[Transport-Constant-Nonhomogeneous-Solution]] is the unique $C^1$ solution of the nonhomogeneous transport equation on $E \times [0, \infty)$, requiring only joint continuity of $f$ (without spatial differentiability of $f$).

## Proof idea

For $t = 0$ the identity reduces to $u(x, 0) = g(x)$. For $t > 0$, define $z(s) = u(x + s b, t + s)$ for $s \in [-t, 0]$. Since $u$ is $C^1$ on $E \times [0, \infty)$, $z$ is continuous on $[-t, 0]$ and, by the multivariable chain rule and the PDE, satisfies $z'(s) = f(x + s b, t + s)$ on $(-t, 0)$. Since $s \mapsto f(x + s b, t + s)$ is continuous on $[-t, 0]$, the fundamental theorem of calculus gives $z(0) - z(-t) = \int_{-t}^0 f(x + s b, t + s)\,ds$, and shifting variables $r = t + s$ yields $u(x, t) = g(x - t b) + \int_0^t f(x + (r - t) b, r)\,dr$.

## Fidelity

This formalizes Evans (2010), §2.1.2, equations (4)–(5), printed p. 19. As in [[Transport-Constant-Nonhomogeneous-Solution]], Lean states it on $\mathbb{R}^n$ as Evans does (the owner's decision R5 of 2 December 2026 (`pending_decisions.md`); an earlier version was stated on any real normed space), expresses $C^1$ regularity via `ContDiffOn ℝ 1` of `Function.uncurry u` on `{p | 0 ≤ p.2}`, and states partial derivatives via `HasDerivAt` and `HasFDerivAt`. Only joint continuity of $f$ on $E \times [0, \infty)$ is needed for uniqueness.

Vacuity check: the hypotheses are satisfiable (any solution from [[Transport-Constant-Nonhomogeneous-Solution]] satisfies them, e.g., $E = \mathbb{R}$, $b = 1$, $g \equiv 0$, $f \equiv 0$, $u \equiv 0$). Joint continuity of $f$ on $E \times [0, \infty)$ guarantees that $s \mapsto f(x + (s - t) b, s)$ is continuous on $[0, t]$ and therefore interval-integrable for every $t \ge 0$, so the integral never defaults to zero. All derivatives are asserted via `HasDerivAt`/`HasFDerivAt`, no division appears, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.TransportConstant`

**Lean:** `PDEBase.FokkerPlanck.transport_nonhomogeneous_unique`, in `PDEBase.FokkerPlanck.TransportConstant`

```lean
PDEBase.FokkerPlanck.transport_nonhomogeneous_unique {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
  {g : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
  (hf_cont : ContinuousOn (Function.uncurry f) {p | 0 ≤ p.2}) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
  (hu_reg : ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2})
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin n)), u x 0 = g x)
  (hu_pde :
    ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 < t →
        ∃ ut Du,
          HasDerivAt (fun s => u x s) ut t ∧ HasFDerivAt (fun y => u y t) Du x ∧ ut + Du b = f x t)
  (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
  0 ≤ t → u x t = g (x - t • b) + ∫ (s : ℝ) in 0..t, f (x + (s - t) • b) s
```

**Proof record:** [[Transport-Constant-Nonhomogeneous-Uniqueness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
