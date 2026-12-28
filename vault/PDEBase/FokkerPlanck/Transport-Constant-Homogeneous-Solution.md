---
type: "theorem"
title: "Homogeneous constant-coefficient transport equation solution"
summary: "For C¹ initial datum g on ℝⁿ and drift b ∈ ℝⁿ, u(x, t) = g(x - t b) is C¹ on E × [0, ∞), satisfies u(x, 0) = g(x), and solves u_t + Du(b) = 0 on E × (0, ∞)."
tags: ["pde", "transport", "fokker-planck"]
aliases: []
lean: ["PDEBase.FokkerPlanck.transport_homogeneous_solution"]
challenge: "Challenges.PDEBase.FokkerPlanck.TransportConstant"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$, let $E = \mathbb{R}^n$ with its Euclidean norm, let $b \in E$, and let $g : E \to \mathbb{R}$ be continuously Fréchet differentiable on $E$. Define $u : E \to \mathbb{R} \to \mathbb{R}$ by
$$
u(x, t) := g(x - t b).
$$
Then $(x, t) \mapsto u(x, t)$ is of class $C^1$ on $E \times [0, \infty)$, satisfies $u(x, 0) = g(x)$ for every $x \in E$, and for every $x \in E$ and every $t > 0$ there exist $u_t \in \mathbb{R}$ and a continuous linear functional $Du : E \to \mathbb{R}$ such that $u_t$ is the derivative of $s \mapsto u(x, s)$ at $t$, $Du$ is the Fréchet derivative of $y \mapsto u(y, t)$ at $x$, and
$$
u_t + Du(b) = 0.
$$

## Why it matters

This is the foundational method-of-characteristics solution formula for constant-coefficient linear transport, propagating initial data rigidly along characteristic lines $x(t) = x_0 + t b$. Together with [[Transport-Constant-Homogeneous-Uniqueness]], it completely solves the homogeneous initial-value problem and forms the homogeneous part of [[Transport-Constant-Nonhomogeneous-Solution]].

## Proof idea

The affine shift $(x, t) \mapsto x - t b$ is $C^1$ on $E \times \mathbb{R}$, so $u(x, t) = g(x - t b)$ is $C^1$ on $E \times [0, \infty)$ by composition and satisfies $u(x, 0) = g(x)$ immediately. At any $(x, t)$, let $Dg$ be the Fréchet derivative of $g$ at $x - t b$; by the chain rule, $s \mapsto u(x, s)$ has derivative $u_t = Dg(-b) = -Dg(b)$ at $t$ and $y \mapsto u(y, t)$ has Fréchet derivative $Du = Dg$ at $x$, so $u_t + Du(b) = 0$.

## Fidelity

This formalizes Evans (2010), §2.1.1, equations (2)–(3), printed p. 18. Differences from Evans:
- Evans states the result on $\mathbb{R}^n$ with $b \cdot Du(x, t)$; Lean states it on $\mathbb{R}^n$ too, with the spatial Fréchet derivative $Du : \mathbb{R}^n \to_L \mathbb{R}$ evaluated at $b$, which is the same number $b \cdot Du$. An earlier version was stated on any real normed space; the owner's decision R5 of 2 December 2026 (`pending_decisions.md`) restored Evans's setting. $C^1$ regularity on $E \times [0, \infty)$ is `ContDiffOn ℝ 1` of `Function.uncurry u` on `{p | 0 ≤ p.2}`.
- Partial derivatives are stated via `HasDerivAt` and `HasFDerivAt` rather than `deriv`/`fderiv`.

Vacuity check: the hypotheses are satisfiable (e.g., $n = 1$, $b = 1$, $g \equiv 0$). All derivatives are asserted via `HasDerivAt` and `HasFDerivAt`, no integrals or divisions appear, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.TransportConstant`

**Lean:** `PDEBase.FokkerPlanck.transport_homogeneous_solution`, in `PDEBase.FokkerPlanck.TransportConstant`

```lean
PDEBase.FokkerPlanck.transport_homogeneous_solution {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
  {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) :
  have u := fun x t => g (x - t • b);
  ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2} ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)), u x 0 = g x) ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        0 < t →
          ∃ ut Du,
            HasDerivAt (fun s => u x s) ut t ∧ HasFDerivAt (fun y => u y t) Du x ∧ ut + Du b = 0
```

**Proof record:** [[Transport-Constant-Homogeneous-Solution.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
