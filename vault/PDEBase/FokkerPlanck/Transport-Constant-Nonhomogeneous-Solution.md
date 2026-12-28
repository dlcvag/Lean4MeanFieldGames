---
type: "theorem"
title: "Nonhomogeneous constant-coefficient transport equation solution"
summary: "For C¹ initial datum g and continuous forcing f with continuous spatial Fréchet derivative on ℝⁿ × [0, ∞), Duhamel's formula solves u_t + Du(b) = f with u(x, 0) = g(x) in C¹(ℝⁿ × [0, ∞))."
tags: ["pde", "transport", "fokker-planck"]
aliases: []
lean: ["PDEBase.FokkerPlanck.transport_nonhomogeneous_solution"]
challenge: "Challenges.PDEBase.FokkerPlanck.TransportConstant"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$, let $E = \mathbb{R}^n$ with its Euclidean norm, let $b \in E$, and let $g : E \to \mathbb{R}$ be continuously Fréchet differentiable on $E$. Let $f : E \to \mathbb{R} \to \mathbb{R}$ and $Df : E \to \mathbb{R} \to (E \to_L \mathbb{R})$ be such that $(x, t) \mapsto f(x, t)$ and $(x, t) \mapsto Df(x, t)$ are continuous on $E \times [0, \infty)$, and for every $x \in E$ and $t \ge 0$, $Df(x, t)$ is the Fréchet derivative of $y \mapsto f(y, t)$ at $x$. Define $u : E \to \mathbb{R} \to \mathbb{R}$ by
$$
u(x, t) := g(x - t b) + \int_0^t f(x + (s - t) b, s)\,ds.
$$
Then $(x, t) \mapsto u(x, t)$ is of class $C^1$ on $E \times [0, \infty)$, satisfies $u(x, 0) = g(x)$ for every $x \in E$, and for every $x \in E$ and every $t > 0$ there exist $u_t \in \mathbb{R}$ and a continuous linear functional $Du : E \to \mathbb{R}$ such that $u_t$ is the derivative of $s \mapsto u(x, s)$ at $t$, $Du$ is the Fréchet derivative of $y \mapsto u(y, t)$ at $x$, and
$$
u_t + Du(b) = f(x, t).
$$

## Why it matters

This establishes Duhamel's representation for the forced constant-coefficient transport equation in full classical $C^1$ regularity, showing how forcing accumulates along backward characteristics. Together with [[Transport-Constant-Nonhomogeneous-Uniqueness]], it gives complete classical well-posedness on $E \times [0, \infty)$.

## Proof idea

Split $u(x, t) = g(x - t b) + W(x, t)$ where $W(x, t) = \int_0^t f(x + (s - t) b, s)\,ds$. The homogeneous part is handled by [[Transport-Constant-Homogeneous-Solution]]. Using the continuous spatial Fréchet derivative $Df$, compute the joint Fréchet derivative of $W$ within $E \times [0, \infty)$ as
$$
DW(x, t)(h, \tau) = \left(\int_0^t Df(x + (s - t) b, s)\,ds\right)(h) + \left(f(x, t) - \left(\int_0^t Df(x + (s - t) b, s)\,ds\right)(b)\right)\tau,
$$
which is continuous on $E \times [0, \infty)$, proving $W \in C^1(E \times [0, \infty))$. Evaluating the partial derivatives at $(x, t)$ with $t > 0$ gives $W_t(x, t) + DW_x(x, t)(b) = f(x, t)$, and adding the homogeneous part yields $u_t + Du(b) = f(x, t)$.

## Fidelity

This formalizes Evans (2010), §2.1.2, equations (4)–(5), printed p. 19. Differences from Evans:
- Evans derives formula (5) formally on $\mathbb{R}^n$ without stating explicit minimal regularity hypotheses on $f$. Lean states it on $\mathbb{R}^n$ as Evans does (the owner's decision R5 of 2 December 2026 (`pending_decisions.md`); an earlier version was stated on any real normed space) and specifies sufficient hypotheses for $C^1$ regularity of $u$ (sufficient, not shown necessary): joint continuity of $f$ and continuous spatial Fréchet differentiability $Df$ on $E \times [0, \infty)$ (no time differentiability of $f$ is required).
- Partial derivatives are stated via `HasDerivAt` and `HasFDerivAt`.

Vacuity check: the hypotheses are satisfiable (e.g., $n = 1$, $b = 1$, $g \equiv 0$, $f \equiv 0$, $Df \equiv 0$). Because $f$ is jointly continuous on $E \times [0, \infty)$, for every $t \ge 0$ the integrand $s \mapsto f(x + (s - t) b, s)$ is continuous on $[0, t]$ and hence genuinely interval-integrable, so the integral never defaults to zero. All derivatives are asserted via `HasDerivAt`/`HasFDerivAt`, no division appears, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.TransportConstant`

**Lean:** `PDEBase.FokkerPlanck.transport_nonhomogeneous_solution`, in `PDEBase.FokkerPlanck.TransportConstant`

```lean
PDEBase.FokkerPlanck.transport_nonhomogeneous_solution {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
  {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
  {Df : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  (hf_cont : ContinuousOn (Function.uncurry f) {p | 0 ≤ p.2})
  (hf_fderiv :
    ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t → HasFDerivAt (fun y => f y t) (Df x t) x)
  (hDf_cont : ContinuousOn (Function.uncurry Df) {p | 0 ≤ p.2}) :
  have u := fun x t => g (x - t • b) + ∫ (s : ℝ) in 0..t, f (x + (s - t) • b) s;
  ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2} ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)), u x 0 = g x) ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        0 < t →
          ∃ ut Du,
            HasDerivAt (fun s => u x s) ut t ∧ HasFDerivAt (fun y => u y t) Du x ∧ ut + Du b = f x t
```

**Proof record:** [[Transport-Constant-Nonhomogeneous-Solution.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
