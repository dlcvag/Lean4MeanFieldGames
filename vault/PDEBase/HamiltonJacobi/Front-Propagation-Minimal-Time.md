---
type: "theorem"
title: "The maximal solution of $a(x)\\lvert Du\\rvert = 1$ pointed at $0$ is a minimal time"
summary: "For a uniformly continuous with 0 < α ≤ a ≤ β, the maximal subsolution m_1 of H(x, p) = a(x)|p| at level 1 is the minimal time to reach x from 0 along absolutely continuous paths with |γ'| ≤ a(γ)."
tags: ["pde", "hamilton-jacobi", "front-propagation", "maximal-subsolution", "optimal-control"]
aliases: ["Theorem 2.49 of Tran"]
lean: ["PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_minimalTimeSet"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-2-49-MINIMAL-TIME"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $a : \mathbb{R}^n \to \mathbb{R}$ be uniformly continuous, with constants $0 < \alpha \le \beta$ such that $\alpha \le a(x) \le \beta$ for every $x$. Let $m_1$ be the [[Maximal-Subsolution-With-Vertex]] of $H(x, p) = a(x)\lvert p\rvert$ at level $1$, the maximal solution of
$$
a(x)\lvert Du\rvert = 1 \ \text{ in } \mathbb{R}^n \setminus \{0\}, \qquad u(0) = 0.
$$
Then for every $x \in \mathbb{R}^n$, $m_1(x)$ is the greatest lower bound of the [[Minimal-Time-Set]] of $a$, $\{0\}$ and $x$:
$$
m_1(x) = \inf \bigl\{ t > 0 : \exists\, \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) = 0,\ \gamma(t) = x,\ \lvert\gamma'(s)\rvert \le a(\gamma(s)) \text{ a.e.} \bigr\}.
$$

## Why it matters

It is the representation formula for first-order front propagation: $m_1(x)$ is the first time a front started at $0$ and moving with normal speed $a$ reaches $x$. The Hamiltonian $a(x)\lvert p\rvert$ is convex and coercive but not superlinear, so [[Maximal-Subsolution-Action-Formula]] does not apply directly; its Lagrangian is $0$ for $\lvert v\rvert \le a(x)$ and $+\infty$ otherwise, and the action formula with $\mu = 1$ becomes the minimal time.

## Proof idea

The book leaves the proof as an exercise, similar to that of Theorem 2.47. A Lipschitz subsolution $u$ with $u(0) = 0$ satisfies $\lvert Du\rvert \le 1/a$ almost everywhere, so after mollification $u(x) \le \int_0^t Du^\varepsilon(\gamma)\cdot\gamma'\,ds + o(1) \le t + o(1)$ along any admissible path; the minimal time $T(x)$ satisfies the dynamic programming principle, and testing it along straight paths of speed $a(x)$ gives $a(x)\lvert D\phi(x)\rvert \le 1$, with $T(0) = 0$.

## Fidelity

1. Tran (2021), Theorem 2.49, label `thm: representation of m-1 front`, `chapter2-HJ.tex`, lines 1888–1895, with the problem `eq:front maximal sub` (lines 1843–1849) and the assumption `eq:front a` (lines 1850–1856). The book gives no proof (line 1897).
2. Differences from the book:
   - The book's "$a \in \mathrm{BUC}(\mathbb{R}^n)$" is uniform continuity; boundedness follows from $\alpha \le a \le \beta$.
   - The maximal solution is the library's [[Maximal-Subsolution-With-Vertex]] at level $1$, which is $\ge \mu_* = 0$.
   - The equality is stated as a greatest lower bound.
3. Vacuity check: the hypotheses hold for $a \equiv 1$, where both sides are $\lvert x\rvert$ ([[Norm-Hamiltonian-Maximal-Subsolution]]); the set is nonempty for every $x$ (straight paths at speed $\alpha$).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.49.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_minimalTimeSet`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_minimalTimeSet {n : ℕ}
  {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ} (ha_uc : UniformContinuous a) (hα : 0 < α)
  (haα : ∀ (x : EuclideanSpace ℝ (Fin n)), α ≤ a x)
  (haβ : ∀ (x : EuclideanSpace ℝ (Fin n)), a x ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
  IsGLB (PDEBase.HamiltonJacobi.minimalTimeSet a {0} x)
    (PDEBase.HamiltonJacobi.maximalSubsolution (fun y p => a y * ‖p‖) 1 x)
```

**Proof record:** [[Front-Propagation-Minimal-Time.proof]]

## Lean dependencies

- [[Maximal-Subsolution-With-Vertex]]
- [[Minimal-Time-Set]]
<!-- generated:end -->
