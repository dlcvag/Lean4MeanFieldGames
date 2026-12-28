---
type: "theorem"
title: "The maximal solution of $a(x)\\lvert Du\\rvert = 1$ off a closed set is the minimal time from the set"
summary: "For a uniformly continuous with 0 < α ≤ a ≤ β, K closed and nonempty, and x ∉ K, the maximal subsolution m_1(x, K) of H(x, p) = a(x)|p| at level 1 is the minimal time to reach x from K along absolutely continuous paths with |γ'| ≤ a(γ)."
tags: ["pde", "hamilton-jacobi", "front-propagation", "maximal-subsolution", "optimal-control"]
aliases: ["Theorem 2.54 of Tran"]
lean: ["PDEBase.HamiltonJacobi.maximalSubsolutionOn_front_isGLB_minimalTimeSet"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-2-54-MINIMAL-TIME-SET"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $a : \mathbb{R}^n \to \mathbb{R}$ be uniformly continuous, with constants $0 < \alpha \le \beta$ such that $\alpha \le a(x) \le \beta$ for every $x$. Let $K \subseteq \mathbb{R}^n$ be closed and nonempty. Then for every $x \notin K$, the maximal subsolution $m_1(x, K)$ of [[Maximal-Subsolution-On-Set]] for $H(x, p) = a(x)\lvert p\rvert$ at level $1$ is the greatest lower bound of the [[Minimal-Time-Set]] of $a$, $K$ and $x$:
$$
m_1(x, K) = \inf \bigl\{ t > 0 : \exists\, \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) \in K,\ \gamma(t) = x,\ \lvert\gamma'(s)\rvert \le a(\gamma(s)) \text{ a.e.} \bigr\}.
$$

## Why it matters

It is the minimal time function of front propagation from a closed set $K$, extending [[Front-Propagation-Minimal-Time]] ($K = \{0\}$): $m_1(x, K)$ is the time at which a front started on $K$ and moving with normal speed $a$ reaches $x$.

## Proof idea

The book skips the proof. A member $u$ of the class satisfies $\lvert Du\rvert \le 1/a$ off $K$ and $u \le 0$ on $K$; along an admissible path from $K$ to $x$, from its last time $\tau$ in $K$, $u(x) \le u(\gamma(\tau)) + (t - \tau) \le t$. Conversely the minimal time $T$ vanishes on $K$, is Lipschitz with $T \le \mathrm{dist}(\cdot, K)/\alpha$, and satisfies the dynamic programming principle, so it is a member of the class.

## Fidelity

1. Tran (2021), Theorem 2.54, label `thm: representation of m-1 front K`, `chapter2-HJ.tex`, lines 1974–1982, with `eq:front a` (lines 1850–1856) and `eq:max sub K` (lines 1915–1921). The book skips the proof (line 1985).
2. Differences from the book:
   - $K$ nonempty is added, as in [[Maximal-Subsolution-On-Set-Solution]].
   - The book's "maximal solution $m_1(\cdot, K)$" is the [[Maximal-Subsolution-On-Set]] at level $1 \ge 0 \ge \mu_*(K)$; the equality is stated as a greatest lower bound.
   - Unlike Theorem 2.53 ([[Maximal-Subsolution-On-Set-Action-Formula]]), the printed formula needs no repair: the Lagrangian of $a(x)\lvert p\rvert$ plus $1$ is $1$ on admissible velocities, so passing through $K$ only adds time, and $H(x, 0) = 0 \le 1$.
3. Vacuity check: for $a \equiv 1$ both sides are $\mathrm{dist}(x, K)$; the set is nonempty for every $x$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.54.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolutionOn_front_isGLB_minimalTimeSet`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.maximalSubsolutionOn_front_isGLB_minimalTimeSet {n : ℕ}
  {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ} (ha_uc : UniformContinuous a) (hα : 0 < α)
  (haα : ∀ (x : EuclideanSpace ℝ (Fin n)), α ≤ a x)
  (haβ : ∀ (x : EuclideanSpace ℝ (Fin n)), a x ≤ β) {K : Set (EuclideanSpace ℝ (Fin n))}
  (hK : IsClosed K) (hK_ne : K.Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) :
  IsGLB (PDEBase.HamiltonJacobi.minimalTimeSet a K x)
    (PDEBase.HamiltonJacobi.maximalSubsolutionOn (fun y p => a y * ‖p‖) 1 K x)
```

**Proof record:** [[Front-Propagation-Minimal-Time-From-Set.proof]]

## Lean dependencies

- [[Maximal-Subsolution-On-Set]]
- [[Minimal-Time-Set]]
<!-- generated:end -->
