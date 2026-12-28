---
type: "theorem"
title: "The effective Hamiltonian as the large-time Lagrangian average (Theorem 4.16)"
summary: "For a continuous periodic Hamiltonian that is convex and superlinear in p, -u_p(y, t)/t tends to Hbar(p) uniformly in y as t tends to infinity, where u_p is the zero-data Cauchy value function of L(z, v) - p . v; equivalently the supremum over paths of the time average of p . gamma' - L tends to Hbar(p)."
tags: ["pde", "hamilton-jacobi", "homogenization", "optimal-control"]
aliases: ["Theorem 4.16 of Tran"]
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_sSup_lagrangian_average"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] such that for every $y \in \mathbb{R}^n$ the function $p \mapsto H(y, p)$ is convex on $\mathbb{R}^n$ and has [[Superlinear-Growth]]. Let $L = L_H$ be its Legendre transform ([[Lagrangian-Of-Hamiltonian]]), let $p \in \mathbb{R}^n$, and let $\overline{H}(p)$ be the [[Effective-Hamiltonian]]. Then, as $t \to \infty$ and uniformly in $y \in \mathbb{R}^n$:

1. $-\dfrac{u_p(y, t)}{t} \to \overline{H}(p)$, where $u_p$ is the [[Cauchy-Value-Function]] of the Lagrangian $(z, v) \mapsto L(z, v) - p \cdot v$ with zero initial datum.
2. $\displaystyle \sup_\omega \frac1t \int_0^t \big(p \cdot \omega(s) - L(\gamma(s), \omega(s))\big)\, ds \to \overline{H}(p)$, where the supremum is over the velocities $\omega$ admissible for the Cauchy problem ending at $y$ at time $t$ (integrable, with $L(\gamma, \omega)$ integrable) and $\gamma(s) = y + \int_t^s \omega$ is their path ([[Velocity-Path]]), so that $\gamma(t) = y$.

## Why it matters

It expresses the effective Hamiltonian, defined through the cell problem, as the long-time average reward of a control problem, so $\overline{H}$ can be bounded below by testing a single path. This is how the book shows that $\overline{H}$ has no flat part along an unbounded curve of zeros of the potential ([[Effective-Hamiltonian-No-Flat-Part]]).

## Proof idea

By [[Lagrangian-Shift-Formula]] the Lagrangian of $H(y, p + \cdot)$ is $L - p \cdot v$, and by [[Periodic-Convex-Uniform-Superlinearity]] the shifted Hamiltonian is uniformly superlinear, so the optimal control formula applies ([[Cauchy-Value-Viscosity-Solution]]): the zero-data value function $u_p$ is a viscosity solution of $w_t + H(y, p + Dw) = 0$, with $w(0, \cdot) = 0$. It is continuous and bounded on every strip by [[Cauchy-Value-Zero-Data-Lipschitz]]. Theorem 4.12 ([[Effective-Hamiltonian-Large-Time]]) then gives $u_p(y, t)/t \to -\overline{H}(p)$ uniformly in $y$, which is the first form. The second form is the first one rewritten: for $t > 0$ the supremum of the time averages is $-u_p(y, t)/t$, the infimum of the actions of $L - p\cdot v$ having changed sign.

## Fidelity

1. Tran (2021), Theorem 4.16, label `thm:H bar large time average via L`, `chapter-periodic.tex`, statement lines 1023–1030, proof lines 1034–1047. The book writes $\overline{H}(p) = \lim_{t\to\infty} \sup_{\gamma(\cdot)} \frac1t \int_0^t (p \cdot \gamma' - L(\gamma, \gamma'))\, ds$ for each fixed $p$.
2. Differences from the book:
   - **The path class and the endpoint.** The printed statement does not say over which paths $\gamma$ the supremum runs, nor where they end. Following the proof, which writes the supremum as $-w(y, t)$ for the solution $w$ of the Cauchy problem and the optimal control formula $w(y, t) = \inf_{\gamma(t) = y}\ldots$ (lines 1041–1044), the Lean takes paths with $\gamma(t) = y$, and the convergence is uniform in $y$, the book's "uniformly for $y \in \mathbb{T}^n$" of Theorem 4.12 (line 1038). The free-endpoint supremum, which the printed statement may also mean, equals the supremum over $y$ of the fixed-endpoint ones, so it converges to $\overline{H}(p)$ too by uniformity. Finding `TRAN-DEF-2-22-AC` (Definition 2.22 and Remark 2.23, on the two readings of the infimum) fixes the class: the paths are absolutely continuous, $\gamma(s) = y + \int_t^s \omega$ with $\omega \in L^1$, as in [[Cauchy-Value-Function]], and not curves with an almost-everywhere derivative. The Lean also asks $L(\gamma, \omega)$ to be integrable, so that no path with a junk integral competes.
   - **Torus versus $\mathbb{R}^n$.** The book works on $\mathbb{T}^n$; here $H$ lives on $\mathbb{R}^n \times \mathbb{R}^n$, is $\mathbb{Z}^n$-periodic in $y$, and paths are lifts. A path on the torus lifts to $\mathbb{R}^n$ once its starting point is fixed, and the action only sees $\gamma$ through $\mathbb{Z}^n$-periodic functions, so the two settings agree.
   - **Two forms.** The book states the supremum form only. The Lean states it and also the value-function form (1), which is the one the proof gives and which carries the two forms' common content. The two are tied by the identity $\sup_\omega \frac1t\int_0^t (p\cdot\omega - L) = -u_p(y, t)/t$ for $t > 0$.
   - **Hypotheses.** The book assumes "(H periodic)", convexity and superlinearity (lines 1023–1025); the Lean assumes the full standing assumptions of Chapter 4, (H periodic) and (H coercive) (lines 68–77), as [[Periodic-Coercive-Hamiltonian]], together with convexity and superlinearity at every $y \in \mathbb{R}^n$.
   - **Real-valued Legendre transform.** The book's $L$ is the Legendre transform of $H(y, \cdot)$. [[Lagrangian-Of-Hamiltonian]] is real valued, with the junk value $0$ where the supremum is infinite; superlinearity at every $y$ excludes it.
3. Vacuity check: every hypothesis can hold, e.g. $H(y, p) = \frac12\lVert p\rVert^2 - V(y)$ with $V$ continuous and periodic. The supremum in (2) is a genuine one: for $t > 0$ the set of averages is nonempty (the constant velocity $0$ is admissible) and bounded above, because the shifted Lagrangian $L - p \cdot v$ is bounded below (a fact the proof establishes), so every action is bounded below by a multiple of $t$; hence Lean's value $0$ for the supremum of an empty or unbounded set is never used. The quantities $-u_p/t$ and $\frac1t\int$ divide by $t$, which is positive for large $t$, the only range the limit sees. For $H = \frac12\lVert p\rVert^2$ one has $L = \frac12\lVert v\rVert^2$, $\overline{H}(p) = \frac12\lVert p\rVert^2$, and the supremum is $\frac12\lVert p\rVert^2$ for every $t$, attained by the velocity $p$.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.16.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y))
  (hsup : ∀ (y : EuclideanSpace ℝ (Fin n)), PDEBase.HamiltonJacobi.Superlinear (H y))
  (p : EuclideanSpace ℝ (Fin n)) :
  TendstoUniformly
    (fun t y =>
      -PDEBase.Control.cauchyValue
            (fun z v => PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H z v - inner ℝ p v)
            (fun x => 0) y t /
        t)
    (fun x => PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) Filter.atTop
```

**Proof record:** [[Effective-Hamiltonian-Lagrangian-Average.proof]]

## Lean dependencies

- [[Cauchy-Value-Function]]
- [[Effective-Hamiltonian]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Superlinear-Growth]]
- [[Velocity-Path]]
<!-- generated:end -->
