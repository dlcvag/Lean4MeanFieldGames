---
type: "theorem"
title: "Action formula for the maximal subsolution nonpositive on a closed set"
summary: "For H uniformly continuous on slabs, convex and uniformly superlinear in p, with Legendre transform L, K closed and nonempty, μ with H(y, 0) ≤ μ for all y, and x ∉ K: m_μ(x, K) is the infimum of ∫₀ᵗ (L(γ, γ') + μ) ds over absolutely continuous paths from K to x. The book assumes only μ ≥ μ_*(K), under which the formula is false."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "maximal-subsolution", "optimal-control"]
aliases: ["Theorem 2.53 of Tran"]
lean: ["PDEBase.HamiltonJacobi.maximalSubsolutionOn_isGLB_pathActionSet"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-2-53-ACTION-ON-SET"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy the hypotheses of [[Maximal-Subsolution-Action-Formula]]: bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$, convex in $p$, and uniformly superlinear. Let $L$ be the [[Lagrangian-Of-Hamiltonian]]. Let $K \subseteq \mathbb{R}^n$ be closed and nonempty, and let $\mu \in \mathbb{R}$ with
$$
H(y, 0) \le \mu \qquad \text{for every } y \in \mathbb{R}^n .
$$
Then for every $x \notin K$, the maximal subsolution $m_\mu(x, K)$ of [[Maximal-Subsolution-On-Set]] is the greatest lower bound of the [[Path-Action-Set]] of $L$, $\mu$, $K$ and $x$:
$$
m_\mu(x, K) = \inf \Bigl\{ \int_0^t \bigl( L(\gamma(s), \gamma'(s)) + \mu \bigr)\,ds \,:\, t > 0,\ \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) \in K,\ \gamma(t) = x \Bigr\}.
$$

## Why it matters

It extends [[Maximal-Subsolution-Action-Formula]] from a point to a closed target set: $m_\mu(x, K)$ is the least cost of reaching $x$ from $K$. The hypothesis $H(y, 0) \le \mu$ is equivalent to $L + \mu \ge 0$, under which passing through $K$ never lowers the cost; it holds in the front propagation case $H = a(x)\lvert p\rvert$, $\mu = 1$ ([[Front-Propagation-Minimal-Time-From-Set]]).

## Proof idea

The book skips the proof. Under $L + \mu \ge 0$ the proof of Theorem 2.47 adapts. For a member $u$ of the class and a path from $K$ to $x$, let $\tau$ be the last time the path is in $K$; on $(\tau, t]$ the path stays in $\mathbb{R}^n \setminus K$, where $u$ is a locally Lipschitz subsolution, so $u(x) - u(\gamma(\tau)) \le \int_\tau^t (L + \mu)\,ds \le \int_0^t (L + \mu)\,ds$, and $u(\gamma(\tau)) \le 0$. Conversely, the infimum $w$, extended by $0$ on $K$, satisfies $0 \le w(x) \le C\,\mathrm{dist}(x, K)$ (straight paths from a nearest point of $K$), so it is continuous; it satisfies the dynamic programming principle off $K$, hence is a subsolution there, and so it belongs to the class.

## Fidelity

1. Tran (2021), Theorem 2.53, label `thm: representation of m-mu K`, `chapter2-HJ.tex`, lines 1960–1969, under `con:H-maximal-sub-superlinear` (lines 1708–1714). The book skips the proof (line 1985).
2. Differences from the book:
   - **The hypothesis $H(y, 0) \le \mu$ for all $y$ replaces the book's $\mu \ge \mu_*(K)$, which isn't enough for the formula.** Paths in the formula may pass through $K$, where members of the class satisfy no equation, and when $L + \mu$ takes negative values such passages lower the action below $m_\mu(x, K)$. Two counterexamples, with $n = 1$:
     - $H(x, p) = (p - 1)^2$, so $L(v) = v + v^2/4$, $K = [0, 2]$, $\mu = 0 = \mu_*(K) = \mu_*$, $x = -1$. A member $u$ of the class has $u' = 1$ almost everywhere on $(-\infty, 0)$ and $u(0) \le 0$, so $m_0(-1, K) = -1$, attained by $\min(x, 0)$ on $(-\infty, 2]$ continued by $x - 2$. The straight path from $2$ to $-1$ in time $t$ has action $-3 + 9/(4t)$, so the infimum is at most $-3$.
     - $H(x, p) = p^2 + c(x)$ with $c(x) = 2\max(0, 1 - \lvert x\rvert)$, $K = [-1, 1]$, $\mu = 0 = \mu_*(K)$, $x = 2$: the zero function is in the class, so $m_0(2, K) \ge 0$, while resting at $0$ for time $T$ costs $-2T$, so the infimum is $-\infty$.
     The added hypothesis makes $L + \mu \ge 0$, implies $\mu \ge \mu_*$ and $\mu \ge \mu_*(K)$ (the zero function is a subsolution), and keeps the book's formula. For $K = \{0\}$ the book's Theorem 2.47 needs no such hypothesis. Finding `TRAN-THM-2-53-PATHS` in `paper_registry/Tran2021.toml`, row 40 of `paper_registry/misprints/Tran2021.md`. Other repairs are possible, and none is evidently the author's; this one is the weakest simple condition found under which the printed formula holds for every closed $K$.
   - The book states the formula for $x \in \mathbb{R}^n \setminus K$, as here, and as a greatest lower bound here; paths with non-integrable action are left out ([[Path-Action-Set]]).
   - $K$ nonempty is added, as in [[Maximal-Subsolution-On-Set-Solution]].
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$, $\mu = 1$ and any closed nonempty $K$, where both sides are $\mathrm{dist}(x, K)$, the cost of the straight path from a nearest point, $\inf_t(d^2/(4t) + t) = d$. The set is nonempty for every $x$.
4. Misprints: row 40 of `paper_registry/misprints/Tran2021.md`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isGLB_pathActionSet`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.maximalSubsolutionOn_isGLB_pathActionSet {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x q : EuclideanSpace ℝ (Fin n)), ‖q‖ < R → |H x q| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hH_sup : ∀ (K : ℝ), ∃ R, ∀ (x q : EuclideanSpace ℝ (Fin n)), R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
  {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hK_ne : K.Nonempty) {μ : ℝ}
  (hμ : ∀ (y : EuclideanSpace ℝ (Fin n)), H y 0 ≤ μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) :
  IsGLB
    (PDEBase.HamiltonJacobi.pathActionSet (PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H) μ K x)
    (PDEBase.HamiltonJacobi.maximalSubsolutionOn H μ K x)
```

**Proof record:** [[Maximal-Subsolution-On-Set-Action-Formula.proof]]

## Lean dependencies

- [[Lagrangian-Of-Hamiltonian]]
- [[Maximal-Subsolution-On-Set]]
- [[Path-Action-Set]]
<!-- generated:end -->
