---
type: "theorem"
title: "The maximal subsolution nonpositive on a closed set is a solution off the set"
summary: "For H coercive and convex in p, K closed and nonempty, and μ ≥ μ_*(K) at which the class of subsolutions nonpositive on K is nonempty, the maximal subsolution m_μ(·, K) is Lipschitz near each point of ℝⁿ \\ K with one constant, a viscosity solution of H(x, Du) = μ there, and ≤ 0 on K."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "maximal-subsolution"]
aliases: ["Theorem 2.52 of Tran"]
lean: ["PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-2-52-MAXIMAL-ON-SET"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Coercive-Static-Hamiltonian]] with $p \mapsto H(x, p)$ convex for every $x$, let $K \subseteq \mathbb{R}^n$ be closed and nonempty, and let $\mu \ge \mu_*(K)$, the critical level of [[Maximal-Subsolution-On-Set]], be such that the class of subsolutions constrained by $K$ at level $\mu$ in [[Maximal-Subsolution-On-Set]] is nonempty. Let $m_\mu(\cdot, K)$ be the maximal subsolution nonpositive on $K$ of [[Maximal-Subsolution-On-Set]]. Then:

1. there is $C \ge 0$ such that every point of $\mathbb{R}^n \setminus K$ has a neighbourhood on which $m_\mu(\cdot, K)$ is $C$-Lipschitz;
2. $m_\mu(\cdot, K)$ is a [[Static-Viscosity-Solution]] of $H(x, Du) - \mu = 0$ on $\mathbb{R}^n \setminus K$;
3. $m_\mu(x, K) \le 0$ for every $x \in K$.

## Why it matters

It extends Theorem 2.39 ([[Maximal-Subsolution-Lipschitz]]), the case $K = \{0\}$, to a closed target set: the maximal subsolution of the problem $H(x, Du) = \mu$ off $K$, $u \le 0$ on $K$, solves the equation off $K$. It is the function that [[Maximal-Subsolution-On-Set-Action-Formula]] and [[Front-Propagation-Minimal-Time-From-Set]] represent by paths starting in $K$.

## Proof idea

The book omits the proof, which "follows exactly that of Theorem 2.39". The class is nonempty by hypothesis. Its members have superdifferentials in the bounded set $\{H(x, p) \le \mu\}$, so they are $C_\mu$-Lipschitz on every ball in $\mathbb{R}^n \setminus K$, and $u(x) \le C_\mu \operatorname{dist}(x, K)$ along a segment to a nearest point of $K$, so the supremum is finite; the supremum of the class is a subsolution off $K$ by stability of subsolutions under suprema, and $\le 0$ on $K$; if the supersolution test failed at a point off $K$, a small bump added near that point to a member close to the supremum on a small sphere (the class is closed under finite maxima) would give a member larger than $m_\mu(\cdot, K)$ at that point.

## Fidelity

1. Tran (2021), Theorem 2.52, label `thm: maximal subsolution m-mu K`, `chapter2-HJ.tex`, lines 1950–1953, under `con:H-maximal-sub-coercive` (lines 1461–1468). The book omits the proof (line 1956).
2. Differences from the book:
   - The book's `con:H-maximal-sub-coercive` is [[Coercive-Static-Hamiltonian]] together with convexity in $p$.
   - **$K$ nonempty is added.** For $K = \emptyset$ the class contains all constants and the supremum is $+\infty$. The book's $K$ is a "given closed set" and the section is about a nonempty target.
   - **The class of subsolutions is assumed nonempty at the level $\mu$** (finding `TRAN-THM-2-52-ATTAINED`). The book states the theorem for every $\mu \ge \mu_*(K)$, but $\mu_*(K)$ is an infimum that need not be attained when $K$ is unbounded. Take $n = 1$, $K = \mathbb{Z}$, $b(x) = 1/\sqrt{1 + x^2}$ and $H(x, p) = (p - b(x))^2$, which is coercive, convex and bounded and uniformly continuous on strips. For $\delta > 0$ the function $\operatorname{asinh}(x) - \delta\lvert x\rvert - M_\delta$ is Lipschitz, $\le 0$, and a subsolution at level $\delta^2$, and no level below $0$ has a subsolution, so $\mu_*(K) = 0$. At $\mu = 0$ a member must have $u' = b$ almost everywhere off $\mathbb{Z}$, so $u = \operatorname{asinh} + c$ by continuity, which is positive at large integers: the class is empty, $m_0(\cdot, K)$ is Lean's $0$ (the book's $-\infty$), and the constant $0$ fails the subsolution test at $x = 1/2$, where $H(1/2, 0) = 4/5 > 0$. The book's proof, that of Theorem 2.39, uses a member of the class (the Perron method starts from one), so the hypothesis is what it needs. It holds for every $\mu > \mu_*(K)$, since a Lipschitz subsolution at a lower level is one at $\mu$, and whenever $H(x, 0) \le \mu$ for all $x$, since then $0$ is a member.
   - **"$m_\mu(\cdot, K) \in C^{0,1}(\mathbb{R}^n \setminus K)$" is read as item 1**: a Lipschitz bound near each point off $K$ with one constant, which is what the proof of Theorem 2.39 gives ($\lVert Dm_\mu\rVert_{L^\infty} \le C_\mu$, here on $\mathbb{R}^n \setminus K$). The book's appendix defines $C^{0,1}$ as bounded and Lipschitz, which $m_\mu(\cdot, \{0\}) = \mu\lvert x\rvert$ of Example 2.42 is not, and a bound across $K$ does not follow from that proof (misprint 46 in `paper_registry/misprints/Tran2021.md`, and the class in [[Maximal-Subsolution-On-Set]] is read the same way).
   - "A viscosity solution to `eq:max sub K`" is read as items 2 and 3: the equation off $K$ and the inequality on $K$. Continuity of $m_\mu(\cdot, K)$ on all of $\mathbb{R}^n$ is not asserted, as the book does not assert it.
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert$, $K = \{0\}$ and $\mu = 1$, where the class contains $0$ and $m_1(x, K) = \lvert x\rvert$. Junk values: $\mu_*(K)$ is a genuine infimum when $K \ne \mathbb{R}^n$ (the levels are bounded below by coercivity and contain $\sup_x H(x, 0)$); for $K = \mathbb{R}^n$ items 1 and 2 are about the empty set and item 3 holds since every member of the class is $\le 0$.
4. Misprints: rows 46 (the space $C^{0,1}(\mathbb{R}^n \setminus K)$) and 47 (the critical level not attained) of `paper_registry/misprints/Tran2021.md`; row 47 is finding `TRAN-THM-2-52-ATTAINED` in `paper_registry/Tran2021.toml`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian H)
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hK_ne : K.Nonempty) {μ : ℝ}
  (hμ : PDEBase.HamiltonJacobi.criticalSubsolutionLevelOn H K ≤ μ)
  (hne : (PDEBase.HamiltonJacobi.constrainedSubsolutions H μ K).Nonempty) :
  (∃ C,
      ∀ x ∈ Kᶜ,
        ∃ t ∈ nhds x, LipschitzOnWith C (PDEBase.HamiltonJacobi.maximalSubsolutionOn H μ K) t) ∧
    PDEBase.HamiltonJacobi.IsStaticViscositySolution Kᶜ (fun x x_1 p => H x p - μ)
        (PDEBase.HamiltonJacobi.maximalSubsolutionOn H μ K) ∧
      ∀ x ∈ K, PDEBase.HamiltonJacobi.maximalSubsolutionOn H μ K x ≤ 0
```

**Proof record:** [[Maximal-Subsolution-On-Set-Solution.proof]]

## Lean dependencies

- [[Coercive-Static-Hamiltonian]]
- [[Maximal-Subsolution-On-Set]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
