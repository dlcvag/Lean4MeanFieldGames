---
type: "definition"
title: "The maximal subsolution nonpositive on a closed set, $m_\\mu(x, K)$"
summary: "For a Hamiltonian H, a level μ and a set K: the subsolutions of H(x, Du) = μ in ℝⁿ \\ K that are continuous, locally Lipschitz off K and ≤ 0 on K; the critical level μ_*(K); and m_μ(x, K), the supremum of u(x) over those subsolutions."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "maximal-subsolution"]
aliases: ["Definition 2.51 of Tran"]
lean: ["PDEBase.HamiltonJacobi.constrainedSubsolutions", "PDEBase.HamiltonJacobi.criticalSubsolutionLevelOn", "PDEBase.HamiltonJacobi.maximalSubsolutionOn"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, let $\mu \in \mathbb{R}$ and let $K \subseteq \mathbb{R}^n$. Consider the problem
$$
H(x, Du) = \mu \quad \text{in } \mathbb{R}^n \setminus K, \qquad u \le 0 \quad \text{on } K.
$$

1. The **subsolutions constrained by $K$** are the functions $u : \mathbb{R}^n \to \mathbb{R}$ that are continuous on $\mathbb{R}^n$, locally Lipschitz on $\mathbb{R}^n \setminus K$ (Lipschitz near each point of it), a [[Static-Viscosity-Subsolution]] of $H(x, Du) - \mu = 0$ on $\mathbb{R}^n \setminus K$, and satisfy $u(x) \le 0$ for every $x \in K$.
2. The **critical level** $\mu_*(K)$ is the infimum of the levels $\mu$ for which the problem has a subsolution in this sense that is Lipschitz on $\mathbb{R}^n$, as a real number, with Lean's value $0$ when the set of these levels is empty or not bounded below.
3. The **maximal subsolution nonpositive on $K$** is, for $x \in \mathbb{R}^n$,
$$
m_\mu(x, K) = \sup \{ u(x) : u \text{ a subsolution constrained by } K \},
$$
the supremum of a set of real numbers, with Lean's value $0$ when the set is empty or not bounded above.

## Why it matters

With $K = \{0\}$ it is the [[Maximal-Subsolution-With-Vertex]] $m_\mu$ of Section 2.6. For $\mu \ge \mu_*(K)$ it is a viscosity solution off $K$ ([[Maximal-Subsolution-On-Set-Solution]], Theorem 2.52), and it has representation formulas by paths starting in $K$ ([[Maximal-Subsolution-On-Set-Action-Formula]], Theorem 2.53, and [[Front-Propagation-Minimal-Time-From-Set]], Theorem 2.54).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Section 2.7, "Generalizations", `chapter2-HJ.tex`: the problem `eq:max sub K` at lines 1914–1919, the level $\mu_*(K)$ at lines 1928–1931, and Definition 2.51 at lines 1934–1941.
2. Differences from the book:
   - **$C^{0,1}(\mathbb{R}^n \setminus K)$ is read as "locally Lipschitz on the open set $\mathbb{R}^n \setminus K$"** (misprint 46 in `paper_registry/misprints/Tran2021.md`). The book's class is $C(\mathbb{R}^n) \cap C^{0,1}(\mathbb{R}^n \setminus K)$, and its appendix (`appendix-HJ-notions.tex`, lines 186–223) defines $C^{0,1}$ as the bounded Lipschitz functions. That cannot be meant: for $K = \{0\}$ the problem is to reduce to that of Section 2.6, whose class is $\mathrm{Lip}(\mathbb{R}^n)$ and whose maximal subsolution $\mu\lvert x\rvert$ (Example 2.42) is unbounded. Of the two remaining readings, a Lipschitz bound near each point or one Lipschitz bound on all of $\mathbb{R}^n \setminus K$, the first is the one the book's argument uses: it says the proof of Theorem 2.52 "follows exactly" that of Theorem 2.39, which bounds $\lVert Du\rVert_{L^\infty}$ for every member, here on $\mathbb{R}^n \setminus K$, and that bound gives a Lipschitz constant on every ball off $K$ but nothing across $K$, where the members are only continuous. The two readings give different classes: with $K$ the Cantor set, $H(p) = \lvert p\rvert$ and $\mu = 0$, minus the Cantor function (continued by $0$ and $-1$) is locally constant off $K$, so in this class, and not Lipschitz on $\mathbb{R}^n \setminus K$. For a coercive $H$ every continuous viscosity subsolution on $\mathbb{R}^n \setminus K$ is locally Lipschitz there, so under the hypotheses of the theorems the condition only restates what the equation gives.
   - The book defines $m_\mu(\cdot, K)$ for $\mu \ge \mu_*(K)$ only; the definition makes sense for every $\mu$, and the theorems assume what they need.
   - The book also says the definition is equivalent to the one with almost-everywhere subsolutions. That is not part of the definition and is not stated.
   - Junk values: the infimum and the supremum are Lean's $0$ on empty or unbounded sets. For $K$ nonempty and closed and $H$ coercive, the set of levels is nonempty and bounded below when $K \ne \mathbb{R}^n$, so $\mu_*(K)$ is a genuine infimum. It need not be attained when $K$ is unbounded: the class can be empty at $\mu = \mu_*(K)$, and then $m_\mu(\cdot, K)$ is Lean's $0$ where the book's supremum is $-\infty$ (the example with $K = \mathbb{Z}$ in [[Maximal-Subsolution-On-Set-Solution]], finding `TRAN-THM-2-52-ATTAINED`). When the class is nonempty and $H$ is coercive, the supremum is over a set bounded above, by $C_\mu \operatorname{dist}(x, K)$, and is a genuine supremum; this holds for every $\mu > \mu_*(K)$ and whenever $H(x, 0) \le \mu$ for all $x$. Theorem 2.52 assumes the class nonempty, and Theorem 2.53 assumes $H(x, 0) \le \mu$, which holds in Theorem 2.54.
3. Misprints: row 46 of `paper_registry/misprints/Tran2021.md`, the space $C^{0,1}(\mathbb{R}^n \setminus K)$, read as above.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.constrainedSubsolutions`, in `PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.constrainedSubsolutions {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
  (K : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n) → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
