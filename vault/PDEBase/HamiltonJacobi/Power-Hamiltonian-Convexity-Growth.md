---
type: "theorem"
title: "Convexity, superlinearity and coercivity of the power Hamiltonian"
summary: "For H(x, p) = |p|^m + V(x) with V bounded: H is convex in p exactly when m >= 1 (for m > 0, n >= 1); it is uniformly superlinear when m > 1; and for m = 1 it is coercive but not superlinear."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.powerHamiltonian_convexOn_iff", "PDEBase.HamiltonJacobi.powerHamiltonian_uniform_superlinear", "PDEBase.HamiltonJacobi.powerHamiltonian_tendsto_iInf_div_norm", "PDEBase.HamiltonJacobi.powerHamiltonian_one_coercive", "PDEBase.HamiltonJacobi.powerHamiltonian_one_not_superlinear"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MechanicalHamiltonian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V : \mathbb{R}^n \to \mathbb{R}$, let $m \in \mathbb{R}$, and let $H(x, p) = \Vert p \Vert^m + V(x)$, with the real power.

1. If $n \ge 1$ and $m > 0$, then for each $x$ the function $p \mapsto H(x, p)$ is convex on $\mathbb{R}^n$ if and only if $m \ge 1$. (Here $V$ is arbitrary.)

Suppose now that $V$ is bounded: $|V(x)| \le C$ for some $C$ and all $x$.

2. If $m > 1$, then $H$ is uniformly superlinear in $p$: for every $K \in \mathbb{R}$ there is $R$ with $K \Vert p \Vert \le H(x, p)$ for all $x$ and all $p$ with $\Vert p \Vert \ge R$. Equivalently, $\inf_{x} H(x, p) / \Vert p \Vert \to +\infty$ as $\Vert p \Vert \to \infty$.
3. If $m = 1$, then $\inf_{x} H(x, p) \to +\infty$ as $\Vert p \Vert \to \infty$ (coercivity), and, if $n \ge 1$, $\inf_{x} H(x, p) / \Vert p \Vert$ does not tend to $+\infty$ (so $H$ is not superlinear).

The infima over $x$ are infima of real numbers, which are genuine since $V$ is bounded.

## Why it matters

It calibrates the standing assumption `Legendre transform H` of Tran's Section 2.3 (convex and superlinear in $p$), under which the Legendre transform is well behaved ([[Legendre-Transform-Duality]]), against the weaker coercivity assumption of Section 2.5 ([[Convex-Subsolution-Ae-Characterization]]).

## Proof idea

For $m \ge 1$, $p \mapsto \Vert p \Vert^m$ is the composition of the convex norm with the convex increasing map $r \mapsto r^m$ on $[0, \infty)$; for $0 < m < 1$, convexity fails along a line through $0$, since $t \mapsto |t|^m$ is not convex. For $m > 1$, $\Vert p \Vert^{m-1} \to \infty$ dominates the bounded $V$. For $m = 1$, $\inf_x H(x, p) \ge \Vert p \Vert - C \to \infty$, while $(\Vert p \Vert + V(x))/\Vert p \Vert \le 1 + C/\Vert p \Vert$ stays bounded.

## Fidelity

1. Tran (2021), Example 2.12, `chapter2-HJ.tex`, lines 475–485, with the superlinearity of the standing assumption `Legendre transform H` (lines 466–472).
2. Differences from the book:
   - The book takes $V \in \mathrm{BUC}(\mathbb{R}^n)$; the Lean asks only that $V$ be bounded for items 2 and 3, and nothing for item 1. Uniform continuity is not used.
   - **Restricted: item 1 assumes $m > 0$**, a hypothesis the book does not state. The book's equivalence "convex in $p$ if and only if $m \ge 1$" leaves out the degenerate case $m = 0$: $\Vert p \Vert^0 = 1$ for $p \ne 0$, and its continuous extension to $p = 0$ is $1$, so $H = 1 + V(x)$ is convex in $p$ although $m \ge 1$ fails. For $m < 0$, $\Vert p \Vert^m$ has no finite value at $p = 0$, and Lean's real power gives it a conventional one. Item 1 is also stated for $n \ge 1$, since for $n = 0$ every function is convex.
   - Superlinearity is given in two forms, the book's limit of $\inf_x H(x, p)/\Vert p \Vert$ and an equivalent quantified form.
   - The book's third bullet, the words subquadratic, quadratic and superquadratic, is terminology with nothing to prove.
   So items 2 and 3 are the book's full statements, and item 1 is its equivalence restricted to $m > 0$.
3. Vacuity check: the hypotheses are satisfiable, for example $V = 0$, $C = 0$. The infima over $x$ are of families bounded below by $\Vert p \Vert^m - C$, so they are genuine; the division by $\Vert p \Vert$ is only considered for $\Vert p \Vert$ large, through the filter of $\Vert p \Vert \to \infty$.
4. Misprints: row 91 of `paper_registry/misprints/Tran2021.md` records that the book leaves the exponent unrestricted; the formal statement reads item 1 for $m > 0$ and $n \ge 1$, as item 2 above says.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MechanicalHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.powerHamiltonian_convexOn_iff`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`

```lean
PDEBase.HamiltonJacobi.powerHamiltonian_convexOn_iff {n : ℕ} (hn : 1 ≤ n)
  (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) {m : ℝ} (hm : 0 < m) :
  (ConvexOn ℝ Set.univ fun p => ‖p‖ ^ m + V x) ↔ 1 ≤ m
```

**Proof record:** [[Power-Hamiltonian-Convexity-Growth.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
