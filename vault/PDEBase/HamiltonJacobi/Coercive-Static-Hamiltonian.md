---
type: "definition"
title: "Coercive static Hamiltonian"
summary: "A Hamiltonian H(x, p) on R^n x R^n that is bounded and uniformly continuous on R^n x B(0, R) for every R and whose infimum over x tends to plus infinity as the norm of p does."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian", "PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $(x, p) \mapsto H(x, p)$. The function $H$ is a **coercive static Hamiltonian** if three conditions hold.

1. (Boundedness on slabs.) For every $R > 0$, the set of values $H(x, p)$ with $x \in \mathbb{R}^n$ and $\|p\| < R$ is bounded.
2. (Uniform continuity on slabs.) For every $R > 0$, the function $(x, p) \mapsto H(x, p)$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$, where $B(0, R)$ is the open ball and the product carries the product metric.
3. (Coercivity.) The function $p \mapsto \inf_{x \in \mathbb{R}^n} H(x, p)$ tends to $+\infty$ as $\|p\| \to \infty$: for every $M$ there is $R$ with $\inf_x H(x, p) \ge M$ whenever $\|p\| \ge R$. The infimum is over the whole space of the first variable.

## Why it matters

This is the hypothesis of Section 1.8 of Tran under which bounded viscosity solutions of the static equation $u + H(x, Du) = 0$ are Lipschitz with an explicit constant ([[Static-Viscosity-Sup-Bound]], [[Static-Viscosity-Lipschitz-Coercive]]), and, for the Cauchy problem, the coercivity used for the space Lipschitz estimate ([[Cauchy-Lipschitz-Estimates]]).

## Behaviour

Condition (1) with $R = \|p\| + 1$ shows that for each fixed $p$ the function $x \mapsto H(x, p)$ is bounded above and below, so the infimum in (3) is over a nonempty set of reals that is bounded below: it is a genuine infimum and never Lean's junk value $0$ for an unbounded-below set. Condition (3) is a statement about the function $p \mapsto \inf_x H(x, p)$, which is finite by (1). Since $B(0, 1)$ contains $0$, the quantity $\sup_x |H(x, 0)|$ is finite, which is used to define the constant $C_0$ of the Perron construction. When $n = 0$ the space is a single point, "tending to infinity as $\|p\| \to \infty$" is empty, and the definition reduces to (1) and (2), which hold automatically: this is a harmless degenerate case. An example satisfying all three conditions is $H(x, p) = \|p\|^2$: it is bounded on $\mathbb{R}^n \times B(0, R)$ by $R^2$, uniformly continuous there (it does not depend on $x$ and is Lipschitz in $p$ on the ball), and $\inf_x H(x, p) = \|p\|^2 \to \infty$. Another is $H(x, p) = \|p\|^2 + \sin x_1$. An example failing coercivity, while satisfying (1) and (2), is $H \equiv 0$, or any $H$ bounded on the whole of $\mathbb{R}^n \times \mathbb{R}^n$.

## Fidelity

1. Tran (2021), the coercivity assumption of Section 1.8, label `con:H-coercive`, `chapter1-HJ.tex`, lines 1506–1511.
2. The structure has three fields: `bdd_ball` (condition 1), `uc_ball` (condition 2) and `coercive` (condition 3), packaged together as one assumption. Differences from the book:
   - The book writes $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$, bounded and uniformly continuous, as one condition; the Lean splits it into the two fields `bdd_ball` and `uc_ball`, with the same meaning. The product $\mathbb{R}^n \times \mathbb{R}^n$ carries the sup metric, which is uniformly equivalent to any other product metric, so the notion of uniform continuity does not depend on the choice. The book's ball is open or closed according to the reading of $B(0, R)$; the Lean takes the open ball, and since $R$ is arbitrary, the two readings give the same condition.
   - The limit $\lim_{|p| \to \infty} \inf_x H(x, p) = +\infty$ is stated in Lean as convergence to $+\infty$ along the filter of complements of bounded sets, which is the same condition; no extra growth rate is asked.
   - The book also says the function is continuous, which follows from uniform continuity on each slab.
3. Vacuity check: the structure is satisfiable, as the example $H(x, p) = \|p\|^2$ shows. The only infimum in the definition is the one in (3); as explained in Behaviour, (1) shows each $x \mapsto H(x, p)$ is bounded below, so the infimum is a genuine real number for every $p$ and the junk value of Lean's infimum of an unbounded-below set is ruled out. No derivative, integral or division appears.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this assumption.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.StaticViscosity`

```lean
PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
