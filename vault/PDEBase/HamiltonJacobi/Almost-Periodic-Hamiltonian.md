---
type: "definition"
title: "Hamiltonian almost periodic in the space variable"
summary: "H(y, p) is almost periodic in y if, for every R > 0, its restriction to R^n x closed ball(0, R) is bounded and uniformly continuous and its translates H(. + z, .) form a relatively compact family in the uniform norm."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace", "PDEBase.HamiltonJacobi.translateInSpace"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, written $H(y, p)$. For $R > 0$ let $K_R = \mathbb{R}^n \times \overline{B}(0, R)$, where $\overline{B}(0, R)$ is the closed ball, with the product metric, and let $C_b(K_R)$ be the bounded continuous functions on $K_R$ with the uniform norm. For $h \in C_b(K_R)$ and $z \in \mathbb{R}^n$, the space translate of $h$ is $(y, p) \mapsto h(y + z, p)$, again in $C_b(K_R)$.

$H$ is *almost periodic in $y$* if for every $R > 0$ there is $h \in C_b(K_R)$ such that

1. $h(y, p) = H(y, p)$ for every $(y, p) \in K_R$;
2. $h$ is uniformly continuous on $K_R$; and
3. the family of space translates $\{h(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $C_b(K_R)$.

Equivalently: for every $R > 0$ the restriction of $H$ to $K_R$ is bounded and uniformly continuous, and its space translates form a relatively compact family in the uniform norm on $K_R$.

## Why it matters

This is the standing assumption of Chapter 5 of Tran's book, together with uniform coercivity in $p$: homogenization of $u^\varepsilon_t + H(x/\varepsilon, Du^\varepsilon) = 0$ when the medium is almost periodic rather than periodic. Compactness of the translates replaces the compactness of the torus used in the periodic theory. A Hamiltonian that does not depend on $p$ is almost periodic in $y$ exactly when it is an [[Almost-Periodic-Function]], and a separable Hamiltonian $G(p) - V(y)$ with $G$ continuous and $V$ almost periodic is almost periodic in $y$; [[Quasi-Periodic-Hamiltonian-Example]] is of this form.

## Behaviour

Since the function $h$ of the definition is determined by $H$ on $K_R$, the existential quantifier only packages the restriction of $H$ as a bounded continuous function. The definition implies that $H$ is continuous on $\mathbb{R}^n \times \mathbb{R}^n$, because every point has a neighbourhood $\mathbb{R}^n \times B(0, R)$ on which $H$ agrees with a continuous $h$. Relative compactness is equivalent to total boundedness of the translates (`isAlmostPeriodicInSpace_iff_totallyBounded`). Every Hamiltonian that is continuous and $\mathbb{Z}^n$-periodic in $y$ satisfies the definition. The Hamiltonian $H(y, p) = \lvert p \rvert$ is almost periodic in $y$; $H(y, p) = \lvert p \rvert - \arctan y_1$ is not, since its translates in $y$ have no uniformly convergent subsequence.

## Fidelity

Tran (2021), Definition 5.3 (`def: almost periodic H`), `chapter-almostperiodic.tex`, lines 95–102. The book takes $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ and asks, for each $R > 0$, that $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ be relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$. Differences:

- Continuity of $H$ is not a separate hypothesis in the Lean. It follows from the definition, as said under Behaviour, so the two notions agree.
- The book's membership of the translates in $\mathrm{BUC}(K_R)$ is the Lean's conditions 1 and 2 (boundedness comes from $h \in C_b(K_R)$, uniform continuity is condition 2). Relative compactness is taken in $C_b(K_R)$, which has the same closure for these functions, since $\mathrm{BUC}(K_R)$ is a closed subspace with the same norm (as for [[Almost-Periodic-Function]]).
- The ball is closed, as in the book ($\overline{B}(0, R)$), and is the subtype `Metric.closedBall 0 R`; the product carries Mathlib's product (maximum) metric, which gives the same uniform structure as any other product metric.
- `translateInSpace h z` is built with the bound $2\|h\|$ on its oscillation; its values are exactly $h(y + z, p)$ (`translateInSpace_apply`, by `rfl`).
- The definitions were moved unchanged into `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicHamiltonian` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Vacuity check: the predicate is satisfiable ($H(y, p) = \lvert p \rvert$, or [[Quasi-Periodic-Hamiltonian-Example]]) and not always true (the example with $\arctan y_1$ above). No derivative, integral, division or junk supremum occurs.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace`, in `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicHamiltonian`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
