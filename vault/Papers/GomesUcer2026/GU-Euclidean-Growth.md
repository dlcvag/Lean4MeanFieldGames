---
type: "definition"
title: "Assumptions 2 to 6 with the Euclidean norm"
summary: "The growth assumptions as the paper prints them, before the normalization of the potential."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.euclNorm", "TimeDependentMFGChallenge.Hamiltonian.EuclideanPowerGrowth", "TimeDependentMFGChallenge.Hamiltonian.EuclideanPowerGrowth.mk", "TimeDependentMFGChallenge.Hamiltonian.EuclideanNoDensityHighOrder", "TimeDependentMFGChallenge.Hamiltonian.EuclideanNoDensityHighOrder.mk", "TimeDependentMFGChallenge.Hamiltonian.EuclideanNoTimeSpaceHighOrder", "TimeDependentMFGChallenge.Hamiltonian.EuclideanNoTimeSpaceHighOrder.mk", "TimeDependentMFGChallenge.Hamiltonian.EuclideanHighestOrderFree", "TimeDependentMFGChallenge.Hamiltonian.EuclideanHighestOrderFree.mk", "TimeDependentMFGChallenge.Hamiltonian.EuclideanJointHighOrderFree", "TimeDependentMFGChallenge.Hamiltonian.EuclideanJointHighOrderFree.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, let $Q=(0,T)\times[0,1)^d$ be the [[GU-Cylinder|cylinder]], and let $H$ and $D_pH$ be functions of $z=(t,x)$, $p\in\mathbb{R}^d$ and $m$. Write $\lvert p\rvert=(\sum_ip_i^2)^{1/2}$ for the **Euclidean norm** and $\beta'$ for the [[GU-Conjugate-Exponent|conjugate exponent]] of $\beta$. Let $C,\alpha,\beta$ be real numbers and $V$ a space-time [[GU-Unit-Cube|field]]. The bounds are for almost every $z\in Q$, every $p$ and every $m\ge0$.

Assumptions 3 to 6 below are bounds in addition to Assumption 2, with its $C$, $\alpha$, $\beta$ and $V$: they are stated only for data that satisfy it.

**Euclidean Assumption 2.** $C>0$, $\alpha>1$, $\beta>1$, $V\in L^{\beta'}(Q)$, $V\ge0$ almost everywhere on $Q$, and
$$
\begin{aligned}
H(z,0,m)&\le-\tfrac1Cm^{\beta-1}+CV(z),\\
\lvert D_pH(z,p,m)\rvert&\le C\bigl(\lvert p\rvert ^{\alpha-1}+m^{\frac{\alpha-1}\alpha(\beta-1)}+V(z)^{\frac{\alpha-1}\alpha}\bigr),\\
H(z,p,m)&\ge\tfrac1C\lvert p\rvert ^\alpha-C(m^{\beta-1}+V(z)).
\end{aligned}
$$

**Euclidean Assumption 3.** $\lvert H(z,p,m)-H(z,p,0)\rvert\le C\bigl(\lvert p\rvert ^{\alpha(\beta-1)/\beta}+m^{\beta-1}+V(z)\bigr)$.

**Euclidean Assumption 4.** For almost every $z$ and almost every $z'$ in $Q$, and every $p$, $\lvert H(z,p,0)-H(z',p,0)\rvert\le C\bigl(\lvert p\rvert ^{\alpha(\beta-1)/\beta}+V(z)+V(z')\bigr)$.

**Euclidean Assumption 5.** There is $R:\mathbb{R}\to\mathbb{R}$, nondecreasing and nonnegative on $[0,\infty)$, such that for almost every $z$ and almost every $z'$,
$$
\lvert H(z,p,m)-H(z',p,0)\rvert\le C\,R(m)\,\bigl(\lvert p\rvert ^\alpha+V(z)+V(z')\bigr)^{1-1/C}.
$$

**Euclidean Assumption 6.** For almost every $z$, almost every $\bar z$ and almost every $\tilde z$,
$$
\lvert H(z,p,m)-H(\bar z,p,0)-H(\tilde z,0,m)\rvert\le C\bigl(\lvert p\rvert ^{\alpha(\beta-1)/\beta}+m^{\beta-1}+V(z)+V(\bar z)+V(\tilde z)\bigr)^{1-1/C}.
$$

## Why it matters

The main theorems use the maximum norm and have the paper's normalizations built in: [[GU-Power-Growth-Assumption]], [[GU-No-Density-High-Order]], [[GU-No-Time-Space-High-Order]], [[GU-Highest-Order-Free]] and [[GU-Joint-High-Order-Free]]. [[GU-Euclidean-Growth-Suffices]] shows that the forms here imply those.

## Fidelity

These are Assumptions 2 to 6 (`onH.powergrowth`, `onH.high-order-p.has-no-m`, `onH.remedy-bound`, `onH.highest-order-p.has-no-txm`, `onH.high-order-pm.has-no-tx`), with the same quantifiers, and before the normalizations $V\ge1$, $\int V^{\beta'}\le C$ and $R\ge1$ that the paper then makes by adding constants.

- **One constant.** The paper uses the $C$, $\alpha$, $\beta$ and $V$ of Assumption 2 in the other assumptions, and so do these.
- **"In addition to Assumption 2".** Each of Assumptions 3 to 6 is stated in addition to Assumption 2, as in the paper. The Lean predicates are the additional bounds alone, and [[GU-Euclidean-Growth-Suffices]], the only theorem that uses them, assumes Assumption 2 too.
- **The powers are the usual ones.** Under Assumption 2, $\beta>1$, so $\alpha(\beta-1)/\beta>0$. If $T>0$, its first and third bounds at $p=0$ give $(1/C-C)m^{\beta-1}\le2CV(z)$ for every $m\ge0$, which forces $C\ge1$. So the exponent $1-1/C$ is in $[0,1)$ and its base is nonnegative. Only for $C=1$ and base $0$ is a convention used, $0^0=1$. If $T\le0$, the cylinder is empty and the bounds say nothing. Without Assumption 2, Lean's conventions for division by zero and for negative powers of zero would enter.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.euclNorm`, in `Papers.GomesUcer2026.Spec.Supplementary`

```lean
TimeDependentMFGChallenge.Hamiltonian.euclNorm {d : ℕ} (p : TimeDependentMFGChallenge.Point d) : ℝ
```

## Lean dependencies

- [[GU-Conjugate-Exponent]]
- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
