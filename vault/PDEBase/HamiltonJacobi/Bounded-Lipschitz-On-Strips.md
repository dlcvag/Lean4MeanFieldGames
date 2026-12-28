---
type: "definition"
title: "Functions bounded and Lipschitz on every time strip"
summary: "A function w(t, x) on R x R^n is bounded and Lipschitz on [0, T] x R^n for every T, with constants that may depend on T."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

A function $w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, written $w(t, x)$, is **bounded and Lipschitz on every strip** if for every $T \in \mathbb{R}$ there are $M$ and $L$ with
$$\lvert w(z) \rvert \le M \quad\text{and}\quad \lvert w(z) - w(z') \rvert \le L \, d(z, z') \qquad \text{for all } z, z' \in [0, T] \times \mathbb{R}^n,$$
where $d$ is the maximum of the distances in $t$ and in $x$.

## Why it matters

It is the class in which the Cauchy problems $u_t + H(x/\varepsilon, Du) = 0$ and $u_t + \overline{H}(Du) = 0$ with bounded Lipschitz data have exactly one viscosity solution. The rate theorems of Sections 4.7 and 6.4 of Tran's book compare those solutions ([[Homogenization-Rate-Cube-Root]], [[Optimal-Rate-From-Characteristics]]).

## Behaviour

Any other product distance gives the same class. For $T < 0$ the strip is empty and the condition is void. The solutions of the Cauchy problems with $H$ coercive and $u_0$ bounded and Lipschitz belong to the class, by the a priori bounds $\lvert u_t \rvert + \lvert Du \rvert \le C$ and $\lvert u(t, x) \rvert \le \sup \lvert u_0 \rvert + Ct$.

## Fidelity

This names the hypotheses written out in `homogenization_cauchy` (Theorem 4.7, `chapter-periodic.tex`, lines 430–447) for one function. The book writes "the unique viscosity solution"; the a priori Lipschitz bounds it states (lines 2410–2418 and `chapter-convextorus.tex`, lines 984–988) place that solution in this class.

Vacuity check: satisfiable ($w = 0$) and not always true ($w(t, x) = \sqrt{\lvert t \rvert}$ is not Lipschitz near $t = 0$ on any strip with $T > 0$, and $w(t, x) = \lvert x \rvert$ is not bounded in positive dimension). A function such as $w(t, x) = t^2$ is in the class, with $M = T^2$ and $L = 2T$ on $[0, T] \times \mathbb{R}^n$: the constants may grow with $T$. No derivative, integral or junk value appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips`, in `PDEBase.Spec.HamiltonJacobi.HomogenizationRate`

```lean
PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips {n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
  Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
