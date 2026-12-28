---
type: "theorem"
title: "Flat part of the effective Hamiltonian of a mechanical Hamiltonian with trapped wells"
summary: "For H = |p|^2/2 - V with V >= 0 vanishing somewhere and every zero of V in [0, 1]^n lying in the open cube, Hbar = 0 near 0, so Hbar has a flat part at its minimum."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hasFlatPartAtMin_iff_of_isMinOn", "PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_eq_zero_near_zero", "PDEBase.HamiltonJacobi.hasFlatPartAtMin_effectiveHamiltonian_half_sq_sub"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts"
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $V : \mathbb{R}^n \to \mathbb{R}$ be continuous with $V \ge 0$ and $V(y_0) = 0$ for some $y_0$, and assume that $H(y, p) = \frac12 \lvert p \rvert^2 - V(y)$ is a [[Periodic-Coercive-Hamiltonian]], with [[Effective-Hamiltonian]] $\overline{H}$. Assume that every zero of $V$ in $[0, 1]^n$ lies in the open cube $(0, 1)^n$. Then

1. there is $r > 0$ with $\overline{H}(p) = 0$ for all $\lvert p \rvert < r$;
2. $\overline{H}$ has a [[Flat-Part-At-Minimum|flat part at its minimum]].

Moreover, for any $f : \mathbb{R}^n \to \mathbb{R}$ with a minimum point $p_0$, $f$ has a flat part at its minimum if and only if $\{f = f(p_0)\}$ has nonempty interior.

## Why it matters

The effective Hamiltonian need not be strictly convex even when $H$ is: trapped wells of the potential create a flat piece at the bottom of $\overline{H}$. This is a phenomenon of homogenization with no analogue for the original Hamiltonian.

## Proof idea

By [[Effective-Hamiltonian-Mechanical-Minimum]], $\min \overline{H} = \overline{H}(0) = 0$. The zero set $K_0$ of $V$ in the closed cube is compact inside the open cube, so $V \ge \varepsilon_0 > 0$ on the cube away from a neighbourhood $U_1$ of $K_0$. With a smooth cutoff $\chi$ equal to $1$ on $U_1$ and supported in the open cube, the periodic extension of $\varphi(y) = -\chi(y)\, p \cdot y$ satisfies $\frac12 \lvert p + D\varphi \rvert^2 - V \le 0$ for $\lvert p \rvert$ small: on $U_1$ the gradient term cancels $p$, and elsewhere $\varepsilon_0$ absorbs it. The inf-sup formula then gives $\overline{H}(p) \le 0$.

## Fidelity

Tran (2021), Theorem 4.23 (`thm: flat part H bar`), `chapter-periodic.tex`, statement lines 1253–1258, proof lines 1266–1304, and Definition 4.22, lines 1238–1242. Differences: the book normalizes $\min V = 0$ and asks $\{V = 0\} \subset\subset (0, 1)^n$ for the zero set in one cell; here $V \ge 0$ with a zero, and the trapping is "every zero of $V$ in $[0, 1]^n$ lies in $(0, 1)^n$", which is equivalent for a continuous periodic $V$. The book's $V \in C(\mathbb{T}^n)$ is a continuous periodic $V$, and periodicity follows from the periodic coercive hypothesis. Item 1 is the quantitative form proved in the book; item 2 is the statement. The equivalence with the level set is the reading of Definition 4.22 when the minimum is attained.

Vacuity check: the hypotheses can be met for $n \ge 1$ by a periodic $V \ge 0$ vanishing exactly at the centres of the cells; for $n = 0$ the cube is a point and the trapping holds vacuously, and the conclusion is true. No junk value occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`

**Lean:** `PDEBase.HamiltonJacobi.hasFlatPartAtMin_iff_of_isMinOn`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`

```lean
PDEBase.HamiltonJacobi.hasFlatPartAtMin_iff_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {p₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn f Set.univ p₀) :
  PDEBase.HamiltonJacobi.HasFlatPartAtMin f ↔ (interior {p | f p = f p₀}).Nonempty
```

**Proof record:** [[Effective-Hamiltonian-Flat-Part.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Flat-Part-At-Minimum]]
- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
