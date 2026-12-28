---
type: "definition"
title: "Global Lipschitz subsolutions and admissible levels"
summary: "The Lipschitz viscosity subsolutions of H(x, Dv) = mu on R^n, the set of levels mu for which one exists, and its infimum mu_*."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.globalLipschitzSubsolutions", "PDEBase.HamiltonJacobi.admissibleSubsolutionLevels", "PDEBase.HamiltonJacobi.criticalSubsolutionLevel"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $\mu \in \mathbb{R}$.

1. The set of **global Lipschitz subsolutions** at level $\mu$ is the set of functions $v : \mathbb{R}^n \to \mathbb{R}$ that are Lipschitz and are a [[Static-Viscosity-Subsolution]] of $H(x, Dv) - \mu = 0$ on $\mathbb{R}^n$, that is, $H(x, p) \le \mu$ for every $x$ and every $p$ in the Fréchet superdifferential of $v$ at $x$.
2. The set of **admissible levels** is the set of $\mu \in \mathbb{R}$ for which this set is nonempty.
3. The **critical level** $\mu_*$ is the infimum of the admissible levels, as a real number, with Lean's value $0$ when the set of admissible levels is empty or not bounded below.

## Why it matters

The admissible levels are those for which the maximal subsolution ([[Maximal-Subsolution-With-Vertex]]) and the metric function ([[Metric-Subsolution-Function]]) are suprema of nonempty sets. When $H$ is a [[Coercive-Static-Hamiltonian]], the admissible levels are nonempty, closed upwards and bounded below, so $\mu_*$ is a genuine infimum (`PDEBase.HamiltonJacobi.admissibleSubsolutionLevels_nonempty`, `admissibleSubsolutionLevels_upperClosed`, `admissibleSubsolutionLevels_bddBelow`). For $H(x, p) = \Vert p \Vert$ the admissible levels are exactly $\mu \ge 0$ ([[Norm-Hamiltonian-Maximal-Subsolution]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Section 2.6, `chapter2-HJ.tex`: the definition of $\mu_*$ at lines 1480–1484, and the global subsolutions of `eq:global sub` in Remark 2.40 (lines 1526–1532) and Definition 2.44 (line 1625).
2. Differences from the book:
   - The book defines $\mu_*$ through Lipschitz subsolutions of the pointed problem `eq:max sub`, $H(x, Du) = \mu$ in $\mathbb{R}^n \setminus \{0\}$ with $u(0) = 0$. The definition uses global subsolutions on $\mathbb{R}^n$. By Remark 2.40 these give the same levels: a Lipschitz subsolution on $\mathbb{R}^n \setminus \{0\}$ is a global one, and $v - v(0)$ is a subsolution of the pointed problem for every global one (proved as `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_punctured` for convex coercive $H$ and $n > 0$; see [[Maximal-Subsolution-Global-Characterization]]).
   - Junk value: $\mu_*$ is Lean's $0$ when no level is admissible or the levels are unbounded below, which the coercivity assumption of Section 2.6 rules out.
   - The subsolution property is tested with the Fréchet superdifferential relative to $\mathbb{R}^n$, Tran's Definition 1.9, and continuity is provided by the Lipschitz condition.
3. The definitions were moved unchanged from `PDEBase.HamiltonJacobi.MetricSubsolutions` to `PDEBase.Spec.HamiltonJacobi.MetricSubsolutions` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Section 2.6 before Corollary 2.48.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.globalLipschitzSubsolutions`, in `PDEBase.Spec.HamiltonJacobi.MetricSubsolutions`

```lean
PDEBase.HamiltonJacobi.globalLipschitzSubsolutions {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) :
  Set (EuclideanSpace ℝ (Fin n) → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
