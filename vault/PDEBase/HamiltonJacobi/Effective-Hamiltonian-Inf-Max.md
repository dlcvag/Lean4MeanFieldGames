---
type: "theorem"
title: "Inf-max formula for the effective Hamiltonian of a convex Hamiltonian"
summary: "For H convex in p, the effective Hamiltonian at p is the infimum over C1 periodic phi of the maximum over y of H(y, p + D phi(y))."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isGLB_effectiveHamiltonian", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_eq_iInf_iSup"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] such that $p \mapsto H(y, p)$ is convex on $\mathbb{R}^n$ for every $y$, let $\overline{H}$ be its [[Effective-Hamiltonian]], and let $p \in \mathbb{R}^n$. Write $\nabla \varphi$ for the gradient.

1. Let $S_p$ be the set of $c \in \mathbb{R}$ for which there is a $C^1$, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] $\varphi : \mathbb{R}^n \to \mathbb{R}$ with $H(y, p + \nabla\varphi(y)) \le c$ for every $y$. Then $\overline{H}(p)$ is the greatest lower bound of $S_p$.
2. $\displaystyle \overline{H}(p) = \inf_{\varphi} \sup_{y \in \mathbb{R}^n} H\bigl(y, p + \nabla\varphi(y)\bigr)$, the infimum over all $C^1$, $\mathbb{Z}^n$-periodic $\varphi$.

## Why it matters

This min–max representation over smooth test functions makes convexity of $\overline{H}$ immediate ([[Effective-Hamiltonian-Convex]]) and gives the minimum of $\overline{H}$ for mechanical Hamiltonians ([[Effective-Hamiltonian-Mechanical-Minimum]]).

## Proof idea

"$\le$": a $C^1$ periodic $\varphi$ with $H(y, p + \nabla\varphi) \le c$ is a classical, hence viscosity, subsolution ([[Static-Classical-Solution-Is-Viscosity-Solution]]), so $\overline{H}(p) \le c$ by [[Effective-Hamiltonian-Inf-Sup]]. "$\ge$": the Lipschitz periodic cell solution satisfies $H(y, p + \nabla v) \le \overline{H}(p)$ almost everywhere (for convex $H$); its mollification with a periodic kernel is smooth and periodic, and Jensen's inequality with the uniform continuity of $H$ on $\mathbb{R}^n \times \overline{B}(0, K + \lVert p \rVert)$ gives $H(y, p + \nabla w) \le \overline{H}(p) + \varepsilon$ everywhere. In part 2 each supremum is a maximum, since $y \mapsto H(y, p + \nabla\varphi(y))$ is continuous and periodic.

## Fidelity

1. Tran (2021), Theorem 4.13, label `sup-inf formula`, `chapter-periodic.tex`, statement lines 908–915, proof lines 918–966.
2. Differences from the book:
   - The book writes $\inf_{\varphi \in C^1(\mathbb{T}^n)} \max_{y \in \mathbb{T}^n}$. The Lean gives two forms: part 1 avoids the maximum, by taking the greatest lower bound of the set of upper bounds $c$; part 2 writes the maximum as a supremum over $\mathbb{R}^n$, which is the maximum by periodicity and continuity.
   - The book's label and its text call it the inf-sup formula; the formula is the inf-max one.
   - $C^1(\mathbb{T}^n)$ is $C^1$ and $\mathbb{Z}^n$-periodic on $\mathbb{R}^n$.
3. Vacuity check: $S_p$ is nonempty ($\varphi = 0$ puts $\sup_y H(y, p)$ in it), so its greatest lower bound is genuine. In part 2 each $\sup_y$ is over a bounded set, and the $\inf$ is over a nonempty family of reals bounded below by $\overline{H}(p)$ (part 1), so neither is a junk value. The gradient of a $C^1$ function is a genuine derivative. No integral or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.13 (row 13 concerns a duplicated label `sup-inf equation`, not this one).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isGLB_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isGLB_effectiveHamiltonian {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y))
  (p : EuclideanSpace ℝ (Fin n)) :
  IsGLB
    {c |
      ∃ φ,
        ContDiff ℝ 1 φ ∧
          AnalysisBase.Domains.IsPeriodic φ ∧
            ∀ (y : EuclideanSpace ℝ (Fin n)), H y (p + gradient φ y) ≤ c}
    (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p)
```

**Proof record:** [[Effective-Hamiltonian-Inf-Max.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
