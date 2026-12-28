---
type: "theorem"
title: "Comparison principle from the projected Aubry set"
summary: "For H periodic, coercive and convex in p, and c = H̄(0): if u₁ is a Lipschitz periodic subsolution and u₂ a Lipschitz periodic supersolution of H(x, Du) = c with u₁ ≤ u₂ on the projected Aubry set, then u₁ ≤ u₂ everywhere."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Theorem 7.39 of Tran"]
lean: ["PDEBase.HamiltonJacobi.le_of_le_on_projectedAubrySet"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AubrySet"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-39-AUBRY-COMPARISON"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]] (continuous, $\mathbb{Z}^n$-periodic in $x$, and coercive in $p$ uniformly in $x$) with $p \mapsto H(x, p)$ convex for every $x$, and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Let $u_1$ be in the [[Periodic-Lipschitz-Subsolutions]] of $H(x, Du) = c$, and let $u_2 : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] and a [[Static-Viscosity-Supersolution]] of $H(x, Du) - c = 0$ on $\mathbb{R}^n$. If $u_1(y) \le u_2(y)$ for every $y$ in the [[Projected-Aubry-Set]] of $H$ at level $c$, then $u_1(x) \le u_2(x)$ for every $x \in \mathbb{R}^n$.

## Why it matters

The cell problem at the critical level has no comparison principle in general, since solutions are not unique even up to constants ([[Cell-Problem-Nonuniqueness-Examples]]). This theorem says the Aubry set is a uniqueness set: two solutions that agree on it agree everywhere. It leads to the representation formula [[Aubry-Set-Representation-Formula]].

## Proof idea

Fix $\delta > 0$ and set $\bar u_2 = u_2 + \delta$. By continuity there is an open $U$ with compact closure off the Aubry set such that $u_1 \le \bar u_2 - 3\delta/4$ off $U$. With $w$ from [[Strict-Subsolution-Off-Aubry-Set]] and $s$ close to $1$, $\bar u_1 = s u_1 + (1 - s) w$ satisfies $\bar u_1 \le \bar u_2 - \delta/2$ off $U$ and, by convexity, $H(x, D\bar u_1) \le c - (1 - s)\varepsilon_U$ in $U$. For small $\lambda > 0$ these give $\lambda \bar u_1 + H(x, D\bar u_1) \le \lambda \bar u_2 + H(x, D\bar u_2)$ on $\mathbb{R}^n$ in the viscosity sense, and the comparison principle for the discounted equation gives $\bar u_1 \le \bar u_2$. Let $s \to 1$, then $\delta \to 0$.

## Fidelity

1. Tran (2021), Theorem 7.39, label `thm: CP with Aubry set`, `chapter-weakkam.tex`, lines 1697–1702; proof lines 1705–1729.
2. Differences from the book:
   - The hypotheses are those of Remark 7.34 (lines 1576–1584): $H$ continuous, convex in $p$ and coercive uniformly in $x$, here with the periodicity in $x$ that the torus setting needs, in place of the book's `eq: H weak KAM` (owner's decision 9 of 13 December 2026). The book's level $\overline{H}(0)$ is a number $c$ at which the cell problem at $0$ has a continuous periodic solution, which forces $c = \overline{H}(0)$ ([[Cell-Constant-Uniqueness]]); a challenge cannot name the effective Hamiltonian, whose definition needs a proof of the hypotheses (owner's decision 2).
   - $u_1, u_2 \in \mathrm{Lip}(\mathbb{T}^n)$ are Lipschitz periodic functions on $\mathbb{R}^n$, and "$u_1 \le u_2$ on $\mathcal{A}$" is the inequality on the lift of $\mathcal{A}$, which is the same by periodicity.
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$ and $c = 0$, witnessed by the solution $v = 0$; there the [[Periodic-Metric-Subsolution]] is $S \equiv 0$, every point is in the [[Projected-Aubry-Set]], and the conclusion is not trivial in general. There the hypothesis $u_1 \le u_2$ on $\mathcal{A} = \mathbb{R}^n$ is the conclusion; [[Projected-Aubry-Set-Norm-Minus-Potential]] with $V(x) = 1 - \cos 2\pi x$ is an instance where the Aubry set is the proper subset $\mathbb{Z}$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AubrySet`

**Lean:** `PDEBase.HamiltonJacobi.le_of_le_on_projectedAubrySet`, in `PDEBase.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.le_of_le_on_projectedAubrySet {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant H 0 c) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
  (h₁ : u₁ ∈ PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions H c)
  (h₂ :
    (∃ K, LipschitzWith K u₂) ∧
      AnalysisBase.Domains.IsPeriodic u₂ ∧
        PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Set.univ (fun x x_1 p => H x p - c)
          u₂)
  (hle : ∀ y ∈ PDEBase.HamiltonJacobi.projectedAubrySet H c, u₁ y ≤ u₂ y)
  (x : EuclideanSpace ℝ (Fin n)) : u₁ x ≤ u₂ x
```

**Proof record:** [[Aubry-Set-Comparison.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Projected-Aubry-Set]]
- [[Smooth-Periodic-Function]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
