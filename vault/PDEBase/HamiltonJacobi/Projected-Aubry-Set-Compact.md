---
type: "theorem"
title: "The projected Aubry set is nonempty and compact"
summary: "For H periodic, coercive and convex in p, and c = H̄(0), the projected Aubry set is a nonempty compact subset of the torus: in the lift, it is nonempty and is the full preimage of its image in T^n, and that image is compact."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Theorem 7.35 of Tran"]
lean: ["PDEBase.HamiltonJacobi.projectedAubrySet_nonempty_compact"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AubrySet"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-35-AUBRY-COMPACT"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]] (continuous, $\mathbb{Z}^n$-periodic in $x$, and coercive in $p$ uniformly in $x$) with $p \mapsto H(x, p)$ convex for every $x$, and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Let $\mathcal{A} \subseteq \mathbb{R}^n$ be the [[Projected-Aubry-Set]] of $H$ at level $c$, and $\pi : \mathbb{R}^n \to \mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$ the quotient map ([[Torus-Measure]]). Then

1. $\mathcal{A}$ is nonempty;
2. $\pi^{-1}(\pi(\mathcal{A})) = \mathcal{A}$, so $\mathcal{A}$ is the lift of a subset of $\mathbb{T}^n$; and
3. $\pi(\mathcal{A})$ is a compact subset of $\mathbb{T}^n$.

## Why it matters

Compactness lets minima over the Aubry set be attained, as in [[Aubry-Set-Representation-Formula]], and lets the open set $U$ of the comparison argument be chosen with compact closure off the Aubry set ([[Aubry-Set-Comparison]], [[Strict-Subsolution-Off-Aubry-Set]]).

## Proof idea

Nonemptiness is [[Projected-Aubry-Set-Nonempty]]. Invariance: $S(x + k, y + k) = S(x, y)$ and $S(\cdot, y + k) = S(\cdot, y)$ by periodicity of the class, so $y \in \mathcal{A}$ if and only if $y + k \in \mathcal{A}$. Compactness reduces to closedness, since $\mathbb{T}^n$ is compact, and closedness is stability: if $y_k \to y$ with $y_k \in \mathcal{A}$, the functions $S(\cdot, y_k)$ are solutions with a common Lipschitz bound and $S(y_k, y_k) = 0$; a subsequence converges uniformly to a solution $w$ with $w(y) = 0$, and $S(x, y_k) \ge S(x, y) - S(y_k, y)$ gives $w \ge S(\cdot, y)$, while maximality ([[Periodic-Metric-Subsolution-Properties]]) gives $w \le S(\cdot, y)$. So $S(\cdot, y) = w$ is a solution, and $y \in \mathcal{A}$.

## Fidelity

1. Tran (2021), Theorem 7.35, label `thm: Aubry set compact`, `chapter-weakkam.tex`, lines 1587–1590; proof lines 1593–1614.
2. Differences from the book:
   - The hypotheses are those of Remark 7.34 (lines 1576–1584): $H$ continuous, convex in $p$ and coercive uniformly in $x$, here with the periodicity in $x$ that the torus setting needs, in place of the book's `eq: H weak KAM` (owner's decision 9 of 13 December 2026). The book's level $\overline{H}(0)$ is a number $c$ at which the cell problem at $0$ has a continuous periodic solution, which forces $c = \overline{H}(0)$ ([[Cell-Constant-Uniqueness]]); a challenge cannot name the effective Hamiltonian, whose definition needs a proof of the hypotheses (owner's decision 2).
   - "A nonempty compact subset of $\mathbb{T}^n$" is stated in the lift: the set is nonempty, saturated for the quotient map, and has compact image. Closedness of $\mathcal{A}$ in $\mathbb{R}^n$ follows, as the preimage of a compact subset of the Hausdorff space $\mathbb{T}^n$. The saturation conjunct is the $\mathbb{Z}^n$-invariance, which the proposal listed as a separate project lemma; stating it here makes the lift faithful.
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$ and $c = 0$, witnessed by the solution $v = 0$; there the [[Periodic-Metric-Subsolution]] is $S \equiv 0$, every point is in the [[Projected-Aubry-Set]], and the conclusion is not trivial in general. Then $\mathcal{A} = \mathbb{R}^n$ and $\pi(\mathcal{A}) = \mathbb{T}^n$; [[Projected-Aubry-Set-Norm-Minus-Potential]] gives instances where $\mathcal{A}$ is a proper subset.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AubrySet`

**Lean:** `PDEBase.HamiltonJacobi.projectedAubrySet_nonempty_compact`, in `PDEBase.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.projectedAubrySet_nonempty_compact {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant H 0 c) :
  (PDEBase.HamiltonJacobi.projectedAubrySet H c).Nonempty ∧
    AnalysisBase.Domains.torusQuotient n ⁻¹'
          AnalysisBase.Domains.torusQuotient n '' PDEBase.HamiltonJacobi.projectedAubrySet H c =
        PDEBase.HamiltonJacobi.projectedAubrySet H c ∧
      IsCompact
        (AnalysisBase.Domains.torusQuotient n '' PDEBase.HamiltonJacobi.projectedAubrySet H c)
```

**Proof record:** [[Projected-Aubry-Set-Compact.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Projected-Aubry-Set]]
- [[Torus-Measure]]
<!-- generated:end -->
