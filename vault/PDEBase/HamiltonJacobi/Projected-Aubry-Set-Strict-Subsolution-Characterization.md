---
type: "theorem"
title: "Points outside the projected Aubry set carry strict subsolutions"
summary: "For H periodic, coercive and convex in p, and c = H̄(0), a point y is outside the projected Aubry set if and only if some Lipschitz periodic subsolution w of H(x, Dw) = c is strict at y: H(y, q) < c for some q in the subdifferential of w at y."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Proposition 7.37 of Tran"]
lean: ["PDEBase.HamiltonJacobi.not_mem_projectedAubrySet_iff"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AubrySet"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-PROP-7-37-STRICT-AT-Y"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]] (continuous, $\mathbb{Z}^n$-periodic in $x$, and coercive in $p$ uniformly in $x$) with $p \mapsto H(x, p)$ convex for every $x$, and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Then for every $y \in \mathbb{R}^n$, $y$ is not in the [[Projected-Aubry-Set]] of $H$ at level $c$ if and only if there are $w$ in the [[Periodic-Lipschitz-Subsolutions]] of $H(x, Dw) = c$ and $q$ in the Fréchet subdifferential $D^-w(y)$ ([[Frechet-Subdifferential-Within]], relative to $\mathbb{R}^n$) with $H(y, q) < c$.

## Why it matters

It turns the definition of the Aubry set, a property of the single function $S(\cdot, y)$, into a property of all subsolutions: the Aubry set is where no subsolution can be strict. It is the step from [[Projected-Aubry-Set-Nonempty]] to [[Strict-Subsolution-Off-Aubry-Set]], and it computes the Aubry set in [[Projected-Aubry-Set-Norm-Minus-Potential]].

## Proof idea

If $y$ is not in the Aubry set, the supersolution test for $S(\cdot, y)$ fails somewhere, and by [[Periodic-Metric-Subsolution-Properties]] only at a point of $y + \mathbb{Z}^n$, hence at $y$ by periodicity: there is $q \in D^-S(\cdot, y)(y)$ with $H(y, q) < c$, and $w = S(\cdot, y)$ works (the book takes the function $\psi_y$ of the proof of [[Projected-Aubry-Set-Nonempty]]). Conversely, if $w$ is strict at $y$ with $q \in D^-w(y)$, then $S(x, y) \ge w(x) - w(y)$ for every $x$, with equality at $x = y$, so $q \in D^-S(\cdot, y)(y)$ and the supersolution test for $S(\cdot, y)$ fails at $y$.

## Fidelity

1. Tran (2021), Proposition 7.37, label `prop: another characterization of Aubry`, `chapter-weakkam.tex`, lines 1640–1643; proof lines 1646–1657.
2. Differences from the book:
   - The hypotheses are those of Remark 7.34 (lines 1576–1584): $H$ continuous, convex in $p$ and coercive uniformly in $x$, here with the periodicity in $x$ that the torus setting needs, in place of the book's `eq: H weak KAM` (owner's decision 9 of 13 December 2026). The book's level $\overline{H}(0)$ is a number $c$ at which the cell problem at $0$ has a continuous periodic solution, which forces $c = \overline{H}(0)$ ([[Cell-Constant-Uniqueness]]); a challenge cannot name the effective Hamiltonian, whose definition needs a proof of the hypotheses (owner's decision 2).
   - $w \in \mathrm{Lip}(\mathbb{T}^n)$ is a Lipschitz periodic function on $\mathbb{R}^n$, and $D^-w(y)$ is the Fréchet subdifferential of Definition 1.7, relative to $\mathbb{R}^n$, where it is the ambient one.
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$ and $c = 0$, witnessed by the solution $v = 0$; there the [[Periodic-Metric-Subsolution]] is $S \equiv 0$, every point is in the [[Projected-Aubry-Set]], and the conclusion is not trivial in general. There both sides are false for every $y$: a subsolution at level $0$ is constant, with $D^-w(y) = \{0\}$ and $H(y, 0) = 0$. [[Projected-Aubry-Set-Norm-Minus-Potential]] has points on both sides.
4. Misprints: row 73 of `paper_registry/misprints/Tran2021.md`: in the proof (line 1653) the inequality $S(x, y) \ge w(x) - w(y)$ is quantified "for all $y$" where "for all $x$" is meant. The proof idea uses the meant reading; the statement is not affected.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AubrySet`

**Lean:** `PDEBase.HamiltonJacobi.not_mem_projectedAubrySet_iff`, in `PDEBase.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.not_mem_projectedAubrySet_iff {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant H 0 c) (y : EuclideanSpace ℝ (Fin n)) :
  y ∉ PDEBase.HamiltonJacobi.projectedAubrySet H c ↔
    ∃ w ∈ PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions H c,
      ∃ q ∈ PDEBase.HamiltonJacobi.frechetSubdiffWithin Set.univ w y, H y q < c
```

**Proof record:** [[Projected-Aubry-Set-Strict-Subsolution-Characterization.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Frechet-Subdifferential-Within]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Projected-Aubry-Set]]
<!-- generated:end -->
