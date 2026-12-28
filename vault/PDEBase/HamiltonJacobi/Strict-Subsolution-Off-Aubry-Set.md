---
type: "theorem"
title: "A subsolution strict off the projected Aubry set"
summary: "For H periodic, coercive and convex in p, and c = H̄(0), there is one Lipschitz periodic subsolution w of H(x, Dw) = c such that for every open bounded U whose closure misses the projected Aubry set, H(x, Dw) ≤ c - ε_U in U for some ε_U > 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Proposition 7.38 of Tran"]
lean: ["PDEBase.HamiltonJacobi.exists_strict_subsolution_off_aubry"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AubrySet"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-PROP-7-38-STRICT-OFF-AUBRY"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]] (continuous, $\mathbb{Z}^n$-periodic in $x$, and coercive in $p$ uniformly in $x$) with $p \mapsto H(x, p)$ convex for every $x$, and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Let $\mathcal{A}$ be the [[Projected-Aubry-Set]] of $H$ at level $c$. Then there is $w$ in the [[Periodic-Lipschitz-Subsolutions]] of $H(x, Dw) = c$ such that for every open bounded $U \subseteq \mathbb{R}^n$ with $\overline{U} \cap \mathcal{A} = \emptyset$ there is $\varepsilon_U > 0$ for which $w$ is a [[Static-Viscosity-Subsolution]] of $H(x, Dw) - (c - \varepsilon_U) = 0$ on $U$.

## Why it matters

It is the key ingredient of the comparison principle [[Aubry-Set-Comparison]]: away from the Aubry set a convex combination with $w$ makes any subsolution strict, which is what a comparison principle at the critical level needs.

## Proof idea

For each $y \notin \mathcal{A}$, the construction in the proof of [[Projected-Aubry-Set-Nonempty]] gives a Lipschitz periodic subsolution $\psi_y$, strict by $\varepsilon_y$ on a ball $B(y, r_y)$ missing $\mathcal{A}$. Countably many such balls cover the complement of $\mathcal{A}$; normalize $\psi_{y_i}(0) = 0$, so that they are uniformly bounded and uniformly Lipschitz by coercivity, and set $w = \sum_i 2^{-i}\psi_{y_i}$. By convexity, $w$ is a subsolution, strict by $2^{-i}\varepsilon_{y_i}$ on $B(y_i, r_{y_i})$; a compact set off $\mathcal{A}$ meets finitely many of the balls up to translation, which gives $\varepsilon_U$.

## Fidelity

1. Tran (2021), Proposition 7.38, label `prop: strict subsolution outside Aubry`, `chapter-weakkam.tex`, lines 1662–1669; proof lines 1672–1690.
2. Differences from the book:
   - The hypotheses are those of Remark 7.34 (lines 1576–1584): $H$ continuous, convex in $p$ and coercive uniformly in $x$, here with the periodicity in $x$ that the torus setting needs, in place of the book's `eq: H weak KAM` (owner's decision 9 of 13 December 2026). The book's level $\overline{H}(0)$ is a number $c$ at which the cell problem at $0$ has a continuous periodic solution, which forces $c = \overline{H}(0)$ ([[Cell-Constant-Uniqueness]]); a challenge cannot name the effective Hamiltonian, whose definition needs a proof of the hypotheses (owner's decision 2).
   - "$U \subset\subset \mathbb{T}^n \setminus \mathcal{A}$" is stated in the lift: $U$ is an open bounded subset of $\mathbb{R}^n$ whose closure does not meet the lift $\mathcal{A}$. Its image in $\mathbb{T}^n$ is then an open set with compact closure off the Aubry set, and every such set of $\mathbb{T}^n$ is covered by finitely many images of such $U$; the subsolution property is local, so the two readings agree.
   - "$H(x, Dw) \le \overline{H}(0) - \varepsilon_U$ in $U$" is read in the viscosity sense, as the book reads subsolutions throughout.
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$ and $c = 0$, witnessed by the solution $v = 0$; there the [[Periodic-Metric-Subsolution]] is $S \equiv 0$, every point is in the [[Projected-Aubry-Set]], and the conclusion is not trivial in general. There every point is in $\mathcal{A}$, so only $U = \emptyset$ qualifies; for an instance where the condition bites, take [[Projected-Aubry-Set-Norm-Minus-Potential]] with $V(x) = 1 - \cos 2\pi x$, where $w = 0$ is strict off $\mathbb{Z}$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AubrySet`

**Lean:** `PDEBase.HamiltonJacobi.exists_strict_subsolution_off_aubry`, in `PDEBase.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.exists_strict_subsolution_off_aubry {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant H 0 c) :
  ∃ w ∈ PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions H c,
    ∀ (U : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U →
        Bornology.IsBounded U →
          Disjoint (closure U) (PDEBase.HamiltonJacobi.projectedAubrySet H c) →
            ∃ εU,
              0 < εU ∧
                PDEBase.HamiltonJacobi.IsStaticViscositySubsolution U
                  (fun x x_1 p => H x p - (c - εU)) w
```

**Proof record:** [[Strict-Subsolution-Off-Aubry-Set.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Projected-Aubry-Set]]
- [[Static-Viscosity-Subsolution]]
<!-- generated:end -->
