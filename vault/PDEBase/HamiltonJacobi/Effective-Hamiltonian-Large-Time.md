---
type: "theorem"
title: "The effective Hamiltonian as the large-time average of the Cauchy problem"
summary: "For a viscosity solution w of w_t + H(y, p + Dw) = 0 with zero initial data, bounded and continuous on every strip, |w(t, y) + Hbar(p) t| is at most twice a bound of a periodic cell solution, so w(t, y)/t tends to -Hbar(p) uniformly in y."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], $p \in \mathbb{R}^n$, $\overline{H}$ the [[Effective-Hamiltonian]], and let $w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ be such that

- $w$ is a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $w_t + H(y, p + D_y w) = 0$, the spatial gradient of a test function being turned into a vector by the Riesz isomorphism;
- for every $T$, $w$ is continuous and bounded on $[0, T] \times \mathbb{R}^n$;
- $w(0, y) = 0$ for every $y$.

1. (The bound) If $v$ is a continuous [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] [[Cell-Solution]] of $H(y, p + Dv) = \overline{H}(p)$ and $\lvert v(y) \rvert \le M$ for all $y$, then $\lvert w(t, y) + \overline{H}(p)\,t \rvert \le 2M$ for all $t \ge 0$ and $y$.
2. (The limit) $w(t, y)/t \to -\overline{H}(p)$ as $t \to \infty$, uniformly in $y \in \mathbb{R}^n$.

## Why it matters

The speed of the solution with zero initial data is $-\overline{H}(p)$. This characterizes $\overline{H}$ without the cell problem, and is a practical way to compute it, also for nonconvex $H$.

## Proof idea

The book's first proof. $v - \overline{H}(p)\,t + M$ and $v - \overline{H}(p)\,t - M$ bound $w$ above and below by [[Comparison-With-Static-Lipschitz-Function]] (the cell solution is Lipschitz by coercivity), with initial data $0 \le v + M$ and $v - M \le 0$. This gives $\lvert w + \overline{H}(p)\,t \rvert \le 2M$, and dividing by $t$ gives part 2, uniformly in $y$, using a cell solution from [[Effective-Hamiltonian-Characterization]].

## Fidelity

1. Tran (2021), Theorem 4.12, label `thm:H bar large time average`, `chapter-periodic.tex`, statement lines 804–819, first proof lines 821–845.
2. Differences from the book:
   - The book speaks of "the unique viscosity solution" of the Cauchy problem on $\mathbb{T}^n \times (0, \infty)$. The Lean takes any $w$ with the properties listed, for a given solution, and asserts neither its existence, nor its uniqueness, nor its periodicity; the theorem applies in particular to the book's solution. Packet `TRAN-HOMOGENIZATION-EXISTENCE` is to supply existence.
   - $w$ is a function on $\mathbb{R}^n$ and is not assumed periodic or uniformly continuous; uniform continuity, which the book's comparison uses, is not needed, so the statement is stronger there.
   - Part 1 is a step of the book's proof, with any bound $M$ of $\lvert v \rvert$ for $\lVert v \rVert_\infty$. Part 2 is the book's statement, as uniform convergence of $(t, y) \mapsto w(t, y)/t$ as $t \to \infty$.
3. Vacuity check: the hypotheses are satisfiable ($H(y, q) = \lVert q \rVert^2$, $p = 0$, $w = 0$, $v = 0$, $M = 0$), and a cell solution with a bound always exists. Division by $t$ occurs only in part 2, where $t \to \infty$, so the value at $t = 0$ does not matter. $\overline{H}(p)$ is a genuine cell constant. The differentials are sets or test-function gradients, and no integral, infimum or supremum appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.12.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
  {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hw :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
  (hw_cont : ∀ (T : ℝ), ContinuousOn w (Set.Icc 0 T ×ˢ Set.univ))
  (hw_bdd : ∀ (T : ℝ), Bornology.IsBounded (w '' Set.Icc 0 T ×ˢ Set.univ))
  (hw0 : ∀ (y : EuclideanSpace ℝ (Fin n)), w (0, y) = 0) {v : EuclideanSpace ℝ (Fin n) → ℝ}
  (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
  (hv :
    PDEBase.HamiltonJacobi.IsCellSolution H p (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v)
  {M : ℝ} (hM : ∀ (y : EuclideanSpace ℝ (Fin n)), |v y| ≤ M) (t : ℝ) :
  0 ≤ t →
    ∀ (y : EuclideanSpace ℝ (Fin n)),
      |w (t, y) + PDEBase.HamiltonJacobi.effectiveHamiltonian hH p * t| ≤ 2 * M
```

**Proof record:** [[Effective-Hamiltonian-Large-Time.proof]]

## Lean dependencies

- [[Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Viscosity-Solution]]
<!-- generated:end -->
