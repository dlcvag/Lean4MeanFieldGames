---
type: "theorem"
title: "The almost periodic effective Hamiltonian as a large-time average"
summary: "Under the standing assumptions of Chapter 5, if w solves w_t + H(y, p + Dw) = 0 with w(0, .) = 0 and is bounded and continuous on every strip, then w(t, y)/t tends to -Hbar(p) as t tends to infinity, uniformly in y."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties"
task: "TRAN-THM-5-17"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]], $p \in \mathbb{R}^n$, and let $\overline{H}$ be the [[Almost-Periodic-Effective-Hamiltonian]]. Let $w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, written $w(t, y)$, be such that

- $w$ is a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $w_t + H(y, p + D_y w) = 0$, the spatial gradient of a test function being turned into a vector by the Riesz isomorphism;
- for every $T$, $w$ is continuous and bounded on $[0, T] \times \mathbb{R}^n$;
- $w(0, y) = 0$ for every $y$.

Then $w(t, y)/t \to -\overline{H}(p)$ as $t \to \infty$, uniformly in $y \in \mathbb{R}^n$.

## Why it matters

It gives a way to compute $\overline{H}(p)$ from a Cauchy problem, as in the periodic case ([[Effective-Hamiltonian-Large-Time]]), when correctors may not exist.

## Proof idea

As for the periodic Theorem 4.12, with $\delta$-approximate correctors in place of correctors. For $\delta > 0$ take a Lipschitz $\delta$-approximate corrector $v$ ([[Almost-Periodic-Cell-Constant]]). Then $v(y) - (\overline{H}(p) \mp \delta) t \pm C$ are a super- and a subsolution of the Cauchy problem lying above and below $w$ at $t = 0$, with $C$ a bound of $v$, and comparison with a Lipschitz static sub- or supersolution gives $\lvert w(t, y) + \overline{H}(p) t \rvert \le \delta t + 2C$. Divide by $t$ and let $t \to \infty$, then $\delta \to 0$.

## Fidelity

Tran (2021), Theorem 5.17 (`thm:AP H bar large time average`), `chapter-almostperiodic.tex`, lines 632–647; the book leaves the proof as an exercise (lines 649–650). Differences:

- The book takes "the unique viscosity solution" without naming its class; the Lean asks only for continuity and boundedness on each strip $[0, T] \times \mathbb{R}^n$, and the conclusion holds for every such solution, so the statement is at least as strong.
- Points of space-time are $(t, y)$, as in the library's viscosity solutions.

Vacuity check: the hypotheses can be met (for $H(y, q) = \lvert q \rvert^2$ and $p = 0$, $w = 0$ works, and $\overline{H}(0) = 0$). Division by $t$ is junk only at $t = 0$, which the limit $t \to \infty$ does not see. No integral appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
  {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hw :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
  (hw_cont : ∀ (T : ℝ), ContinuousOn w (Set.Icc 0 T ×ˢ Set.univ))
  (hw_bdd : ∀ (T : ℝ), Bornology.IsBounded (w '' Set.Icc 0 T ×ˢ Set.univ))
  (hw0 : ∀ (y : EuclideanSpace ℝ (Fin n)), w (0, y) = 0) :
  TendstoUniformly (fun t y => w (t, y) / t)
    (fun x => -PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH p) Filter.atTop
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-Large-Time.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
