---
type: "theorem"
title: "A cell solution is a fixed point of the Lax–Oleinik semigroup up to drift"
summary: "For a periodic Tonelli Lagrangian, if v is continuous, periodic and solves the cell problem H(x, Dv) = c, then T_t v + ct = v for all t >= 0: the step of Tran's proof of the weak KAM theorem, Theorem 7.5."
tags: ["pde", "hamilton-jacobi", "weak-kam", "homogenization", "optimal-control"]
aliases: ["Cell solutions are weak KAM solutions"]
lean: ["PDEBase.Control.laxOleinikSemigroup_of_isCellSolution"]
challenge: "Challenges.PDEBase.Control.WeakKAM"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$ and Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]). Let $c \in \mathbb{R}$ and let $v : \mathbb{R}^n \to \mathbb{R}$ be continuous, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] and a [[Cell-Solution]] of $H(x, Dv) = c$ (the cell problem at $P = 0$). Then, for the [[Lax-Oleinik-Semigroup]],
$$
T_t^- v(x) + c\, t = v(x) \qquad \text{for all } t \ge 0 \text{ and } x \in \mathbb{R}^n .
$$

## Why it matters

It is the whole proof of the weak KAM theorem once a cell solution is known to exist ([[Weak-KAM-Theorem]]), and it is also the first step of the proof of backward characteristics, where the calibration identity is read off the equality $T_1^- v + c = v$ ([[Backward-Characteristics]]).

## Proof idea

The function $(x, t) \mapsto v(x) - ct$ is a Lipschitz viscosity solution of the Cauchy problem with initial value $v$, because $v$ solves the cell problem; it is periodic and Lipschitz since $H$ is coercive. The Lax–Oleinik semigroup gives another one, by [[Lax-Oleinik-Viscosity-Solution]]. In the library the identity is obtained by comparing them, through the comparison theorems for a static Lipschitz solution of the large-time problem, which carry out the uniqueness argument that the book invokes (see [[Lax-Oleinik-Lipschitz-Uniqueness]]).

## Fidelity

1. Tran (2021), the proof of Theorem 7.5, `chapter-weakkam.tex`, lines 207–214: "Then $u(x,t) = T_t^- v(x) = v(x) - \overline H(0) t$ for all $(x,t)$".
2. Differences from the book:
   - The book takes $v$ a Lipschitz solution of the cell problem $H(x, Dv) = \overline{H}(0)$ on the torus. Here $v$ is a continuous periodic solution at a level $c$, which is forced to equal $\overline{H}(0)$ ([[Effective-Hamiltonian]], [[Cell-Constant]]), and which is Lipschitz because $H$ is coercive.
   - The book obtains $T_t^- v = v - \overline H(0) t$ by the uniqueness of the Cauchy problem. For a Tonelli Hamiltonian the book's structure condition for uniqueness fails; the library compares $T_t^- v$ with $v - ct$ through the comparison theorems for a separated Lipschitz static solution instead (see [[Lax-Oleinik-Lipschitz-Uniqueness]]).
   - The statement is for $t \ge 0$ and all $x \in \mathbb{R}^n$; the Tonelli hypotheses, the torus reading and the admissible class are as in [[Lax-Oleinik-Viscosity-Solution]].
3. Vacuity check: for $L(x, v) = \frac12 \lvert v \rvert^2$, $v = 0$ and $c = 0$ the statement says $T_t^- 0 = 0$, which is true, and not trivial for the Lean definition, an infimum over curves. The cell-solution hypothesis is satisfiable ([[Cell-Problem-Existence]]), and the level $c$ is not free: only $c = \overline{H}(0)$ admits a solution. No derivative or division junk values enter, because the cell problem is stated through sub- and superdifferentials ([[Cell-Solution]]).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concerns this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.WeakKAM`

**Lean:** `PDEBase.Control.laxOleinikSemigroup_of_isCellSolution`, in `PDEBase.Control.WeakKAM`

```lean
PDEBase.Control.laxOleinikSemigroup_of_isCellSolution {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
  (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
  (hv : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c v) (t : ℝ) :
  0 ≤ t →
    ∀ (x : EuclideanSpace ℝ (Fin n)), PDEBase.Control.laxOleinikSemigroup L t v x + c * t = v x
```

**Proof record:** [[Lax-Oleinik-Cell-Solution.proof]]

## Lean dependencies

- [[Cell-Solution]]
- [[Lax-Oleinik-Semigroup]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
