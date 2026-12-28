---
type: "theorem"
title: "Solutions of the cell problem are differentiable along backward characteristics"
summary: "For a periodic Tonelli Lagrangian L and a continuous periodic solution u of the cell problem H(x, Du) = c, u is differentiable at ξ(t) for t < 0 along every C¹ backward characteristic ξ, with Du(ξ(t)) = D_vL(ξ(t), ξ'(t))."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "lagrangian"]
aliases: ["Theorem 7.6 of Tran"]
lean: ["PDEBase.Control.differentiableAt_backwardCharacteristic"]
challenge: "Challenges.PDEBase.Control.AubryLagrangian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-6-BACKWARD-CHAR-DIFF"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). Let $c \in \mathbb{R}$ and let $u : \mathbb{R}^n \to \mathbb{R}$ be continuous, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] and a [[Cell-Solution]] of $H(x, Du) = c$ (the cell problem at $P = 0$; so $c = \overline{H}(0)$). Let $\xi : \mathbb{R} \to \mathbb{R}^n$ be $C^1$ on $(-\infty, 0]$ and a [[Calibrated-Curve]] for $u$ and $L + c$ on $(-\infty, 0]$:
$$
u(\xi(t_1)) - u(\xi(t_2)) = \int_{t_2}^{t_1} \bigl(L(\xi(s), \xi'(s)) + c\bigr)\, ds \quad \text{for } t_2 \le t_1 \le 0 .
$$
Then for every $t < 0$, $u$ is differentiable at $\xi(t)$ and $Du(\xi(t)) = D_v L(\xi(t), \xi'(t))$, with $D_v L$ the velocity gradient of [[Lagrangian-Gradients]], a map on the Euclidean space $\mathbb{R}^n$ of [[Velocity-Path]].

## Why it matters

Backward characteristics exist from every point (Theorem 6.11), so a weak KAM solution is differentiable along a whole family of curves, with its gradient given by the Legendre transform of the velocity. This is the starting point of Mather's theory in Chapter 7: it lets one define the measures of Theorem 7.9 on the graph of $Du$ and shows that their supports lie in a Lipschitz graph.

## Proof idea

Apply [[Calibrated-Curve-Differentiability]] on the interval $[2t, 0]$, which contains $t$ in its interior: $u$ is a continuous periodic solution of a coercive equation, hence Lipschitz, and in particular a Lipschitz periodic subsolution. The book's own proof is that argument with $a = 2t$ and $b = 0$.

## Fidelity

1. Tran (2021), Theorem 7.6, label `thm: v is differentiable along backward char`, `chapter-weakkam.tex`, lines 226–234; proof lines 236–280; backward characteristics and the identity `char` at lines 215–223, from Theorem 6.11.
2. Differences from the book:
   - The book's level is $\overline{H}(0)$; here a level $c$ at which $u$ solves the cell problem at $0$, which forces $c = \overline{H}(0)$ ([[Cell-Constant]]; owner's decision 2 of 13 December 2026). The book's $v \in \mathrm{Lip}(\mathbb{T}^n)$ is a continuous periodic function on $\mathbb{R}^n$, Lipschitz because the Hamiltonian is coercive.
   - A backward characteristic is, as in the book's identity `char`, a $C^1$ curve on $(-\infty, 0]$ calibrated by $u$ ([[Calibrated-Curve]]); its lift to $\mathbb{R}^n$ is used. The starting point $x = \xi(0)$ of the book plays no role in the conclusion and is not named.
   - The book assumes `eq: H weak KAM` of $H$; the library assumes the corresponding Tonelli conditions of $L$ ([[Periodic-Tonelli-Lagrangian]]).
   - The derivative of $\xi$ in the calibration is within $(-\infty, 0]$, one-sided at $0$; at $t < 0$ it is the ordinary derivative.
3. Vacuity check: the hypotheses hold for $L(x, v) = \frac12 \lvert v\rvert^2$, $c = 0$, $u = 0$ and $\xi$ constant. For $L = \frac12\lvert v\rvert^2 - V(x)$ with $V \ge 0$ vanishing at $x_0$, $c = 0$ and $u$ a nonconstant solution, backward characteristics are nonconstant and the conclusion is not trivial.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.AubryLagrangian`

**Lean:** `PDEBase.Control.differentiableAt_backwardCharacteristic`, in `PDEBase.Control.AubryLagrangian`

```lean
PDEBase.Control.differentiableAt_backwardCharacteristic {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_cont : Continuous u) (hu_per : AnalysisBase.Domains.IsPeriodic u)
  (hu : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c u)
  {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ : ContDiffOn ℝ 1 ξ (Set.Iic 0))
  (hcal : PDEBase.Control.IsCalibratedOn L c u ξ (Set.Iic 0)) {t : ℝ} (ht : t < 0) :
  DifferentiableAt ℝ u (ξ t) ∧ gradient u (ξ t) = PDEBase.Control.DvL L (ξ t) (deriv ξ t)
```

**Proof record:** [[Backward-Characteristic-Differentiability.proof]]

## Lean dependencies

- [[Calibrated-Curve]]
- [[Cell-Solution]]
- [[Lagrangian-Gradients]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Velocity-Path]]
<!-- generated:end -->
