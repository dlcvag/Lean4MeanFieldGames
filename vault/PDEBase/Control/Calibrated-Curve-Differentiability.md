---
type: "theorem"
title: "Subsolutions are differentiable inside calibrated curves"
summary: "For a periodic Tonelli Lagrangian L and a Lipschitz periodic subsolution u of H(x, Du) = c, if a C¹ curve γ is calibrated by u for L + c on [a, b], then u is differentiable at γ(t) for a < t < b, with Du(γ(t)) = D_vL(γ(t), γ'(t))."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "lagrangian", "project-lemma"]
aliases: ["Theorem 7.6 for subsolutions"]
lean: ["PDEBase.Control.differentiableAt_of_isCalibratedOn"]
challenge: "Challenges.PDEBase.Control.AubryLagrangian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-6-CALIBRATED-DIFF"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). Let $c \in \mathbb{R}$ and let $u$ be one of the [[Periodic-Lipschitz-Subsolutions]] of $H(x, Du) = c$. Let $a, b, t \in \mathbb{R}$ with $a < t < b$, and let $\gamma : \mathbb{R} \to \mathbb{R}^n$ be $C^1$ on $[a, b]$ and a [[Calibrated-Curve]] for $u$ and $L + c$ on $[a, b]$. Then $u$ is differentiable at $\gamma(t)$, and
$$
Du(\gamma(t)) = D_v L(\gamma(t), \gamma'(t)),
$$
with $D_v L$ the velocity gradient of [[Lagrangian-Gradients]], a map on the Euclidean space $\mathbb{R}^n$ of [[Velocity-Path]].

## Why it matters

It is the argument of Theorem 7.6, freed from the assumption that $u$ is a solution: only the subsolution inequality and the calibration are used. Theorem 7.6 itself ([[Backward-Characteristic-Differentiability]]) and Remark 7.47 ([[Aubry-Calibrated-Line]]), which applies Theorem 7.6 to subsolutions, both follow from it, as do the differentiability statements of the Mather theory (Theorems 7.12, 7.13 and 7.21) and Proposition 7.46 ([[Periodic-Metric-Subsolution-Differentiable-On-Aubry]]).

## Proof idea

Write $y = \gamma(t)$. By calibration $\gamma$ minimizes the action of $L + c$ between any two of its points, so it is $C^2$ and solves the Euler–Lagrange equation on $[a, b]$ (Theorem D.6, [[Periodic-Action-Minimizer-Regularity]]). Following the book with the interval $[2t, t]$ replaced by $[a, t]$ and $[t, 0]$ by $[t, b]$: for $x$ near $y$, deform $\gamma$ on $[a, t]$ linearly so that it ends at $x$, and let $\phi(x) = u(\gamma(a)) + \int_a^t (L + c)$ along the deformed curve. The subsolution inequality along curves (Lemma 6.14) gives $\phi \ge u$, calibration gives $\phi(y) = u(y)$, and the Euler–Lagrange equation gives $D\phi(y) = D_v L(\gamma(t), \gamma'(t))$. In the same way a deformation on $[t, b]$ gives a $C^1$ function $\psi \le u$ touching at $y$ with the same gradient. A function squeezed between two $C^1$ functions touching at a point with equal gradients is differentiable there.

## Fidelity

1. **This is a project lemma: the book prints no such statement.** Tran (2021) states Theorem 7.6 only for a solution of the cell problem at the level $\overline{H}(0)$ and a backward characteristic on $(-\infty, 0]$; this statement, for a subsolution at any level $c$ and a curve calibrated on a finite interval $[a, b]$, is not printed anywhere in the book. Its argument is that of the proof of Theorem 7.6, `chapter-weakkam.tex`, lines 236–280; it is used for subsolutions in Remark 7.47, lines 2087–2097. Owner's decision 6 of 13 December 2026 makes this subsolution form the lemma that Theorems 7.6, 7.12, 7.13, 7.21, Proposition 7.46 and Remark 7.47 share.
2. Differences from the book:
   - The book states Theorem 7.6 for a solution $v$ of the cell problem and a backward characteristic on $(-\infty, 0]$. Its proof uses only that $v$ is a subsolution (through Lemma 6.14, `chapter-convextorus.tex`, lines 741–749, whose inequality holds for any Lipschitz subsolution of a convex Hamiltonian) and the calibration on $[2t, 0]$; this statement assumes exactly that, on any interval $[a, b]$ around $t$. Remark 7.47 applies Theorem 7.6 to subsolutions; this form is what that application needs.
   - The level $c$ is any real number: the argument does not use $c = \overline{H}(0)$. A Lipschitz periodic subsolution exists only for $c \ge \overline{H}(0)$, and curves calibrated on all of $\mathbb{R}$ or on a half-line exist only at $c = \overline{H}(0)$, which is the level of every use in the book. Curves calibrated on a finite interval exist at levels above $\overline{H}(0)$ too: for $L(x, v) = \frac12 v^2$, $c = \frac12$ and $u(x) = \operatorname{dist}(x, \mathbb{Z})$, the curve $\gamma(s) = \frac18 + s$ is calibrated on $[0, \frac18]$, and the conclusion holds there, with $Du = D_vL = 1$.
   - The book assumes `eq: H weak KAM` of $H$; the library assumes the corresponding Tonelli conditions of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
   - Periodicity of $u$ is not used by the local argument on $[a, b]$; it is kept because every use is on the torus.
   - Functions and curves on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions and lifts on $\mathbb{R}^n$. $Du$ is the gradient of $u$, and $\gamma'(t)$ the derivative of $\gamma$ at the interior point $t$.
3. Vacuity check: the hypotheses hold for $L(x, v) = \frac12 \lvert v\rvert^2$ (so $H(x, p) = \frac12\lvert p\rvert^2$), $c = 0$, $u = 0$ and $\gamma$ constant; the conclusion is then $Du = 0 = D_v L(y, 0)$. The calibration requires absolute continuity of $\gamma$ and integrability of the action integrand ([[Calibrated-Curve]]), so the identity cannot hold through Lean's value $0$ for a derivative or an integral; here $\gamma$ is also assumed $C^1$ on $[a, b]$, as the book's curves are.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement. The application of Theorem 7.6 to subsolutions in Remark 7.47 is a gap in the book's argument, not in a statement; it is closed by this form.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.AubryLagrangian`

**Lean:** `PDEBase.Control.differentiableAt_of_isCalibratedOn`, in `PDEBase.Control.AubryLagrangian`

```lean
PDEBase.Control.differentiableAt_of_isCalibratedOn {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu : u ∈ PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions (PDEBase.Control.hamOfTonelli L) c)
  {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b t : ℝ} (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
  (hcal : PDEBase.Control.IsCalibratedOn L c u γ (Set.Icc a b)) (ht : t ∈ Set.Ioo a b) :
  DifferentiableAt ℝ u (γ t) ∧ gradient u (γ t) = PDEBase.Control.DvL L (γ t) (deriv γ t)
```

**Proof record:** [[Calibrated-Curve-Differentiability.proof]]

## Lean dependencies

- [[Calibrated-Curve]]
- [[Lagrangian-Gradients]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Velocity-Path]]
<!-- generated:end -->
