---
type: "theorem"
title: "Existence and regularity of a minimizer of the Lax–Oleinik semigroup"
summary: "For a periodic Tonelli Lagrangian, Lipschitz periodic u0, t > 0 and x, the infimum defining T_t u0(x) is attained by an admissible curve that is C^1 on [0, t] with the velocity equal to its derivative almost everywhere."
tags: ["pde", "calculus-of-variations", "hamilton-jacobi", "weak-kam", "optimal-control"]
aliases: ["Lax–Oleinik minimizer"]
lean: ["PDEBase.Control.exists_laxOleinikSemigroup_minimizer"]
challenge: "Challenges.PDEBase.Control.BackwardCharacteristics"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]. Let $t > 0$ and $x \in \mathbb{R}^n$. Then there is a velocity $\omega : \mathbb{R} \to \mathbb{R}^n$ admissible for the Cauchy action ending at $x$ at time $t$ (integrable on $[0, t]$ with $L(\gamma, \omega)$ integrable along the curve, [[Cauchy-Value-Function]]) such that, with $\gamma = \gamma_\omega$ the curve of [[Velocity-Path]] with $\gamma(t) = x$,

1. $T_t^- u_0(x) = \int_0^t L(\gamma(s), \omega(s))\, ds + u_0(\gamma(0))$, where $T_t^-$ is the [[Lax-Oleinik-Semigroup]];
2. $\gamma$ is $C^1$ on $[0, t]$;
3. $\omega(s) = \gamma'(s)$ for almost every $s \in (0, t]$, with $\gamma'$ the derivative of $\gamma$ within $[0, t]$.

## Why it matters

It is the existence of a minimizer that Tran quotes in the definition of the semigroup and uses in the proof of backward characteristics: the curve of [[Backward-Characteristics]] is built by gluing such minimizers on unit time intervals.

## Proof idea

Under the periodic Tonelli condition the action with initial cost $u_0$ has a minimizer, by Appendix D of the book, and a minimizer with Lipschitz initial cost is $C^2$ and solves the Euler–Lagrange equation ([[Periodic-Action-Minimizer-Initial-Cost]], [[Periodic-Action-Minimizer-Regularity]]). The Lean statement bridges the book's class of curves to the one of Appendix D, using the quadratic bounds on $L$ that the Tonelli condition gives: the infimum over integrable velocities with integrable Lagrangian is attained by a velocity in the space of Appendix D.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, lines 171–174 ("As shown in Appendix D, $u(x, t) = T_t^- u_0(x)$ admits a minimizer in the formula ..."), with the regularity of Appendix D, `appendix-minimizers.tex`, as quoted in the proof of Theorem 6.11, `chapter-convextorus.tex`, lines 673–680 ("there exists a $C^1$ minimizer").
2. Differences from the book:
   - The book's initial datum is $u_0 \in C(\mathbb{T}^n)$; here it is Lipschitz. The regularity of a minimizer in Appendix D needs a Lipschitz initial cost, and the book's use (a Lipschitz cell solution $v$) satisfies it. For a merely continuous $u_0$ the book's existence statement is not covered by this target.
   - The book's curves are absolutely continuous curves in the torus; here they are curves in $\mathbb{R}^n$ given by integrable velocities along which the Lagrangian is integrable ([[Cauchy-Value-Function]]); this is the class that the Lean definition of the semigroup infimizes over. The attained curve is $C^1$, so it lies in every reasonable class.
   - The statement is for $t > 0$; for $t = 0$ the curve is a point.
   - The $C^1$ regularity and the identification of $\omega$ with the derivative are in the Lean statement and in Appendix D; the book's sentence at lines 171–174 asserts only existence.
   - The derivative of $\gamma$ is taken within $[0, t]$, so it is one-sided at the endpoints.
3. Vacuity check: for $L(x, v) = \frac12 \lvert v \rvert^2$ the minimizer is the straight line from the Hopf–Lax point, which is $C^1$. The integral in item 1 is not a junk value, because admissibility includes integrability. No division or $\mathrm{fderiv}$ junk values enter.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concerns this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.BackwardCharacteristics`

**Lean:** `PDEBase.Control.exists_laxOleinikSemigroup_minimizer`, in `PDEBase.Control.BackwardCharacteristics`

```lean
PDEBase.Control.exists_laxOleinikSemigroup_minimizer {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {K₀ : NNReal} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₀_lip : LipschitzWith K₀ u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) {t : ℝ}
  (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
  ∃ ω,
    PDEBase.Control.CauchyAdmissible L x t ω ∧
      PDEBase.Control.laxOleinikSemigroup L t u₀ x = PDEBase.Control.cauchyAction L u₀ x t ω ∧
        ContDiffOn ℝ 1 (PDEBase.Control.path x t ω) (Set.Icc 0 t) ∧
          ∀ᵐ (r : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioc 0 t),
            ω r = derivWithin (PDEBase.Control.path x t ω) (Set.Icc 0 t) r
```

**Proof record:** [[Lax-Oleinik-Minimizer.proof]]

## Lean dependencies

- [[Cauchy-Value-Function]]
- [[Lax-Oleinik-Semigroup]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Velocity-Path]]
<!-- generated:end -->
