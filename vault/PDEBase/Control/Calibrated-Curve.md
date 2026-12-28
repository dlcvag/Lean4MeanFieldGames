---
type: "definition"
title: "Calibrated curves"
summary: "A curve γ is calibrated by u for L + c on an interval of times I if, for all a ≤ b in I, γ is absolutely continuous on [a, b] ⊆ I and u(γ(b)) − u(γ(a)) equals the action of L + c along γ on [a, b], with the action integrand integrable."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations", "weak-kam", "lagrangian"]
aliases: ["calibrated curve", "calibration"]
lean: ["PDEBase.Control.IsCalibratedOn"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $c \in \mathbb{R}$, $u : \mathbb{R}^n \to \mathbb{R}$, $\gamma : \mathbb{R} \to \mathbb{R}^n$ and $I \subseteq \mathbb{R}$. The curve $\gamma$ is **calibrated by $u$ for $L + c$ on $I$** if for all $a, b \in I$ with $a \le b$:

1. the interval $[a, b]$ is contained in $I$;
2. $\gamma$ is absolutely continuous on $[a, b]$;
3. the function $s \mapsto L(\gamma(s), \gamma'(s))$ is integrable on $[a, b]$, and
4. $u(\gamma(b)) - u(\gamma(a)) = \int_a^b \bigl(L(\gamma(s), \gamma'(s)) + c\bigr)\, ds$.

Here $\gamma'(s)$ is the derivative of $\gamma$ within $I$ at $s$, a one-sided derivative at an endpoint of an interval $I$. By item 1 the predicate can hold only if $I$ is an interval (or has at most one point), and by item 2 $\gamma'$ is the derivative of $\gamma$ almost everywhere on $[a, b]$.

## Why it matters

For a Lipschitz subsolution $u$ of $H(x, Du) = c$ with $H$ convex, the left side never exceeds the right for any absolutely continuous curve (Lemma 6.14 and its subsolution form), so a curve calibrated by such a $u$ is one along which this inequality is an equality: it minimizes the action of $L + c$, among absolutely continuous curves with the same endpoints and duration, between any two of its points. For a function $u$ that is not a subsolution the identity carries no such meaning. Backward characteristics of a solution of the cell problem are calibrated on $(-\infty, 0]$ (the identity `char` of Chapter 7), and points of the Aubry set carry curves calibrated on all of $\mathbb{R}$ ([[Aubry-Calibrated-Line]]). Calibration is what gives differentiability of $u$ along the curve ([[Calibrated-Curve-Differentiability]], [[Backward-Characteristic-Differentiability]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the identity `char`, `chapter-weakkam.tex`, lines 219–223, for backward characteristics of a solution $v$ of the cell problem at level $\overline{H}(0)$, with $t_2 < t_1 \le 0$; the name "calibrated curve" is Remark 7.47, line 2071, for curves on $\mathbb{R}$. Owner's decision 6 of 13 December 2026 makes it a Spec definition.
2. Differences from the book:
   - The book has no separate definition: it writes the identity out where it is used, at the level $\overline{H}(0)$. Here the level $c$ and the set of times $I$ are parameters; the statements take $c = \overline{H}(0)$ through a [[Cell-Constant]] or a solution, and $I$ an interval.
   - **The curve is asked to be absolutely continuous on each $[a, b]$, and $[a, b] \subseteq I$.** The book's calibrated curves are $C^1$ (backward characteristics, Theorem 7.6, and the two-sided minimizers of Remark 7.47), and its action is defined for absolutely continuous curves. Without these two conditions Lean's value $0$ for a derivative that does not exist would make the identity hold for curves that are not curves of the book: a step function, or a Cantor function, has derivative $0$ almost everywhere, and on a set of times with a gap, such as $\{0, 1\}$, the derivative within $I$ is $0$ on the gap. Every $C^1$ curve on an interval is absolutely continuous on its compact subintervals, so the curves the book calls calibrated satisfy the definition.
   - The integrability of the action integrand is required explicitly, so that Lean's value $0$ for a non-integrable integral cannot make the identity hold vacuously. The book's curves are $C^1$, for which it holds automatically when $L$ is continuous.
   - Curves on $\mathbb{T}^n$ are given by their lifts to $\mathbb{R}^n$; for periodic $u$ and $L$ the identity is the same for the curve and its lift, and an absolutely continuous torus curve has an absolutely continuous lift.
   - The velocity is the derivative within $I$; for a $C^1$ curve and an interval $I$ it is the ordinary derivative at interior points.
3. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsCalibratedOn`, in `PDEBase.Spec.Control.EulerLagrangeFlow`

```lean
PDEBase.Control.IsCalibratedOn {n : ℕ} (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
