---
type: "definition"
title: "The influx F_r(x) through a small circle"
summary: "The inward flux of mass through the circle of radius $r$ around $x$, written in the parametrization of the circle by the angle."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.influx"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $m:\mathbb{R}^2\to\mathbb{R}$ (the density) and $v:\mathbb{R}^2\to\mathbb{R}^2$ (the velocity) be continuous, let $x\in\mathbb{R}^2$ and $r>0$. The **influx** is
$$F_r(x):=\int_0^{2\pi} m\bigl(x+r\,e(\theta)\bigr)\,\Bigl(-\bigl(v(x+r\,e(\theta))-v(x)\bigr)\cdot e(\theta)\Bigr)^{+}\,r\,d\theta,$$
with $a^+=\max\{a,0\}$, [[AG-Unit-Vector|$e(\theta)$ and the inner product]]. It is the integral over the circle $\partial B_r(x)$, parametrized by $y=x+r\,e(\theta)$ with outward normal $\nu=e(\theta)$ and $ds=r\,d\theta$, of $m(y)\,(-(v(y)-v(x))\cdot\nu(y))^{+}$.

The definition is total: the same formula is taken for every real $r$ and all $m,v$, with the convention that the integral of a function that is not integrable is $0$. For $r\le0$, or when the integrand is not integrable on $[0,2\pi]$, the value is not the influx through a circle; for $r<0$ and $m\ge0$ it is $\le0$, although an influx is nonnegative.

## Why it matters

It is the quantity whose small-radius behaviour is [[AG-Influx-Asymptotics]]; that behaviour, divided by $\pi r^2$ and multiplied by the density $m(x)$ at the centre, is the local collision intensity $C(x)=m(x)\lim_{r\to0}F_r(x)/(\pi r^2)$ (the paper's lines 490–497). The influx is proportional to $m$, while the collision intensity counts pairs and is proportional to $m^2$.

## Fidelity

Line 438 of `main_lipschitz_final.tex`, in the parametrization of lines 388–391, as in the proof of Lemma 3.1.

- **Circle.** The circle is Euclidean, although $\mathbb{R}\times\mathbb{R}$ carries the sup norm, because it is given by the parametrization (CONVENTIONS, "Lemma 3.1").
- **Parametrization.** The paper writes a boundary integral; the Lean has the parametrized integral. They are equal by definition of the arclength integral over a circle; this is not a statement in Lean.
- **Domain.** The Lean definition is for every real $r$ and all $m,v$; with $m=1$, $v(y)=y$, $x=0$ and $r=-1$ it gives $-2\pi$. The paper uses $0<r<\rho$ with $m,v$ continuous near the closed ball, and so does [[AG-Influx-Asymptotics]], through [[AG-Local-Regularity]]. Continuity is stated here as a sufficient condition for the integrand to be integrable.

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.influx`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.influx (m : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (r : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
