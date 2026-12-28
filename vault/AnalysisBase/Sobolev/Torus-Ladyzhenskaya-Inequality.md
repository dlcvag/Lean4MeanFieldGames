---
type: "theorem"
title: "Ladyzhenskaya's inequality on the unit cell, and the one-dimensional L^6 bound"
summary: "For C¹ functions, ∫₀¹|g|⁶ ≤ 2(∫g²)²(∫g²+4∫|g'|²) in one dimension, and ∫_{(0,1]²}|v|⁴ ≤ 4(∫v²·∫|Dv|² + (∫v²)²) in two dimensions."
tags: ["analysis", "sobolev-spaces", "torus", "interpolation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.integral_abs_pow_six_le", "AnalysisBase.Sobolev.integral_abs_pow_four_le_euclideanCell"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusLadyzhenskaya"
task: "TORUS-LOW-DIMENSION-LADYZHENSKAYA"
sources: []
authored_by: ["claude"]
---

## Statement

1. (One dimension.) Let $g:\mathbb{R}\to\mathbb{R}$ be of class $C^1$. Then
$$\int_0^1|g|^6\le 2\Bigl(\int_0^1 g^2\Bigr)^2\Bigl(\int_0^1 g^2+4\int_0^1|g'|^2\Bigr).$$
2. (Two dimensions.) Let $v:\mathbb{R}^2\to\mathbb{R}$ be of class $C^1$, and let $Q=(0,1]^2$ be the unit cell [[Torus-Measure]] with classical partial derivatives $\partial_0v,\partial_1v$ ([[Smooth-Periodic-Function]]). Then
$$\int_Q|v|^4\le 4\Bigl(\int_Q v^2\cdot\int_Q\bigl((\partial_0v)^2+(\partial_1v)^2\bigr)+\Bigl(\int_Q v^2\Bigr)^2\Bigr).$$

Neither statement assumes periodicity; they hold in particular for $\mathbb{Z}^d$-periodic $v$ (the torus model), the case of interest.

## Why it matters

These are the Agmon and Ladyzhenskaya interpolation inequalities in the forms used to close $L^p$ estimates in low dimension on the torus: the $L^6$ bound controls cubic terms in one dimension, and the $L^4$ bound controls quadratic nonlinearities in two dimensions, in terms of the $L^2$ norm and the Dirichlet energy.

## Proof idea

For $g\in C^1[0,1]$ and $a\in[0,1]$, $g(a)^2\le g(b)^2+2\int_0^1|g||g'|$ for every $b$; averaging in $b$ gives $g(a)^2\le\int g^2+2\int|g||g'|$. In one dimension, square this bound, multiply by $g^2$, integrate and use $(\int|g||g'|)^2\le\int g^2\int g'^2$ (Cauchy–Schwarz). In two dimensions, apply the pointwise bound in each variable, obtaining $v(s,t)^2\le A(t)$ and $v(s,t)^2\le B(s)$, so $v^4\le A(t)B(s)$; integrate over the unit square to get $\int v^4\le(\int A)(\int B)=(N+2K_0)(N+2K_1)$ with $N=\int v^2$ and $K_i=\int|v||\partial_iv|$, and conclude with Cauchy–Schwarz, $K_i^2\le N\int(\partial_iv)^2$, and $(N+2K_0)(N+2K_1)\le 2N^2+4(K_0^2+K_1^2)$.

## Fidelity

No printed source states these exact forms, so this is a project lemma (the classical inequalities of Agmon and Ladyzhenskaya, with explicit constants $2$, $4$ and $4$). The Lean statements assume only that $g$ and $v$ are $C^1$: $C^1$ regularity makes the integrands continuous, so the integrals are genuine Lebesgue integrals and nothing is a junk value, and the unused periodicity is deliberately left out, so the statement is stronger than the periodic one. In part 2 the integral of $|v|^4$ is over the half-open cell `euclideanCell 2`, which has full measure in the closed square.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLadyzhenskaya`

**Lean:** `AnalysisBase.Sobolev.integral_abs_pow_six_le`, in `AnalysisBase.Sobolev.TorusLadyzhenskaya`

```lean
AnalysisBase.Sobolev.integral_abs_pow_six_le {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
  ∫ (x : ℝ) in 0..1, |g x| ^ 6 ≤
    2 * (∫ (x : ℝ) in 0..1, g x ^ 2) ^ 2 *
      ((∫ (x : ℝ) in 0..1, g x ^ 2) + 4 * ∫ (x : ℝ) in 0..1, |deriv g x| ^ 2)
```

**Proof record:** [[Torus-Ladyzhenskaya-Inequality.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
