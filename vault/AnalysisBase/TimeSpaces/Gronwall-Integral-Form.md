---
type: "theorem"
title: "Integral form of Grönwall's inequality"
summary: "A continuous function on $[a, b]$ bounded by $C + L \\int_a^t \\varphi(s)\\,ds$ with $L \\ge 0$ satisfies $\\varphi(t) \\le C e^{L(t - a)}$ on $[a, b]$."
tags: ["analysis", "ode", "gronwall", "inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.gronwall_integral_le"]
challenge: "Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $a, b, C, L \in \mathbb{R}$ with $L \ge 0$, and let $\varphi : \mathbb{R} \to \mathbb{R}$ be continuous on $[a, b]$. If
$$
\varphi(t) \le C + L \int_a^t \varphi(s)\,ds \qquad \text{for all } t \in [a, b],
$$
then
$$
\varphi(t) \le C e^{L (t - a)} \qquad \text{for all } t \in [a, b].
$$

## Why it matters

Grönwall's integral inequality is the standard a priori estimate used for uniqueness, continuous dependence on initial data, and energy bounds in ODEs and parabolic PDEs.

## Proof idea

When $L = 0$ the conclusion is immediate. When $L > 0$, apply Mathlib's differential Grönwall lemma (`le_gronwallBound_of_liminf_deriv_right_le`) to the cumulative integral $I(t) = \int_a^t \varphi(s)\,ds$, whose right derivative on $[a, b)$ is $\varphi(t) \le C + L I(t)$.

## Fidelity

Brezis (2011), §7.2, proof of uniqueness in Theorem 7.3, printed p. 185, uses only the special case in which $\varphi=\lVert u-v\rVert$ is continuous and nonnegative, with $C=0$ and $L$ a Lipschitz constant, and concludes $\varphi\equiv0$. The estimate $\varphi(t)\le Ce^{L(t-a)}$ for an arbitrary real $C$ on an arbitrary compact interval $[a,b]$, and without requiring $\varphi\ge0$ or $C\ge0$, is not printed there: it is a project auxiliary result, a standard consequence of the same argument, and Brezis is the context in which it is used, not its source.

Vacuity check: `ContinuousOn φ (Icc a b)` ensures `φ` is interval-integrable on `[a, t]` for every $t \in [a, b]$, so the interval integral is never a non-integrable zero default; the hypotheses are satisfiable for every real $C$ and every $L \ge 0$ by $\varphi(t) = C e^{L(t-a)}$, which satisfies the integral inequality with equality. (A constant function $\varphi \equiv C$ does not do this in general: for $a=0$, $b=1$, $L=1$ and $C=-1$ the function $\varphi\equiv-1$ violates the hypothesis at $t=1$, where it reads $-1\le-2$. It does satisfy it when $C \ge 0$ and $L=0$.)

No source prints this statement; it is a project lemma, and the Brezis passage cited above is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz`

**Lean:** `AnalysisBase.TimeSpaces.gronwall_integral_le`, in `AnalysisBase.TimeSpaces.CauchyLipschitz`

```lean
AnalysisBase.TimeSpaces.gronwall_integral_le {φ : ℝ → ℝ} {a b C L : ℝ} (hL : 0 ≤ L)
  (hφ : ContinuousOn φ (Set.Icc a b))
  (hbound : ∀ t ∈ Set.Icc a b, φ t ≤ C + L * ∫ (s : ℝ) in a..t, φ s) (t : ℝ) :
  t ∈ Set.Icc a b → φ t ≤ C * Real.exp (L * (t - a))
```

**Proof record:** [[Gronwall-Integral-Form.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
