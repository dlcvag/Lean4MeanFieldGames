---
type: "theorem"
title: "Exponential stability of globally Lipschitz ODE flows"
summary: "Two solutions on $[0, +\\infty)$ of $u' = F(u)$ with $L$-Lipschitz vector field $F$ satisfy $\\Vert u(t) - v(t) \\Vert \\le e^{L t} \\Vert u(0) - v(0) \\Vert$."
tags: ["analysis", "ode", "stability", "cauchy-lipschitz"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.lipschitz_flow_stability"]
challenge: "Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed vector space and let $F : E \to E$ be globally $L$-Lipschitz. Suppose $u, v : \mathbb{R} \to E$ satisfy
$$
u'(t) = F(u(t)) \qquad \text{and} \qquad v'(t) = F(v(t))
$$
within $[0, +\infty)$ for all $t \in [0, +\infty)$. Then for every $t \in [0, +\infty)$,
$$
\Vert u(t) - v(t) \Vert \le e^{L t} \Vert u(0) - v(0) \Vert.
$$

## Why it matters

Provides continuous dependence on initial data and uniqueness of trajectories for autonomous Lipschitz ODEs in normed spaces.

## Proof idea

On each compact interval $[0, t]$, restrict the `HasDerivWithinAt` hypotheses to right-hand derivatives on $[0, t)$ and apply Mathlib's `dist_le_of_trajectories_ODE`.

## Fidelity

This is the stability/uniqueness estimate accompanying Brezis (2011), §7.2, Theorem 7.3, printed pp. 184–185. Completeness of $E$ is not needed for the estimate between given trajectories, so the Lean statement only assumes `[NormedAddCommGroup E] [NormedSpace ℝ E]`.

Vacuity check: `HasDerivWithinAt` ensures genuine differentiability along $[0, +\infty)$; any constant trajectories for $F = 0$ (or exponentials for linear $F$) satisfy all hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz`

**Lean:** `AnalysisBase.TimeSpaces.lipschitz_flow_stability`, in `AnalysisBase.TimeSpaces.CauchyLipschitz`

```lean
AnalysisBase.TimeSpaces.lipschitz_flow_stability.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : E → E} {L : NNReal} (hF : LipschitzWith L F) {u v : ℝ → E}
  (hu : ∀ t ∈ Set.Ici 0, HasDerivWithinAt u (F (u t)) (Set.Ici 0) t)
  (hv : ∀ t ∈ Set.Ici 0, HasDerivWithinAt v (F (v t)) (Set.Ici 0) t) (t : ℝ) :
  t ∈ Set.Ici 0 → ‖u t - v t‖ ≤ Real.exp (↑L * t) * ‖u 0 - v 0‖
```

**Proof record:** [[Lipschitz-Flow-Stability.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
