---
type: "definition"
title: "Regularity and Lasry–Lions monotonicity for power growth"
summary: "The standing regularity (H1) together with the Lasry–Lions monotonicity inequality for almost every x and all positive densities."
tags: ["mfg", "power-growth", "monotonicity"]
aliases: []
lean: ["MFG.Systems.PowerGrowth.HypothesisMonotone", "MFG.Systems.PowerGrowth.HypothesisMonotone.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ be as in [[Power-Growth-Regularity-H1]], in the [[Power-Growth-Coordinate-Setting|coordinate setting]], with $Q = [0,1)^d$. The pair $(H, D_pH)$ satisfies the monotonicity hypothesis (A1) if it satisfies (H1) and, for almost every $x \in Q$, for all $p_1, p_2 \in \mathbb{R}^d$ and all $m_1 > 0$, $m_2 > 0$,
$$
\bigl(-H(x, p_1, m_1) + H(x, p_2, m_2)\bigr)(m_1 - m_2) + \bigl(m_1 D_pH(x, p_1, m_1) - m_2 D_pH(x, p_2, m_2)\bigr) \cdot (p_1 - p_2) \ge 0,
$$
where $\cdot$ is the Euclidean dot product.

## Why it matters

It is the standing structural assumption of the power-growth existence theory: it makes the mean-field game operator ([[Power-Growth-MFG-Operator]]) monotone on the cone of nonnegative densities. With $p_1 = p_2$ it makes $H$ nonincreasing in $m$, and with $m_1 = m_2$ it makes $H$ convex in $p$. Unlike [[Lasry-Lions-Monotone-Condition]], which asks the inequality at every $x$ for an arbitrary field, it asks it for almost every $x$, and $D_pH$ is the actual gradient by (H1).

## Behaviour

`MFG.Systems.PowerGrowth.HypothesisMonotone.mk` is the constructor; it extends `RegularityH` with the field `monotone`. `MFG.Systems.PowerGrowth.hamiltonian_antitone` and `hamiltonian_convex` derive the two consequences above, and `monotone_boundary` extends the inequality to $m_1, m_2 \ge 0$ with the extensions of [[Power-Growth-Boundary-Extensions]], under the power-growth bounds. For $H(x, p, m) = |p|_2^2/2 - m$ with $D_pH = p$, the left side equals $(m_1 - m_2)^2 + \tfrac12(m_1 + m_2)|p_1 - p_2|^2$ (a computation, not a Lean example).

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), Assumption `onH.monotone` with inequality `hmon` (lines 420–430 of the revised source): (H1) and the inequality for a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$.
- It matches the source, with $\mathbb{T}^d$ read through $Q$ as in [[Power-Growth-Regularity-H1]]. The definition is in `MFG.Spec.Systems.PowerGrowth`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Systems.PowerGrowth.HypothesisMonotone`, in `MFG.Spec.Systems.PowerGrowth`

```lean
MFG.Systems.PowerGrowth.HypothesisMonotone {d : ℕ}
  (H : MFG.Systems.PowerGrowth.Point d → MFG.Systems.PowerGrowth.Point d → ℝ → ℝ)
  (DpH :
    MFG.Systems.PowerGrowth.Point d →
      MFG.Systems.PowerGrowth.Point d → ℝ → MFG.Systems.PowerGrowth.Point d) :
  Prop
```

## Lean dependencies

- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Regularity-H1]]
<!-- generated:end -->
