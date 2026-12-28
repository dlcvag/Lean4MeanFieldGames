---
type: "definition"
title: "Simple power-growth hypothesis (A2)"
summary: "Constants C > 0, alpha > 1, beta > 0 with the zero-momentum upper bound on H, the growth bound on DpH and the coercive lower bound on H, for almost every x and positive densities."
tags: ["mfg", "power-growth", "hamiltonian"]
aliases: []
lean: ["MFG.Systems.PowerGrowth.HypothesisPowerGrowth", "MFG.Systems.PowerGrowth.HypothesisPowerGrowth.mk", "MFG.Systems.PowerGrowth.HypothesisPowerGrowth.C", "MFG.Systems.PowerGrowth.HypothesisPowerGrowth.α", "MFG.Systems.PowerGrowth.HypothesisPowerGrowth.β"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ be as in [[Power-Growth-Regularity-H1]], with $Q = [0,1)^d$ and the sup norm $\|\cdot\|$ of [[Power-Growth-Coordinate-Setting]]. A simple power-growth structure for $(H, D_pH)$ consists of real numbers $C$, $\alpha$, $\beta$ with $C > 0$, $\alpha > 1$ and $\beta > 0$ such that, for almost every $x \in Q$, for every $p \in \mathbb{R}^d$ and every $m > 0$,
$$
H(x, 0, m) \le -\frac{m^\beta}{C} + C,
$$
$$
\|D_pH(x, p, m)\| \le C\bigl(\|p\|^{\alpha - 1} + m^{\beta - \beta/\alpha} + 1\bigr),
$$
$$
H(x, p, m) \ge \frac{\|p\|^\alpha}{C} - C\,(m^\beta + 1).
$$
The constants are part of the structure: a theorem about such a structure may refer to its $C$, $\alpha$ and $\beta$. The powers are real powers of nonnegative numbers, with $0^s = 0$ for $s > 0$.

## Why it matters

These are the growth and coercivity bounds of the simple power-growth existence theorem of Ferreira, Gomes and Ucer. They give the integrability that makes the mean-field game operator ([[Power-Growth-MFG-Operator]]) well defined on [[Power-Growth-Product-Space]], and its coercivity once regularized. The two bounds on $H$ alone, with a constant of their own, are [[Power-Growth-Coercivity-Bounds]].

## Behaviour

`MFG.Systems.PowerGrowth.HypothesisPowerGrowth.mk` is the constructor, with fields `C`, `α`, `β`, `hC`, `hα`, `hβ`, `H_zero_momentum_upper`, `DpH_upper` and `H_lower`. $H(x, p, m) = \|p\|^\alpha - m^\beta$ satisfies the two bounds on $H$ with $C = 1$. With the Euclidean norm $|p|_2$ in place of the sup norm, $H(x, p, m) = |p|_2^\alpha - m^\beta$ is differentiable in $p$ for $\alpha > 1$, and with $D_pH(x, p, m) = \alpha |p|_2^{\alpha - 2} p$ it satisfies all three bounds for some $C$ depending on $d$ and $\alpha$ (a computation, not a Lean example). The consequences used later, such as `hamiltonian_upper`, `flux_growth` and `momentum_coercivity`, are in `MFG.Systems.PowerGrowthEstimates`.

Vacuity check: the bounds involve no derivative or integral; the divisions are by $C > 0$ and $\alpha > 1$.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), Assumption `onH.powergrowth` (lines 457–466 of the revised source), with the bounds `eq:assH.upper.simple`, `eq:assH.DpH.upper.simple` and `eq:assH.lower.simple`.
- The paper's assumption also includes (H1); here (H1) is separate, and theorems assume [[Power-Growth-Monotone-Hypothesis]] alongside this structure.
- The paper's $|p|$ and $|D_pH|$ are Euclidean; here both norms are the sup norm. The norms are equivalent with constants depending only on $d$, so the class of Hamiltonians is the same up to a change of $C$.
- Because the structure carries data rather than being a proposition, the constants are fixed by it. The definition is in `MFG.Spec.Systems.PowerGrowth`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Systems.PowerGrowth.HypothesisPowerGrowth`, in `MFG.Spec.Systems.PowerGrowth`

```lean
MFG.Systems.PowerGrowth.HypothesisPowerGrowth {d : ℕ}
  (H : MFG.Systems.PowerGrowth.Point d → MFG.Systems.PowerGrowth.Point d → ℝ → ℝ)
  (DpH :
    MFG.Systems.PowerGrowth.Point d →
      MFG.Systems.PowerGrowth.Point d → ℝ → MFG.Systems.PowerGrowth.Point d) :
  Type
```

## Lean dependencies

- [[Power-Growth-Coordinate-Setting]]
<!-- generated:end -->
