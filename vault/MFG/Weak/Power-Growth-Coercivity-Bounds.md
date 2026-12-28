---
type: "definition"
title: "Coercivity bounds with a separate constant"
summary: "The zero-momentum upper bound and the coercive lower bound of the simple power-growth assumption, stated with a constant c of their own."
tags: ["mfg", "hamiltonian", "power-growth", "a-priori-estimates"]
aliases: []
lean: ["MFG.Weak.PowerGrowth.CoercivityBounds", "MFG.Weak.PowerGrowth.CoercivityBounds.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $c, \alpha, \beta \in \mathbb{R}$ with $c > 0$, $\alpha > 1$ and $\beta > 0$, as in the power-growth assumption. The Hamiltonian $H$ satisfies the *coercivity bounds with constants $(c, \alpha, \beta)$* if, for almost every $x$ in the unit cube $[0,1)^d$ (Lebesgue measure, as in [[Power-Growth-Coordinate-Setting]]),

$$
H(x, 0, m) \le -\frac{m^\beta}{c} + c \quad \text{for every } m > 0,
$$

$$
H(x, p, m) \ge \frac{\|p\|^\alpha}{c} - c\,(m^\beta + 1) \quad \text{for every } p \in \mathbb{R}^d \text{ and every } m > 0.
$$

Here $\|p\| = \max_i |p_i|$ is the sup norm, the norm the library uses on $\mathbb{R}^d$. Only positive densities $m$ enter, so the real powers $m^\beta$ are the usual ones. The three conditions on $c$, $\alpha$ and $\beta$ are part of the definition: without them $c = 0$ would make both bounds trivial through the convention $a / 0 = 0$, a negative $c$ would reverse them, and $\|0\|^\alpha$ would take a junk value for $\alpha \le 0$.

## Why it matters

These are the two bounds of the simple power-growth assumption (A2), [[Power-Growth-Hypothesis]], that the uniform a priori estimate reads quantitatively; the third, the bound on $D_pH$, is used only qualitatively. Separating their constant lets [[Uniform-Estimates-Split-Constant]] and [[Uniform-Estimates-Split-Constant-Regularizer]] bound solutions uniformly over Hamiltonians whose $D_pH$ constant is unbounded, as the regularized Hamiltonians $H^\varepsilon$ of the weak power-growth theorem of Ferreira, Gomes and Ucer are. `MFG.Weak.PowerGrowth.coercivityBounds_of_powerGrowth` checks that the simple power-growth hypothesis gives the bounds with its own constant $C$.

## Behaviour

Every Hamiltonian with the simple power-growth hypothesis satisfies the bounds with $c = C$ (`coercivityBounds_of_powerGrowth`), so the definition is not vacuous. For instance $H(x, p, m) = \|p\|^\alpha - m^\beta$ satisfies them with $c = 1$.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the power-growth assumption (label `onH.powergrowth`, lines 457–466 of the revised source), its bounds `eq:assH.upper.simple` and `eq:assH.lower.simple`, and the remark in the proof of the uniform estimates for weak power growth (lines 1881–1899), which replaces the lower bound of $H$ by the uniform lower bound of $H^\varepsilon$.
- The paper writes one constant $C$ for all of (A2); the definition isolates the two bounds that the a priori estimate reads. The paper's $|p|$ is Euclidean, while here $\|p\|$ is the sup norm, as in the library's `HypothesisPowerGrowth`; the two norms are equivalent with constants depending on $d$, so the class of Hamiltonians is the same up to a change of $c$.
- The definition is in `MFG.Spec.Weak.PowerGrowthOperator`; `MFG.Weak.PowerGrowth.CoercivityBounds.mk` is its constructor, with fields `H_zero_momentum_upper`, `H_lower`, `hc`, `hα` and `hβ`. The three conditions were added on 15 December 2026 (`docs/SPEC_CHANGES.md`); before, the definition left them to the theorems, and the Codex and Antigravity audits of 11 and 13 December objected to that.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Weak.PowerGrowth.CoercivityBounds`, in `MFG.Spec.Weak.PowerGrowthOperator`

```lean
MFG.Weak.PowerGrowth.CoercivityBounds {d : ℕ}
  (H : MFG.Systems.PowerGrowth.Point d → MFG.Systems.PowerGrowth.Point d → ℝ → ℝ) (c α β : ℝ) : Prop
```

## Lean dependencies

- [[Power-Growth-Coordinate-Setting]]
<!-- generated:end -->
