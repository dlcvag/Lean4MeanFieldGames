---
type: "definition"
title: "Standing regularity (H1) of a power-growth Hamiltonian"
summary: "H is periodic and measurable, continuous in (p, m) on positive densities for almost every x, has the supplied field DpH as its momentum derivative, and DpH is continuous in (p, m)."
tags: ["mfg", "power-growth", "hamiltonian"]
aliases: []
lean: ["MFG.Systems.PowerGrowth.RegularityH", "MFG.Systems.PowerGrowth.RegularityH.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $d$ be a natural number, $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $D_pH : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$, in the [[Power-Growth-Coordinate-Setting|coordinate setting]], with $Q = [0,1)^d$ and Lebesgue measure on $Q$. The pair $(H, D_pH)$ satisfies the standing regularity (H1) if:

1. for every $p$ and every $m > 0$, the function $x \mapsto H(x, p, m)$ is periodic under $\mathbb{Z}^d$;
2. the map $(x, p, m) \mapsto H(x, p, m)$ is measurable on $\mathbb{R}^d \times \mathbb{R}^d \times (0, \infty)$, with the Borel sets of $\mathbb{R}^d$ and the trace of the Borel sets of $\mathbb{R}$ on $(0, \infty)$;
3. for almost every $x \in Q$, the map $(p, m) \mapsto H(x, p, m)$ is continuous on $\mathbb{R}^d \times (0, \infty)$;
4. for almost every $x \in Q$, for every $p$ and every $m > 0$, the map $q \mapsto H(x, q, m)$ is Fréchet differentiable at $p$ with derivative $w \mapsto D_pH(x, p, m) \cdot w$;
5. for almost every $x \in Q$, the map $(p, m) \mapsto D_pH(x, p, m)$ is continuous on $\mathbb{R}^d \times (0, \infty)$.

Values at $m \le 0$ play no role.

## Why it matters

It is the regularity part of every power-growth hypothesis: [[Power-Growth-Monotone-Hypothesis]] extends it with Lasry–Lions monotonicity. Measurability gives measurable compositions $x \mapsto H(x, Du(x), m(x))$, continuity is what the passage to limits uses, and item 4 makes $D_pH$ the actual momentum gradient.

## Behaviour

`MFG.Systems.PowerGrowth.RegularityH.mk` is the constructor, with the five fields `periodic_H`, `measurable_H`, `continuous_H_pm`, `hasFDerivAt_H_p` and `continuous_DpH_pm`. For instance $H(x, p, m) = |p|_2^2/2 - m$, with $|p|_2$ the Euclidean norm, and $D_pH(x, p, m) = p$ satisfy it, by direct computation (not a Lean example). Consequences under the further hypotheses are in `MFG.Systems.PowerGrowthEstimates`, such as `hamiltonian_convex` under monotonicity.

Vacuity check: the derivative is asserted with `HasFDerivAt`, not computed with `fderiv`, so a nondifferentiable $H$ fails item 4 rather than receiving the derivative $0$.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), hypothesis (H1) (label `a:regularityH`, lines 379–381 of the revised source): $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ is measurable, and $(p, m) \mapsto H(x, p, m)$ and $(p, m) \mapsto D_pH(x, p, m)$ are continuous on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$.
- A function on $\mathbb{T}^d$ is represented by a periodic function on $\mathbb{R}^d$, so item 1 is part of reading $H$ as a function on the torus, and "a.e. $x \in \mathbb{T}^d$" becomes "a.e. $x \in Q$".
- The paper writes $D_pH$ for the $p$-gradient, presupposing that it exists; here $D_pH$ is supplied and item 4 requires it to be the derivative. The derivative does not depend on the norm on $\mathbb{R}^d$.
- The paper's (H2) and (H3) (labels `a:Hat0`, `a:mDpHat0`), on the limits at $m = 0$, are not assumed: under the power-growth hypotheses the library proves them (`tendsto_hamiltonian_zero`, `tendsto_flux_zero`), with the extensions of [[Power-Growth-Boundary-Extensions]].
- The definition is in `MFG.Spec.Systems.PowerGrowth`. Lean generates matchers for the pattern-matching lambda in item 2; they carry no meaning of their own.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Systems.PowerGrowth.RegularityH`, in `MFG.Spec.Systems.PowerGrowth`

```lean
MFG.Systems.PowerGrowth.RegularityH {d : ℕ}
  (H : MFG.Systems.PowerGrowth.Point d → MFG.Systems.PowerGrowth.Point d → ℝ → ℝ)
  (DpH :
    MFG.Systems.PowerGrowth.Point d →
      MFG.Systems.PowerGrowth.Point d → ℝ → MFG.Systems.PowerGrowth.Point d) :
  Prop
```

## Lean dependencies

- [[Power-Growth-Coordinate-Setting]]
<!-- generated:end -->
