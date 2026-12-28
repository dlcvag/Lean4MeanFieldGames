---
type: "definition"
title: "Coordinate setting for power-growth mean-field games"
summary: "Coordinate space with the sup norm, real and vector fields on it, the unit cube with Lebesgue measure, integrability on the cube, integer periodicity, and the dot-product functional."
tags: ["mfg", "power-growth", "domains"]
aliases: []
lean: ["MFG.Systems.PowerGrowth.Point", "MFG.Systems.PowerGrowth.Field", "MFG.Systems.PowerGrowth.Gradient", "MFG.Systems.PowerGrowth.UnitCube", "MFG.Systems.PowerGrowth.cubeMeasure", "MFG.Systems.PowerGrowth.MemLpPer", "MFG.Systems.PowerGrowth.IsPeriodic", "MFG.Systems.PowerGrowth.dotFunctional"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $d$ be a natural number. Coordinate space is $\mathbb{R}^d$, read as the space of functions $\{1, \dots, d\} \to \mathbb{R}$, with the sup norm $\|p\| = \max_i |p_i|$ (and $\|p\| = 0$ when $d = 0$). A field is a function $\mathbb{R}^d \to \mathbb{R}$, and a gradient field is a function $\mathbb{R}^d \to \mathbb{R}^d$.

The unit cube is the half-open cube $Q = [0,1)^d$, and the cube measure is Lebesgue measure restricted to $Q$, that is $A \mapsto \lambda^d(A \cap Q)$ on all of $\mathbb{R}^d$. For a normed group $E$, an exponent $p \in [0, \infty]$ and $f : \mathbb{R}^d \to E$, the function $f$ is integrable on the cube with exponent $p$ if it is almost everywhere strongly measurable for the cube measure and $\int_Q \|f\|^p \, dx < \infty$ (for $p = \infty$: $f$ is essentially bounded on $Q$). Despite its use for torus functions, this condition imposes no periodicity.

A function $f$ on $\mathbb{R}^d$, with values in any type, is periodic if $f(x + k) = f(x)$ for every $x \in \mathbb{R}^d$ and every $k \in \mathbb{Z}^d$. For $q \in \mathbb{R}^d$, the dot-product functional of $q$ is the continuous linear map $w \mapsto \sum_{i=1}^d q_i w_i$ from $\mathbb{R}^d$ to $\mathbb{R}$.

## Why it matters

These are the carriers of the power-growth hypotheses ([[Power-Growth-Regularity-H1]], [[Power-Growth-Monotone-Hypothesis]], [[Power-Growth-Hypothesis]]) and of the weak power-growth estimates, such as [[Uniform-Estimates-Split-Constant-Regularizer]]. Functions on the torus enter through their representatives on coordinate space, and integrals over the torus become integrals over $Q$ with the cube measure.

## Behaviour

`MFG.Systems.PowerGrowth.cubeMeasure_univ` proves that the cube measure of $\mathbb{R}^d$ is $1$, so it is a probability measure, also for $d = 0$, where $Q$ is the single point. The dot-product functional is the derivative that [[Power-Growth-Regularity-H1]] prescribes for $p \mapsto H(x, p, m)$.

Vacuity check: no derivative, integral or division occurs in the definitions. The integrability condition is Mathlib's `MemLp` for the cube measure.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the standing setting: $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ (hypothesis (H1), label `a:regularityH`) and Lebesgue spaces on the torus.
- The paper works on $\mathbb{T}^d$ with the Euclidean norm $|p|$. Here functions live on $\mathbb{R}^d$; periodicity, where needed, is a separate hypothesis, and integrals are taken over the fundamental cell $Q$. The norm on $\mathbb{R}^d$ is the sup norm, which is equivalent to the Euclidean norm with constants depending on $d$. The dot product is the usual Euclidean one.
- The definitions are in `MFG.Spec.Systems.PowerGrowth`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Systems.PowerGrowth.Point`, in `MFG.Spec.Systems.PowerGrowth`

```lean
MFG.Systems.PowerGrowth.Point (d : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
