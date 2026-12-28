---
type: "theorem"
title: "Torus weak derivatives have zero mean"
summary: "Every coordinate weak derivative of a torus Sobolev function has Haar integral zero."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.integral_gradient_eq_zero"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-WEAK-GRADIENT-ZERO-MEAN"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: "codex"
review: "agent"
---

## Statement

For every $d\ge 0$, $1\le p\le\infty$, $u$ in the [[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$ and coordinate $i$,
$$
\int_{\mathbb T^d} D_iu\,d\mu_d=0,
$$
where $\mu_d$ is normalized Haar measure from [[Torus-Measure]].

## Why it matters

Periodicity removes the boundary term. This is the identity behind mean-zero
normalizations and Poincaré–Wirtinger estimates such as [[Torus-Poincare-Wirtinger]].

## Proof idea

Test the weak equation of [[Torus-Weak-Derivative]] with the constant periodic function
$1$, whose derivative vanishes.

## Fidelity

Local periodic corollary of the weak-derivative definition. Evans, §5.2.1, p. 256, gives
the definition and is background, not an exact numbered periodic statement. The integral is a
genuine Bochner integral, because $D_iu\in L^p\subseteq L^1$ on a probability space.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.integral_gradient_eq_zero`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.integral_gradient_eq_zero {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) (i : Fin d) :
  ∫ (x : UnitAddTorus (Fin d)),
      ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x ∂AnalysisBase.Domains.torusMeasure d =
    0
```

**Proof record:** [[Torus-Weak-Gradient-Zero-Mean.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
