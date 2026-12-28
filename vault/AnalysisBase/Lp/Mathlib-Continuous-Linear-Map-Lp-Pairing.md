---
type: "definition"
title: "Bilinear Lp pairing"
summary: "Continuous bilinear integral pairing between conjugate Lp spaces induced by a continuous bilinear map."
tags: ["analysis", "lp"]
aliases: []
lean: ["ContinuousLinearMap.lpPairing"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $\mathbb{K}$ be a nontrivially normed field, let $E$ and $F$ be normed $\mathbb{K}$-spaces, and let $G$ be a complete normed space over both $\mathbb{R}$ and $\mathbb{K}$ with commuting scalar actions. Given Hölder conjugate exponents $p, q \in [1, \infty]$ satisfying $p^{-1} + q^{-1} = 1$ and a continuous $\mathbb{K}$-bilinear map $B : E \to \mathcal{L}(F, G)$, the bilinear [[Mathlib-Lp|$L^p$]] pairing (*ContinuousLinearMap.lpPairing*) is the continuous $\mathbb{K}$-bilinear map
$$
L^p(\alpha, \mu; E) \to \mathcal{L}\bigl(L^q(\alpha, \mu; F),\, G\bigr), \qquad (f, g) \mapsto \int_\alpha B(f(x))(g(x))\, d\mu(x),
$$
constructed by composing the continuous bilinear Hölder multiplication $L^p(\alpha, \mu; E) \times L^q(\alpha, \mu; F) \to L^1(\alpha, \mu; G)$ with the continuous linear [[Mathlib-Integral|Bochner integral]] on $L^1(\alpha, \mu; G)$.

## Why it matters

Used in [[Norm-Inner-LpPairing-Le]] to bound the inner-product pairing of vector-valued $L^p$ and $L^q$ fields.

## Behaviour

- Requires typeclass instances `Fact (1 ≤ p)`, `Fact (1 ≤ q)`, `HolderConjugate p q`, and `CompleteSpace G`.
- Satisfies $\|B.\mathrm{lpPairing}(f, g)\|_G \le \|B\| \, \|f\|_{L^p} \|g\|_{L^q}$ for all $f \in L^p(\mu; E)$ and $g \in L^q(\mu; F)$, including the endpoint pairs $(1, \infty)$ and $(\infty, 1)$.

## Fidelity

Matches the standard duality pairing between Bochner $L^p$ and $L^q$ spaces induced by a bounded bilinear form, bundled as a curried continuous linear map `Lp E p μ →L[𝕜] Lp F q μ →L[𝕜] G`.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `ContinuousLinearMap.lpPairing`, in `Mathlib.MeasureTheory.Function.Holder`

```lean
ContinuousLinearMap.lpPairing.{u_1, u_2, u_3, u_4, u_5} {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3}
  {F : Type u_4} {G : Type u_5} {m : MeasurableSpace α} (μ : MeasureTheory.Measure α)
  (p q : ENNReal) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [Fact (1 ≤ p)]
  [Fact (1 ≤ q)] [p.HolderConjugate q] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G] [CompleteSpace G]
  (B : E →L[𝕜] F →L[𝕜] G) : ↥(MeasureTheory.Lp E p μ) →L[𝕜] ↥(MeasureTheory.Lp F q μ) →L[𝕜] G
```

## Lean dependencies

None with notes.
<!-- generated:end -->
