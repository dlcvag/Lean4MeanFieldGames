---
type: "theorem"
title: "Lax--Milgram bijectivity for modulus-coercive operators over C"
summary: "A continuous C-linear operator T on a complex Hilbert space satisfying alpha ||u||^2 <= |<Tu, u>| for some alpha > 0 is bijective."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.bijective_of_norm_inner_ge"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ComplexHilbert"
sources: ["brezisFunctionalAnalysisSobolev2010"]
restates_mathlib: "ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map"
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a complex Hilbert space and let $T : H \to H$ be a continuous $\mathbb{C}$-linear operator. Assume there exists $\alpha > 0$ such that
$$\alpha \|u\|^2 \le |\langle T u, u \rangle| \quad \text{for all } u \in H.$$
Then $T$ is bijective.

## Why it matters

In spectral and elliptic PDE problems over $\mathbb{C}$—such as resolvent estimates $(T - \lambda I)^{-1}$ outside the closure of the numerical range—coercivity naturally appears in modulus $|\langle T u, u \rangle| \ge \alpha \|u\|^2$ rather than after fixing a rotation of the real part.

## Proof idea

By Cauchy--Schwarz, $\alpha \|u\|^2 \le |\langle T u, u \rangle| \le \|T u\| \|u\|$, so $\|T u\| \ge \alpha \|u\|$ for all $u \in H$: $T$ is injective with closed range. Any $v$ orthogonal to the range of $T$ satisfies $0 = |\langle T v, v \rangle| \ge \alpha \|v\|^2$, giving $v = 0$, so the closed range of $T$ is dense and hence all of $H$.

## Fidelity

Brezis (2011), Proposition 11.29, equation (18), printed p. 365. Mathlib's inner product `⟪T u, u⟫_ℂ` is the complex conjugate of Brezis's `(T u, u)`, so the modulus `‖⟪T u, u⟫_ℂ‖` equals $|(T u, u)|$ identically.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ComplexHilbert`

**Lean:** `AnalysisBase.FunctionalAnalysis.bijective_of_norm_inner_ge`, in `AnalysisBase.FunctionalAnalysis.ComplexHilbert`

```lean
AnalysisBase.FunctionalAnalysis.bijective_of_norm_inner_ge.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) {α : ℝ}
  (hα : 0 < α) (h : ∀ (u : H), α * ‖u‖ ^ 2 ≤ ‖inner ℂ (T u) u‖) : Function.Bijective ⇑T
```

**Proof record:** [[Lax-Milgram-Complex-Coercive-Modulus.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
