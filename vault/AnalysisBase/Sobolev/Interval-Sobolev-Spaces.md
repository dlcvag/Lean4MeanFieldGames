---
type: "definition"
title: "Bundled interval Sobolev spaces $W^{1,p}(I)$ and $W_0^{1,p}(I)$"
summary: "The jet space L^p(I) ×₁ L^p(I) with sum norm, the closed Sobolev graph W^{1,p}(I), and the zero-trace closure W₀^{1,p}(I) of C_c¹(I) test jets, together with their completeness and bounded-interval trace characterization."
tags: ["analysis", "sobolev", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.Sobolev.IntervalJet", "AnalysisBase.Sobolev.intervalSobolevGraph", "AnalysisBase.Sobolev.intervalSobolevZero", "AnalysisBase.Sobolev.mem_intervalSobolevGraph_iff", "AnalysisBase.Sobolev.isClosed_intervalSobolevGraph", "AnalysisBase.Sobolev.instCompleteSpaceIntervalSobolevGraph", "AnalysisBase.Sobolev.isClosed_intervalSobolevZero", "AnalysisBase.Sobolev.instCompleteSpaceIntervalSobolevZero", "AnalysisBase.Sobolev.intervalSobolevZero_le_intervalSobolevGraph", "AnalysisBase.Sobolev.mem_intervalSobolevZero_Ioo_iff"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $I \subseteq \mathbb{R}$ be an open set and $1 \le p \le \infty$. The **interval jet space** $L^p(I) \times_1 L^p(I)$ is the product of two copies of $L^p(I)$ (with Lebesgue measure restricted to $I$) equipped with the sum norm $\lVert (u, g) \rVert = \lVert u \rVert_{L^p(I)} + \lVert g \rVert_{L^p(I)}$.

The **interval Sobolev graph** $W^{1,p}(I)$ is the closed linear subspace of pairs $(u, g) \in L^p(I) \times_1 L^p(I)$ satisfying
$$
\int_I u(t)\,\varphi'(t)\,dt = -\int_I g(t)\,\varphi(t)\,dt
$$
for every $\varphi \in C^1(\mathbb{R})$ with compact topological support contained in $I$. The **zero-boundary interval Sobolev space** $W_0^{1,p}(I)$ is the topological closure in $L^p(I) \times_1 L^p(I)$ of the linear span of test jets $(\varphi|_I, \varphi'|_I)$ over all $\varphi \in C^1(\mathbb{R})$ with compact support in $I$. Both $W^{1,p}(I)$ and $W_0^{1,p}(I)$ are closed (hence Banach) subspaces with $W_0^{1,p}(I) \subseteq W^{1,p}(I)$. Moreover, on a bounded open interval $I = (a, b)$ with $a < b$ and $1 \le p < \infty$, a pair $(u, g) \in L^p(a, b) \times_1 L^p(a, b)$ belongs to $W_0^{1,p}(a, b)$ if and only if $(u, g) \in W^{1,p}(a, b)$ and $u$ agrees almost everywhere on $(a, b)$ with a continuous function $\tilde{u} \in C([a, b])$ satisfying $\tilde{u}(a) = 0$ and $\tilde{u}(b) = 0$.

## Why it matters

Equipping $W^{1,p}(I)$ and $W_0^{1,p}(I)$ with the exact sum norm $\lVert u \rVert_{L^p} + \lVert u' \rVert_{L^p}$ provides the Banach spaces needed to formulate the dual norm identities in [[Interval-Sobolev-Zero-Dual]], [[Interval-Sobolev-Zero-Dual-Bounded]], and [[Interval-Sobolev-Dual]].

## Fidelity

This formalizes Brezis (2011), Chapter 8, Section 8.2 (Definition and Proposition 8.1, printed pp. 202–203) and Section 8.3 (Definition of $W_0^{1,p}(I)$ and Theorem 8.12, printed p. 217). Using `WithLp 1` on `Lp ℝ p × Lp ℝ p` yields Brezis's exact sum norm $\lVert u \rVert_{L^p} + \lVert u' \rVert_{L^p}$, and `mem_intervalSobolevZero_Ioo_iff` links the closure-of-$C_c^1$ definition of $W_0^{1,p}(a, b)$ to the vanishing-endpoint characterization on bounded open intervals. Brezis's Theorem 8.12 holds for every open interval, bounded or not: on $(a,\infty)$ and $(-\infty,b)$ it asks $u$ to vanish at the finite endpoint, and $W_0^{1,p}(\mathbb R)=W^{1,p}(\mathbb R)$. This note proves only the bounded case $I=(a,b)$ with $a<b$, a stepping stone in the sense of section 7 of `plan.md`; the unbounded cases are not formalized here. Brezis defines $W_0^{1,p}(I)$ only for $1\le p<\infty$ (printed p. 217), and his footnote 10 there says he does not define it for $p=\infty$. For $p=\infty$ the Lean `intervalSobolevZero I ⊤` is our extension, not a definition from the source: it is the closure of the test jets in the $L^\infty$ sum norm, which is smaller than the space of $W^{1,\infty}$ functions vanishing at the boundary, since a closure in $L^\infty$ of jets $(\varphi,\varphi')$ forces the derivative to be a uniform limit of continuous functions. No theorem of this note attributes a property of it to Brezis, and the bounded-interval characterization `mem_intervalSobolevZero_Ioo_iff` is stated only for $p<\infty$. Note that `Spec/Sobolev/Interval.lean` defines the bundled carriers (`IntervalJet`, `intervalSobolevGraph`, `intervalSobolevZero`) in `AnalysisBase.Sobolev` independently of `AnalysisBase.Sobolev.Interval.W1p` in `IntervalBanach.lean`.

Vacuity check: the definitions are satisfiable (e.g., $I = (0, 1)$, $p = 2$, zero jet). Test functions satisfy `ContDiff ℝ 1 φ` with compact support, so `deriv φ` is classical and both $u \varphi'$ and $g \varphi$ are integrable on $I$.

The carrier $I$ is an open set, `I : Opens ℝ`, as in Brezis, by the owner's decision R4 of 2 December 2026 (`pending_decisions.md`). An earlier version allowed an arbitrary set $I \subseteq \mathbb{R}$, and theorems that needed openness assumed it separately.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.IntervalJet`, in `AnalysisBase.Spec.Sobolev.Interval`

```lean
AnalysisBase.Sobolev.IntervalJet (I : TopologicalSpace.Opens ℝ) (p : ENNReal) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
