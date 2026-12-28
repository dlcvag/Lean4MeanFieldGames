---
type: "definition"
title: "First-order Sobolev space on an interval"
summary: "The Sobolev space W^{1,p}(I) (1 ≤ p ≤ ∞) on an open set I ⊆ ℝ, defined as the weak-derivative graph in L^p(I) ×₁ L^p(I) with norm ‖u‖_{L^p(I)} + ‖u'‖_{L^p(I)}."
tags: ["analysis", "sobolev", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.Sobolev.Interval.W1p", "AnalysisBase.Sobolev.Interval.weakDerivGraph", "AnalysisBase.Sobolev.Interval.Ambient", "AnalysisBase.Sobolev.Interval.HasWeakDeriv", "AnalysisBase.Sobolev.Interval.C1Test", "AnalysisBase.Sobolev.Interval.instCoeFunC1Test", "AnalysisBase.Sobolev.Interval.testPairing", "AnalysisBase.Sobolev.Interval.value", "AnalysisBase.Sobolev.Interval.weakDeriv", "AnalysisBase.Sobolev.Interval.ofWeakDeriv", "AnalysisBase.Sobolev.Interval.HasWeakDeriv.integrableOn_mul", "AnalysisBase.Sobolev.Interval.hasWeakDeriv_congr", "AnalysisBase.Sobolev.Interval.hasWeakDeriv_Ioo_iff", "AnalysisBase.Sobolev.Interval.HasWeakDeriv.unique", "AnalysisBase.Sobolev.Interval.norm_eq", "AnalysisBase.Sobolev.Interval.mem_weakDerivGraph_iff", "AnalysisBase.Sobolev.Interval.hasWeakDeriv", "AnalysisBase.Sobolev.Interval.value_ofWeakDeriv", "AnalysisBase.Sobolev.Interval.weakDeriv_ofWeakDeriv", "AnalysisBase.Sobolev.Interval.value_injective", "AnalysisBase.Sobolev.Interval.C1Test.mk", "AnalysisBase.Sobolev.Interval.C1Test.toFun", "AnalysisBase.Sobolev.Interval.H1Ambient", "AnalysisBase.Sobolev.Interval.h1Graph", "AnalysisBase.Sobolev.Interval.H1", "AnalysisBase.Sobolev.Interval.H1.value", "AnalysisBase.Sobolev.Interval.H1.weakDeriv", "AnalysisBase.Sobolev.Interval.H1.equivW1p"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $I \subseteq \mathbb{R}$ be an open set and $1 \le p \le \infty$. A **test function** on $I$ is a continuously differentiable function $\varphi \in C^1(\mathbb{R})$ with compact topological support contained in $I$. Two functions $u, g : \mathbb{R} \to \mathbb{R}$ satisfy that **$g$ is a weak derivative of $u$ on $I$** if $u$ and $g$ are locally integrable on $I$ with respect to Lebesgue measure and
$$
\int_I u(x)\,\varphi'(x)\,dx = -\int_I g(x)\,\varphi(x)\,dx
$$
for every test function $\varphi \in C_c^1(I)$. Any two weak derivatives of $u$ on $I$ agree almost everywhere on $I$.

Let $L^p(I) \times_1 L^p(I)$ denote the $\ell^1$-normed product of two copies of $L^p(I)$ with Lebesgue measure restricted to $I$. The **first-order Sobolev space** $W^{1,p}(I)$ is the linear subspace of pairs $(u, g) \in L^p(I) \times_1 L^p(I)$ such that $g$ is a weak derivative of $u$ on $I$, equipped with the inherited norm
$$
\lVert (u, g) \rVert_{W^{1,p}(I)} = \lVert u \rVert_{L^p(I)} + \lVert g \rVert_{L^p(I)}.
$$
The continuous linear value and weak-derivative projections map $(u, g)$ to $u$ and $g$ in $L^p(I)$, respectively, and the value projection is injective so that $u$ uniquely determines $(u, g) \in W^{1,p}(I)$.

## Why it matters

This is the fundamental one-dimensional Sobolev space $W^{1,p}(I)$ for both bounded and unbounded intervals $I \subseteq \mathbb{R}$, providing the setting for [[Interval-Sobolev-Completeness]], [[Interval-Sobolev-Reflexivity]], [[Interval-Sobolev-Separability]], and [[Interval-H1-Hilbert-Space]].

## Fidelity

This formalizes Brezis (2011), Section 8.2, printed pp. 202–203. Differences from Brezis:
- Brezis defines $W^{1,p}(I)$ as a subset of $L^p(I)$ and then identifies it with its graph in $L^p(I) \times L^p(I)$ to prove Proposition 8.1 (p. 204). Lean defines `W1p I p` directly as the weak-derivative graph `weakDerivGraph I p` inside `WithLp 1 (Lp ℝ p (volume.restrict I) × Lp ℝ p (volume.restrict I))`, which yields the exact sum norm $\|u\|_{L^p} + \|u'\|_{L^p}$ from p. 203; `value_injective` recovers the identification with a subspace of $L^p(I)$.
- The domain is an open set `I : Opens ℝ` rather than only an open interval; an interval is passed as, for example, `⟨Set.Ioo a b, isOpen_Ioo⟩`, and `Set.Ioi a`, `Set.Iio b` and `Set.univ` likewise. Uniqueness of weak derivatives (`HasWeakDeriv.unique`, `value_injective`) uses the openness that the carrier `I : Opens ℝ` provides, with no separate hypothesis.

Vacuity check: the definitions are non-vacuous and satisfiable (e.g., $I = (0, 1)$, $p = 2$, $u = g \equiv 0$). `C1Test I` requires `ContDiff ℝ 1` so `deriv φ` is always a classical derivative, and `HasWeakDeriv` explicitly requires `LocallyIntegrableOn` for both $u$ and $g$ on $I$, ensuring via `HasWeakDeriv.integrableOn_mul` that both $u \varphi'$ and $g \varphi$ are genuinely Bochner integrable on $I$ and neither integral defaults to zero.

The carrier $I$ is an open set, `I : Opens ℝ`, as in Brezis, by the owner's decision R4 of 2 December 2026 (`pending_decisions.md`). An earlier version allowed an arbitrary set $I \subseteq \mathbb{R}$, and theorems that needed openness assumed it separately.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.Interval.W1p`, in `AnalysisBase.Spec.Sobolev.Interval`

```lean
AnalysisBase.Sobolev.Interval.W1p (I : TopologicalSpace.Opens ℝ) (p : ENNReal) [Fact (1 ≤ p)] :
  Submodule ℝ (AnalysisBase.Sobolev.Interval.Ambient I p)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
