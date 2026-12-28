---
type: "theorem"
title: "Caristi's fixed point theorem"
summary: "A self-map whose displacement is controlled by the decrease of a lower semicontinuous potential has a fixed point."
tags: ["analysis", "convexity", "fixed-points"]
aliases: []
lean: ["AnalysisBase.Convex.caristi_fixed_point"]
challenge: "Challenges.AnalysisBase.Convex.Ekeland"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(X,d)$ be a nonempty complete metric space, let $\varphi:X\to\mathbb R$
be lower semicontinuous and bounded below, and let $T:X\to X$ satisfy
$$
d(x,T(x))\le\varphi(x)-\varphi(T(x))\qquad\text{for every }x\in X.
$$
Then there is $x\in X$ such that $T(x)=x$.

## Why it matters

This turns a potential-decrease estimate into existence of a fixed point without
requiring continuity or a contraction estimate for the map. It is a direct application
of [[Ekeland-Variational-Principle]].

## Proof idea

Choose any starting point and apply the real-valued Ekeland principle with slope $1$.
At the resulting point $v$, if $T(v)\ne v$, strict perturbed minimality gives
$\varphi(v)<\varphi(T(v))+d(v,T(v))$. The assumed decrease inequality gives the
opposite weak inequality, a contradiction.

## Fidelity

Ekeland (1979), *Nonconvex Minimization Problems*, Theorem 2, printed p. 447,
states the metric fixed-point result and derives it from the variational principle
(Theorem 1 bis, printed p. 446). The proof here likewise uses the real-valued
[[Ekeland-Variational-Principle]]. The registered source `Ekeland` is Ekeland and
Témam (1999), Chapter I, Section 6.2, Theorem 6.1, printed pp. 29–30, for that
principle, rather than a separately numbered Caristi theorem.

Lean explicitly assumes nonemptiness: on an empty metric space the universal
hypotheses hold but the fixed-point conclusion fails. The potential is real-valued,
so its difference is defined everywhere. Lean explicitly requires boundedness below,
as does the variational principle used in the source's proof. This is essential:
$T(x)=x+1$ and $\varphi(x)=-x$ on $\mathbb R$ satisfy the decrease inequality but
have no fixed point. No continuity of $T$ is required.

The accessible text extraction of the 1979 Theorem 2 does not display a lower-bound
hypothesis; the printed page could not be visually checked, so whether this is a
source omission or an extraction issue remains unverified. The proposal also cites
Caristi (1976), *Fixed Point Theorems for Mappings Satisfying Inwardness Conditions*,
Theorem 2.1', printed p. 244; that original theorem was not accessible for inspection.
Neither article has a key in the project's bibliography, so neither is listed in
`sources`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Ekeland`

**Lean:** `AnalysisBase.Convex.caristi_fixed_point`, in `AnalysisBase.Convex.Ekeland`

```lean
AnalysisBase.Convex.caristi_fixed_point.{u_1} {X : Type u_1} [MetricSpace X] [CompleteSpace X]
  [Nonempty X] (T : X → X) (φ : X → ℝ) (hlsc : LowerSemicontinuous φ)
  (hbdd : BddBelow (Set.range φ)) (hT : ∀ (x : X), dist x (T x) ≤ φ x - φ (T x)) : ∃ x, T x = x
```

**Proof record:** [[Caristi-Fixed-Point.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
