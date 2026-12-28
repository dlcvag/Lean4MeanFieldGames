---
type: "definition"
title: "Weak derivatives on the torus"
summary: "Integrable torus representatives satisfy periodic integration by parts against every smooth periodic test."
tags: ["analysis", "domains"]
aliases: []
lean: ["AnalysisBase.Domains.HasWeakDeriv"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

Let $i\in\{1,\ldots,d\}$ and let $f,g:\mathbb T^d\to\mathbb R$. The relation that $g$ is the $i$th weak derivative of $f$ requires $f,g\in L^1(\mathbb T^d)$ and, for every smooth periodic Euclidean test $\varphi$,
$$
\int_{(0,1]^d} g(q(x))\varphi(x)\,dx
=-\int_{(0,1]^d} f(q(x))\partial_i\varphi(x)\,dx,
$$
where $q$ is the coordinatewise quotient map. Equivalently, by the proved cell bridge, the two pairings can be taken on the torus against the descended test and its descended partial derivative.

## Why it matters

This gives a representative-level meaning to the coordinate weak derivatives stored in the torus Sobolev graph, without imposing a classical derivative on $f$. The measure and tests are fixed in [[Torus-Measure]] and [[Smooth-Periodic-Function]].

## Behaviour

`SmoothPeriodic.hasWeakDeriv` in `AnalysisBase.Domains.TorusWeakDerivative` proves that a smooth periodic function has its classical partial derivative as a weak derivative. `hasWeakDeriv_zero` supplies the zero example. `hasWeakDeriv_congr` proves invariance under almost-everywhere changes of either representative, and `HasWeakDeriv.unique` proves uniqueness up to almost-everywhere equality. `HasWeakDeriv.integrable_test` and `HasWeakDeriv.integrable_deriv_test` verify both displayed products are integrable.

## Fidelity

Brezis (2011), §9.1, printed p. 263, defines Sobolev weak derivatives by integration by parts with compactly supported smooth tests; printed p. 264, Remarks 2–3, identifies classical and distributional derivatives. The sign here is the same. The geometry differs explicitly: the torus has normalized Haar measure of mass $1$, tests are globally $C^\infty$ and integer-periodic, and the Euclidean cell is $(0,1]^d$. Periodicity replaces Euclidean boundary support restrictions.

The relation demands global $L^1$ membership of both representatives, rather than only local integrability. This is appropriate to the finite torus measure and follows from $L^p$ membership for $p\ge1$. Lean's integral is $0$ for a nonintegrable function, so the two $L^1$ conditions and the proved boundedness of the tests are essential. Test differentiation uses genuine derivatives because smoothness is bundled. The definition makes sense for any natural $d$; there is no coordinate to differentiate when $d=0$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Domains.HasWeakDeriv`, in `AnalysisBase.Spec.Domains.Torus`

```lean
AnalysisBase.Domains.HasWeakDeriv {d : ℕ} (i : Fin d) (f g : UnitAddTorus (Fin d) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
