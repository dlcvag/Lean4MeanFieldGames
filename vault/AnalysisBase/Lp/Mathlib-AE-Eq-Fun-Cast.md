---
type: "definition"
title: "Representative function of an a.e. equivalence class"
summary: "Chosen strongly measurable representative of an almost-everywhere equivalence class."
tags: ["analysis", "measure-theory", "lp"]
aliases: []
lean: ["MeasureTheory.AEEqFun.cast"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space and let $\beta$ be a topological space. Given an [[Mathlib-AE-Eq-Fun|almost-everywhere equivalence class]] $f \in \alpha \to_{\mu} \beta$, the function coercion *MeasureTheory.AEEqFun.cast* $f : \alpha \to \beta$ chooses a concrete strongly measurable representative of the class $f$, choosing a constant function whenever $f$ contains a constant representative.

## Why it matters

Used implicitly whenever an element of [[Mathlib-Lp|$L^p(\alpha, \mu; E)$]] or $\alpha \to_{\mu} \beta$ is evaluated pointwise inside an integral or norm, such as in [[Lp-Duality-Finite-Measure]], [[Lp-Duality-Sigma-Finite]], [[Kolmogorov-Riesz]], and [[Nemytskii-Continuous]].

## Behaviour

- Both branches choose. If the class $f$ contains a constant function, `cast f` is some constant function in the class, picked by `Classical.choose`. When $\mu = 0$ every constant lies in the class, so which constant is picked is not determined: Mathlib's `coeFn_const_eq`, which says that `cast` of the class of the constant $b$ is $b$ at every point, assumes `[NeZero μ]`, and without it `coeFn_const_eq'` gives only some constant. Otherwise `cast f` is the strongly measurable modification of `Quotient.out f`, a representative that choice also picks, so neither branch is canonical.
- `cast` is a function on the quotient, so equal classes have equal casts, and changing $g$ on a null set doesn't change `cast (AEEqFun.mk g hg)`. What fails is agreement with the input at each point: `cast (AEEqFun.mk g hg)` equals $g$ only $\mu$-almost everywhere. So only $\mu$-almost-everywhere statements comparing `cast f` with a given representative are meaningful.

## Fidelity

On paper one writes $f(x)$ for an element $f \in L^p(\mu)$ by tacitly picking a representative in the equivalence class; `AEEqFun.cast` is Lean's explicit `CoeFun` coercion performing that choice.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.AEEqFun.cast`, in `Mathlib.MeasureTheory.Function.AEEqFun`

```lean
MeasureTheory.AEEqFun.cast.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [TopologicalSpace β] (f : α →ₘ[μ] β) : α → β
```

## Lean dependencies

None with notes.
<!-- generated:end -->
