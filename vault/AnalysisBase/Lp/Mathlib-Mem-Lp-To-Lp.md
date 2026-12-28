---
type: "definition"
title: "Projection of an Lp function to its equivalence class"
summary: "Canonical map sending a function satisfying MemLp to its equivalence class in Lp."
tags: ["analysis", "lp"]
aliases: []
lean: ["MeasureTheory.MemLp.toLp"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $E$ be a normed additive commutative group, and let $p \in [0, \infty]$. Given a function $f : \alpha \to E$ and a proof $h : \mathrm{MemLp}(f, p, \mu)$ of [[Mathlib-Mem-Lp|membership in $\mathcal{L}^p(\mu)$]], *MeasureTheory.MemLp.toLp* $f\; h$ is the corresponding equivalence class $[f]_{\mu}$ in the quotient space [[Mathlib-Lp|$L^p(\alpha, \mu; E)$]].

## Why it matters

Bridges statements about concrete functions $f : \alpha \to E$ and statements about the Banach space $L^p(\alpha, \mu; E)$ in [[Lp-Duality-Finite-Measure]], [[Lp-Duality-Sigma-Finite]], [[Weak-Limit-Of-AE-Limit]], [[Weak-Limit-Of-L1-Limit]], [[Nemytskii-Continuous]], and [[Norm-Inner-LpPairing-Le]].

## Behaviour

- Satisfies `hf.toLp f = hg.toLp g ↔ f =ᵐ[μ] g` and `‖hf.toLp f‖ = (eLpNorm f p μ).toReal`.
- Coercing `hf.toLp f` back to a function via [[Mathlib-AE-Eq-Fun-Cast|`AEEqFun.cast`]] agrees with $f$ $\mu$-almost everywhere, but need not equal $f(x)$ at individual points $x$ of measure zero.

## Fidelity

Represents the canonical quotient map $\mathcal{L}^p(\alpha, \mu; E) \to L^p(\alpha, \mu; E)$ that is usually left implicit in informal mathematical writing.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.MemLp.toLp`, in `Mathlib.MeasureTheory.Function.LpSpace.Basic`

```lean
MeasureTheory.MemLp.toLp.{u_1, u_4} {α : Type u_1} {E : Type u_4} {m : MeasurableSpace α}
  {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] (f : α → E)
  (h_mem_ℒp : MeasureTheory.MemLp f p μ) : ↥(MeasureTheory.Lp E p μ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
