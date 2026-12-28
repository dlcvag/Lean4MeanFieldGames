---
type: "theorem"
title: "Smooth multipliers in the torus Sobolev space"
summary: "Multiplication by a smooth periodic function preserves the torus Sobolev space and satisfies the weak Leibniz rule."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusProducts"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $d$ be a natural number, including $0$, and let $1\le p\le\infty$. Equip
$\mathbb T^d=(\mathbb R/\mathbb Z)^d$ with normalized Haar measure $\mu$ as in
[[Torus-Measure]]. Let $u$ belong to the real Sobolev space $W^{1,p}(\mathbb T^d)$
of [[Torus-Sobolev-Space]], and let $\varphi$ be a real-valued smooth periodic
function as in [[Smooth-Periodic-Function]]. Write $u(x)$ and $\partial_i u(x)$
for representatives of its value and coordinate weak derivatives, and write
$\varphi(x)$ and $\partial_i\varphi(x)$ for the descended smooth function and
its classical coordinate derivatives on the torus.

There exists $w\in W^{1,p}(\mathbb T^d)$ such that
$$
w(x)=\varphi(x)u(x)\qquad\text{for }\mu\text{-almost every }x,
$$
and, for each $i\in\{1,\ldots,d\}$,
$$
\partial_i w(x)=\varphi(x)\partial_i u(x)+u(x)\partial_i\varphi(x)
\qquad\text{for }\mu\text{-almost every }x.
$$

## Why it matters

Smooth multipliers produce admissible Sobolev test functions and support localization
and energy estimates in periodic PDE. This rule also supplies the smooth approximation
step in [[Torus-Sobolev-Bounded-Product]].

## Proof idea

The smooth periodic multiplier and its derivatives are bounded on the compact torus,
so the proposed value and derivatives belong to $L^p$. Test the weak derivative of
$u$ against the product of the multiplier and an arbitrary smooth periodic test.
The classical product rule and integrability of all pairings give the required weak
identity. Package the value and derivatives as an element of the weak-gradient graph.

## Fidelity

Evans, *Partial Differential Equations*, second edition (2010), §5.2.3, Theorem 1(iv),
printed p. 261, gives the product rule for a compactly supported smooth multiplier on
an open Euclidean set. This is its first-order periodic adaptation: the domain is the
unit torus with Haar measure of mass $1$, and the multiplier is a globally smooth
$\mathbb Z^d$-periodic Euclidean function, with no compact-support condition on its
Euclidean lift. The compact torus supplies the boundedness needed for the rule.

Only $k=1$ is stated here, rather than the source's higher-order formula; the exponent
range $1\le p\le\infty$ is the source's. Lean permits $d=0$, when there are no derivative
conditions. Sobolev values and gradients are real $L^p$ classes, and the conclusion
asserts existence of an element with the displayed representatives almost everywhere;
it does not assert pointwise equality everywhere or a norm estimate. Bundled smoothness ensures that the classical
derivatives are genuine derivatives, not default values of a total derivative operator.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusProducts`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier`, in `AnalysisBase.Sobolev.TorusProducts`

```lean
AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) (φ : AnalysisBase.Domains.SmoothPeriodic d) :
  ∃ w,
    (↑↑(AnalysisBase.Sobolev.Torus.value w) =ᵐ[AnalysisBase.Domains.torusMeasure d] fun x =>
        φ.toTorus x * ↑↑(AnalysisBase.Sobolev.Torus.value u) x) ∧
      ∀ (i : Fin d),
        ↑↑((AnalysisBase.Sobolev.Torus.gradient i) w) =ᵐ[AnalysisBase.Domains.torusMeasure d]
          fun x =>
          φ.toTorus x * ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x +
            ↑↑(AnalysisBase.Sobolev.Torus.value u) x * φ.derivToTorus i x
```

**Proof record:** [[Torus-Sobolev-Smooth-Multiplier.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
