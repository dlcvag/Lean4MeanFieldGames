---
type: "definition"
title: "Bounded variation on an open Euclidean set"
summary: "An integrable function is BV when its pairings with divergences of unit C1 test fields are uniformly bounded."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.MemBV", "AnalysisBase.BoundedVariation.variation", "AnalysisBase.BoundedVariation.E", "AnalysisBase.BoundedVariation.coordDeriv", "AnalysisBase.BoundedVariation.div", "AnalysisBase.BoundedVariation.UnitField", "AnalysisBase.BoundedVariation.UnitField.mk", "AnalysisBase.BoundedVariation.UnitField.val", "AnalysisBase.BoundedVariation.UnitField.noConfusionType", "AnalysisBase.BoundedVariation.UnitField.ctorIdx", "AnalysisBase.BoundedVariation.UnitField.mk.inj", "AnalysisBase.BoundedVariation.UnitField.mk.injEq", "AnalysisBase.BoundedVariation.UnitField.mk.sizeOf_spec", "AnalysisBase.BoundedVariation.UnitField.casesOn", "AnalysisBase.BoundedVariation.UnitField.rec"]
task: ""
sources: ["evansgariepy2015"]
authored_by: ["codex"]
---

## Statement

Let $d\in\mathbb N$, let $E=\mathbb R^d$ with its Euclidean norm and Lebesgue measure, and let $\Omega\subseteq E$ be open. A unit test field is a globally defined $C^1$ function $\varphi:E\to E$ with compact topological support contained in $\Omega$ and $|\varphi(x)|_2\leq1$ for every $x$. Write
$$
\partial_i f(x)=Df(x)e_i,\qquad
\operatorname{div}\varphi(x)=\sum_{i=1}^d\partial_i\varphi_i(x).
$$
For any function $u:E\to\mathbb R$, its variational supremum is
$$
V_\Omega(u)=\sup_{\varphi}\max\left\{\int_\Omega u\,\operatorname{div}\varphi\,dx,0\right\}
\quad\in[0,\infty].
$$
A function $u$ belongs to $BV(\Omega)$ when $u\in L^1(\Omega)$ and $V_\Omega(u)<\infty$.

## Why it matters

This is the isotropic BV class needed when weak derivatives are finite measures rather than functions. It provides a common Euclidean foundation for later nonperiodic and space-time results without introducing an anisotropic subclass here.

## Behaviour

The additional constructor and projection declarations listed with this note are generated machinery for the bundled tests; they make no separate mathematical claims.

`AnalysisBase.BoundedVariation.Examples` proves `variation_zero`, `memBV_zero`, `variation_const`, and `memBV_const`. Thus zero is BV on every set, and every constant is BV on every bounded set, with variation zero. In particular, `memBV_one_ball` proves that the nonzero constant one belongs to BV on the open unit ball, so the definition admits nonzero functions on a nonempty bounded open set.

The definitions also elaborate for arbitrary sets and for dimension zero; openness is supplied by the mathematical statements that use them, rather than stored in `MemBV`. In dimension zero the divergence is an empty sum, hence zero. The BV predicate still requires integrability.

## Fidelity

Evans–Gariepy, revised edition (2015), Definition 5.1(i), printed p. 194, gives exactly the $L^1$ and finite divergence-supremum conditions with $C_c^1(\Omega;\mathbb R^d)$ tests. The chapter's open-set convention is stated on printed p. 193. These are PDF pages 210 and 209 of the project's copy; the 1992 edition's p. 166 is not the page number used here.

The formal tests are ambient $C^1$ functions with compact support contained in $\Omega$. For open $\Omega$, this expresses the usual $C_c^1(\Omega)$ convention by zero extension. Smooth $C^\infty$ tests are not substituted, and no density equivalence is assumed. The genuine differentiability requirement prevents Lean's default-zero `fderiv` at a nondifferentiable point from supplying spurious derivatives.

The ambient and test-field norms are Euclidean. The bound is isotropic, not a sum of coordinate bounds. `ENNReal.ofReal` truncates each real pairing below at zero before taking the extended nonnegative supremum. This does not change the book's supremum: zero is admissible, and negation preserves the test class. The variation definition by itself accepts any function, and Lean's integral is zero for a nonintegrable integrand. Its intended BV use includes the explicit $L^1$ condition; bounded derivatives with compact support then make the test products genuinely integrable. No integrability conclusion is inferred merely from a displayed integral value.

Functions are ambient representatives, with no quotient by almost-everywhere equality, consistent with the book's explicit convention on p. 194. Values outside $\Omega$ are ignored by the restricted measure. The implementation does not assert the representation theorem identifying this supremum with the mass of a derivative measure; that is later work.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.BoundedVariation.MemBV`, in `AnalysisBase.Spec.BoundedVariation.Basic`

```lean
AnalysisBase.BoundedVariation.MemBV {d : ℕ} (Ω : Set (AnalysisBase.BoundedVariation.E d))
  (u : AnalysisBase.BoundedVariation.E d → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
