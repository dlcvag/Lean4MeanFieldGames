---
type: "theorem"
title: "Sobolev inequality for BV functions"
summary: "The critical Lebesgue norm of a globally integrable BV function is bounded by its total variation."
tags: ["analysis", "bounded-variation", "sobolev-inequalities"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_sobolev_inequality"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SobolevInequalities"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$ with $d\ge2$, let $E=\mathbb R^d$ have its Euclidean norm and
Lebesgue measure $\mathcal L^d$, and set $p=d/(d-1)$. Use the BV class and variational
supremum $V_\Omega(f)$ of [[Bounded-Variation]]. There is a real constant $C_1>0$,
depending only on $d$, such that every function $f:E\to\mathbb R$ with
$f\in BV(E)$, meaning $f\in L^1(E)$ and $V_E(f)<\infty$, satisfies
$$
\Vert f\Vert_{L^p(E)}\le C_1 V_E(f).
$$
The norm is taken with respect to Lebesgue measure, without normalization.

## Why it matters

This gives the critical integrability gain from an integrable function and a finite
measure-valued gradient. It is the global BV counterpart of the first-order Sobolev
inequality, useful in compactness arguments and estimates for weak PDE solutions.

## Proof idea

Mollify the function with nonnegative smooth kernels of integral one. The smooth
Sobolev inequality bounds the critical norm of each mollification by its integrated
gradient norm. Divergence tests bound that gradient integral by the mollification's
variation, and convolution does not increase variation. Almost-everywhere convergence
of the mollifications and lower semicontinuity of the extended Lebesgue norm give the
claim. The smooth inequality for integrable functions follows from Mathlib's compactly
supported version by cutoffs.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §5.6.1, Theorem 5.10(i), printed p. 216 (PDF p. 232), states this inequality for
$f\in BV(\mathbb R^d)$. The source writes the right-hand side as the total
variation measure $\Vert Df\Vert(\mathbb R^d)$. Lean uses the divergence-test supremum
$V_E(f)$ from [[Bounded-Variation]], the source's defining variation; no derivative
measure is an argument of this declaration. The setting, exponent, global integrability
hypothesis, and dependence of the constant agree with the source. Neither statement
specifies an optimal constant. Lean explicitly requires the constant to be positive;
the source's constant can be enlarged to make it positive. The source does not repeat
$d\ge2$ in Theorem 5.10: it is the dimension range of the supporting
Gagliardo–Nirenberg–Sobolev inequality, Theorem 4.8 on printed p. 162, at exponent one.
Lean states that range explicitly.

Lean represents $E$ by `EuclideanSpace ℝ (Fin d)` and uses ambient real-valued functions,
not equivalence classes. Its `MemBV` includes both integrability and finite variation.
The norm and variation take values in $[0,\infty]$, and the positive real constant is
embedded by `ENNReal.ofReal`. The finite variation hypothesis makes the right-hand
side finite. Since $d\ge2$, subtraction and division in the formal exponent yield the
usual finite exponent $d/(d-1)$, without a zero denominator. Integrability makes the
compactly supported divergence pairings genuine integrals. These representation
choices introduce no additional mathematical hypothesis or restriction.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SobolevInequalities`

**Lean:** `AnalysisBase.BoundedVariation.bv_sobolev_inequality`, in `AnalysisBase.BoundedVariation.SobolevInequalities`

```lean
AnalysisBase.BoundedVariation.bv_sobolev_inequality {d : ℕ} (hd : 2 ≤ d) :
  ∃ C₁,
    0 < C₁ ∧
      ∀ (f : AnalysisBase.BoundedVariation.E d → ℝ),
        AnalysisBase.BoundedVariation.MemBV Set.univ f →
          MeasureTheory.eLpNorm f (↑d / (↑d - 1)) MeasureTheory.volume ≤
            ENNReal.ofReal C₁ * AnalysisBase.BoundedVariation.variation Set.univ f
```

**Proof record:** [[BV-Sobolev-Inequality.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
