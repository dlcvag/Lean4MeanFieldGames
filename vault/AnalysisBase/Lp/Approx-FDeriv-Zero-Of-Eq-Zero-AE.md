---
type: "theorem"
title: "Any approximate derivative vanishes almost everywhere on the zero set"
summary: "Without any measurability hypothesis on $f$, for almost every $x \\in \\mathbb{R}^n$ with $f(x) = 0$, every approximate Fréchet derivative of $f$ at $x$ must be $0$."
tags: ["analysis", "measure-theory", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Lp.ae_eq_zero_of_hasApproxFDerivAt"]
challenge: "Challenges.AnalysisBase.Lp.ApproximateDifferentiability"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$ and let $f : \mathbb{R}^n \to \mathbb{R}^m$ be an arbitrary function. Then for $\mathcal{L}^n$-almost every $x \in \mathbb{R}^n$, if $f(x) = 0$ and $L : \mathbb{R}^n \to \mathbb{R}^m$ is an [[Has-Approx-FDeriv-At|approximate Fréchet derivative]] of $f$ at $x$, then $L = 0$.

## Why it matters

Separates the unconditional uniqueness part of `ap Df = 0 a.e. on {f = 0}` from the measurability-dependent existence part, holding for completely arbitrary functions $f : \mathbb{R}^n \to \mathbb{R}^m$.

## Proof idea

By Lebesgue outer density (`Besicovitch.ae_tendsto_measure_inter_div`), $\mathcal{L}^n$-almost every $x \in \{f = 0\}$ has outer density $1$ for $\{f = 0\}$. If $L \neq 0$ were an approximate derivative of $f$ at such $x$, then $L$ would be bounded below on a cone of positive fractional measure in $\overline{B}(x, r)$, where $f(y) = 0$ forces $\Vert f(y) - f(x) - L(y - x) \Vert = \Vert L(y - x) \Vert$, contradicting that the bad set has density $0$.

## Fidelity

Unconditional companion to Evans and Gariepy (2015), Theorem 6.3 (second assertion), printed p. 262, requiring no measurability hypothesis on $f$ or $\{f = 0\}$. The challenge `Challenges.AnalysisBase.Lp.ApproximateDifferentiability` states the target independently.

Vacuity check: satisfied by every function $f : \mathbb{R}^n \to \mathbb{R}^m$ (including non-measurable functions).

## References

- [@evansgariepy2015, Theorem 6.3, p. 262] exact: the second assertion, read where the approximate derivative exists (the book writes `ap Df = 0` a.e. on `{f = 0}`); no measurability of `f` is assumed, and the conclusion is that any approximate derivative at such a point is 0. Anchor: "approximate derivative is unique".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ApproximateDifferentiability`

**Lean:** `AnalysisBase.Lp.ae_eq_zero_of_hasApproxFDerivAt`, in `AnalysisBase.Lp.ApproximateDifferentiability`

```lean
AnalysisBase.Lp.ae_eq_zero_of_hasApproxFDerivAt {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)),
    f x = 0 →
      ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        AnalysisBase.Lp.HasApproxFDerivAt f L x → L = 0
```

**Proof record:** [[Approx-FDeriv-Zero-Of-Eq-Zero-AE.proof]]

## Lean dependencies

- [[Has-Approx-FDeriv-At]]
<!-- generated:end -->
