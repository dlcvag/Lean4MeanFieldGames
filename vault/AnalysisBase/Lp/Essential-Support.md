---
type: "theorem"
title: "Existence and Characterization of the Essential Support"
summary: "Every function on ℝᵈ vanishes almost everywhere on the union of all open sets where it vanishes a.e., and the complement of that union is the closed measure support of volume restricted to its support."
tags: ["lp-spaces", "measure-theory", "essential-support"]
aliases: ["Essential-Support", "Brezis Proposition 4.17"]
lean: ["AnalysisBase.Lp.essential_support"]
challenge: "Challenges.AnalysisBase.Lp.ConvolutionSupport"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a type with a zero element $0$, and let $f : \mathbb{R}^d \to E$ be any function. Let

$$\omega = \bigcup \bigl\{ U \subseteq \mathbb{R}^d \;\big|\; U \text{ is open and } f = 0 \text{ almost everywhere on } U \bigr\}$$

be the union of all open subsets of $\mathbb{R}^d$ on which $f$ vanishes almost everywhere with respect to Lebesgue measure. Then:

1. $f = 0$ almost everywhere on $\omega$;
2. the complement $\omega^c$ coincides with the measure support of Lebesgue measure restricted to $\{x \in \mathbb{R}^d \mid f(x) \ne 0\}$;
3. this essential support is closed in $\mathbb{R}^d$;
4. $f = 0$ almost everywhere on the complement of this essential support.

## Why it matters

Because elements of $L^p(\mathbb{R}^d)$ are defined only up to null sets, the pointwise support is not well-defined on $L^p$ classes; the essential support provides the canonical closed support invariant under almost-everywhere modification.

## Proof idea

For any open set $U \subseteq \mathbb{R}^d$, the restricted measure $\nu = \mathrm{volume}\vert_{\{f \ne 0\}}$ satisfies $\nu(U) = 0$ if and only if $f = 0$ almost everywhere on $U$ (without any measurability hypothesis on $f$). Because $\mathbb{R}^d$ is second-countable, the union $\omega$ of all $\nu$-null open sets is itself $\nu$-null and equals $(\operatorname{supp}\nu)^c$, whence $\operatorname{supp}\nu = \omega^c$ is closed and $f = 0$ almost everywhere on its complement.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 4, Section 4.4, Proposition 4.17, printed p. 105.
- **Differences:** Brezis states Proposition 4.17 for any function $f : \mathbb{R}^N \to \mathbb{R}$, with no measurability assumed, on all of $\mathbb{R}^N$; the Lean theorem has the same domain and no measurability hypothesis, and generalizes only the target to any type `E` with `[Zero E]`. Brezis defines the support as the complement $\omega^c$; the Lean also identifies it with Mathlib's measure support, a characterization the book does not print. It identifies the essential support with Mathlib's `(volume.restrict (Function.support f)).support`.
- **Vacuity check:** No hypotheses on $f$ are needed beyond `[Zero E]`, and the four conjuncts jointly characterize the essential support without vacuity.

## References

- [@brezisFunctionalAnalysisSobolev2010, Proposition 4.17, p. 105] generalized: the book takes $f : \mathbb{R}^N \to \mathbb{R}$ any function and shows $f = 0$ a.e. on $\omega$, with the support defined as $\omega^c$; ours allows values in any type with a zero and also identifies $\omega^c$ with Mathlib's measure support and states that it is closed and that $f$ vanishes a.e. off it. Anchor: "deﬁnition of the support".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ConvolutionSupport`

**Lean:** `AnalysisBase.Lp.essential_support`, in `AnalysisBase.Lp.ConvolutionSupport`

```lean
AnalysisBase.Lp.essential_support.{u_1} {d : ℕ} {E : Type u_1} [Zero E]
  (f : EuclideanSpace ℝ (Fin d) → E) :
  f =ᵐ[MeasureTheory.volume.restrict (⋃₀ {U | IsOpen U ∧ f =ᵐ[MeasureTheory.volume.restrict U] 0})]
      0 ∧
    (MeasureTheory.volume.restrict (Function.support f)).support =
        (⋃₀ {U | IsOpen U ∧ f =ᵐ[MeasureTheory.volume.restrict U] 0})ᶜ ∧
      IsClosed (MeasureTheory.volume.restrict (Function.support f)).support ∧
        f =ᵐ[MeasureTheory.volume.restrict
            (MeasureTheory.volume.restrict (Function.support f)).supportᶜ]
          0
```

**Proof record:** [[Essential-Support.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
