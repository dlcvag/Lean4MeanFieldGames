---
type: "theorem"
title: "Lower semicontinuity of variation"
summary: "Variation on an open set is lower semicontinuous under local L1 convergence of BV functions to a locally integrable limit."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.variation_lowerSemicontinuous"]
challenge: "Challenges.AnalysisBase.BoundedVariation.VariationDensity"
task: "BV-VARIATION-LOWER-SEMICONTINUITY"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and let $\Omega\subseteq\mathbb R^d$ be open. Let $u_n\in BV(\Omega)$ for every $n$, in the sense of [[Bounded-Variation]], and let $v:\mathbb R^d\to\mathbb R$ be locally integrable on $\Omega$. Suppose that for every compact $K\subseteq\Omega$,
$$
\int_K|u_n-v|\,dx\to0.
$$
Then
$$
V_\Omega(v)\le\liminf_{n\to\infty}V_\Omega(u_n)\quad\text{in }[0,\infty].
$$
No global integrability of $v$ and no finiteness of the lower limit is assumed, and the conclusion does not assert $v\in BV(\Omega)$.

## Why it matters

It is the basic closure property of BV under $L^1$ convergence, used in compactness arguments and in the direct method for functionals with linear growth in the gradient.

## Proof idea

For a fixed unit test field $\varphi$, its divergence is continuous with compact support $K\subseteq\Omega$, so $\int_\Omega u_n\operatorname{div}\varphi\to\int_\Omega v\operatorname{div}\varphi$ by local $L^1$ convergence. Each pairing is bounded by $V_\Omega(u_n)$, so the limit is bounded by the lower limit; take the supremum over $\varphi$.

## Fidelity

Evans–Gariepy, revised edition, §5.2.1, Theorem 5.2, printed p. 199, with convergence in $L^1_{\mathrm{loc}}(\Omega)$ written out over compact subsets rather than through an unapproved wrapper. The limit's local integrability is a hypothesis, since a totalized integral would not establish it. The variation is the test-field supremum of [[Bounded-Variation]]; its identification with a derivative measure is not used. The proof needs neither openness nor $u_n\in BV(\Omega)$, but the source's hypotheses are kept.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.VariationDensity`

**Lean:** `AnalysisBase.BoundedVariation.variation_lowerSemicontinuous`, in `AnalysisBase.BoundedVariation.VariationDensity`

```lean
AnalysisBase.BoundedVariation.variation_lowerSemicontinuous {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (_hΩ : IsOpen Ω)
  {u : ℕ → AnalysisBase.BoundedVariation.E d → ℝ} {v : AnalysisBase.BoundedVariation.E d → ℝ}
  (hu : ∀ (n : ℕ), AnalysisBase.BoundedVariation.MemBV Ω (u n))
  (hv : MeasureTheory.LocallyIntegrableOn v Ω MeasureTheory.volume)
  (hconv :
    ∀ (K : Set (AnalysisBase.BoundedVariation.E d)),
      IsCompact K →
        K ⊆ Ω →
          Filter.Tendsto
            (fun n => MeasureTheory.eLpNorm (u n - v) 1 (MeasureTheory.volume.restrict K))
            Filter.atTop (nhds 0)) :
  AnalysisBase.BoundedVariation.variation Ω v ≤
    Filter.liminf (fun n => AnalysisBase.BoundedVariation.variation Ω (u n)) Filter.atTop
```

**Proof record:** [[BV-Variation-Lower-Semicontinuity.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
