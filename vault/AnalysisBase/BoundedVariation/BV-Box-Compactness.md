---
type: "theorem"
title: "Compactness of BV functions on an open box"
summary: "A uniformly BV-bounded sequence on an open coordinate box has an L1-convergent subsequence with a BV limit and lower semicontinuity of variation."
tags: ["analysis", "bounded-variation", "compactness"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_box_compactness"]
challenge: "Challenges.AnalysisBase.BoundedVariation.BoxCompactness"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, including $d=0$, and let $a,b\in\mathbb R^d$. Set
$$
Q=\{x\in\mathbb R^d:a_i< x_i< b_i\text{ for every }i=1,\ldots,d\}.
$$
Use the Euclidean space, Lebesgue measure, BV class and variation $V_Q$ of
[[Bounded-Variation]]. Let $u_k:\mathbb R^d\to\mathbb R$ belong to $BV(Q)$ for every
$k\in\mathbb N$, and suppose
$$
\sup_{k\in\mathbb N}\bigl(\|u_k\|_{L^1(Q)}+V_Q(u_k)\bigr)<\infty.
$$
Then there exist $v:\mathbb R^d\to\mathbb R$ and a strictly increasing map
$\varphi:\mathbb N\to\mathbb N$ such that $v\in BV(Q)$ and
$$
\|u_{\varphi(k)}-v\|_{L^1(Q)}\longrightarrow0,
\qquad
V_Q(v)\leq\liminf_{k\to\infty}V_Q(u_{\varphi(k)}).
$$
Here $\|f\|_{L^1(Q)}=\int_Q|f|\,dx$, and variation takes values in $[0,\infty]$.
The endpoints are arbitrary: if some $a_i\geq b_i$, then $Q=\varnothing$.

## Why it matters

This gives strong $L^1$ compactness for BV-bounded sequences on boxes, allowing passage to
limits in variational problems with linear growth while retaining finite variation.

## Proof idea

Apply [[BV-Local-Compactness]] to obtain a single subsequence and a BV limit on $Q$.
For a nonempty box, coordinate translation estimates control the integral of a BV function
over $Q$ by a constant times its integral over a compact inner box plus a constant times
the product of the inner margin and its variation. Apply this estimate to
$u_{\varphi(k)}-v$, whose variations are uniformly bounded. Choose the margin small and then
use convergence on the inner box to obtain
convergence on all of $Q$. The local theorem supplies the variation inequality. An empty
box has zero restricted measure, so the convergence conclusion is immediate.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015),
§5.2.3, Theorem 5.5, printed p. 203 (PDF p. 219), proves $L^1$ subsequential compactness on
bounded open sets with Lipschitz boundary. The formal result restricts that geometry to
open coordinate boxes. It additionally includes empty boxes and dimension zero; in
dimension zero the coordinate condition is empty and $Q=\mathbb R^0$. No endpoint-ordering,
positive-dimension or boundary-regularity hypothesis is added to the Lean signature.

The explicit variation inequality combines compactness with §5.2.1, Theorem 5.2, printed
p. 199 (PDF p. 215). Its lower limit is taken along the selected subsequence. Lean uses the
divergence-test supremum from [[Bounded-Variation]] in place of the source's derivative
measure mass, and writes the BV norm bound as the sum of the $L^1$ norm and that supremum.
The compactness statement does not itself identify the supremum with a measure mass.

Functions are ambient real-valued representatives; values outside $Q$ are unrestricted and
all norms use restricted Lebesgue measure. The formal $L^1$ quantity is the extended
nonnegative `eLpNorm` at exponent one. The explicit BV membership supplies integrability
for the sequence and the limit, so these norms and their differences are genuine $L^1$
quantities. The formal proof uses local compactness and box estimates, whereas the source
uses smooth approximation and Sobolev compactness.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.BoxCompactness`

**Lean:** `AnalysisBase.BoundedVariation.bv_box_compactness`, in `AnalysisBase.BoundedVariation.BoxCompactness`

```lean
AnalysisBase.BoundedVariation.bv_box_compactness {d : ℕ} {a b : AnalysisBase.BoundedVariation.E d}
  {u : ℕ → AnalysisBase.BoundedVariation.E d → ℝ}
  (hu :
    ∀ (k : ℕ),
      AnalysisBase.BoundedVariation.MemBV
        {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioo (a.ofLp i) (b.ofLp i)} (u k))
  (hbound :
    ⨆ k,
        MeasureTheory.eLpNorm (u k) 1
            (MeasureTheory.volume.restrict
              {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioo (a.ofLp i) (b.ofLp i)}) +
          AnalysisBase.BoundedVariation.variation
            {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioo (a.ofLp i) (b.ofLp i)} (u k) <
      ⊤) :
  ∃ v φ,
    StrictMono φ ∧
      AnalysisBase.BoundedVariation.MemBV
          {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioo (a.ofLp i) (b.ofLp i)} v ∧
        Filter.Tendsto
            (fun k =>
              MeasureTheory.eLpNorm (u (φ k) - v) 1
                (MeasureTheory.volume.restrict
                  {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioo (a.ofLp i) (b.ofLp i)}))
            Filter.atTop (nhds 0) ∧
          AnalysisBase.BoundedVariation.variation
              {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioo (a.ofLp i) (b.ofLp i)} v ≤
            Filter.liminf
              (fun k =>
                AnalysisBase.BoundedVariation.variation
                  {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioo (a.ofLp i) (b.ofLp i)} (u (φ k)))
              Filter.atTop
```

**Proof record:** [[BV-Box-Compactness.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
