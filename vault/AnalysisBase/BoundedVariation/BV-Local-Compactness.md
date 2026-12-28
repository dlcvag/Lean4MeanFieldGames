---
type: "theorem"
title: "Local compactness of BV functions on an open set"
summary: "A sequence with a global uniform BV bound on an open set has a subsequence converging in L1 on every compact subset to a globally BV limit."
tags: ["analysis", "bounded-variation", "compactness"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_local_compactness"]
challenge: "Challenges.AnalysisBase.BoundedVariation.BoxCompactness"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, including $d=0$, and let $\Omega\subseteq\mathbb R^d$ be open.
Use the Euclidean space, Lebesgue measure, BV class and variation $V_\Omega$ of
[[Bounded-Variation]]. Let $u_k:\mathbb R^d\to\mathbb R$ belong to $BV(\Omega)$ for every
$k\in\mathbb N$, and suppose the global bound
$$
\sup_{k\in\mathbb N}\bigl(\|u_k\|_{L^1(\Omega)}+V_\Omega(u_k)\bigr)<\infty
$$
holds. Then there exist $v:\mathbb R^d\to\mathbb R$ and a strictly increasing map
$\varphi:\mathbb N\to\mathbb N$ such that $v\in BV(\Omega)$, for every compact set
$K\subseteq\Omega$,
$$
\|u_{\varphi(k)}-v\|_{L^1(K)}\longrightarrow0,
$$
and
$$
V_\Omega(v)\leq\liminf_{k\to\infty}V_\Omega(u_{\varphi(k)}).
$$
Here $\|f\|_{L^1(A)}=\int_A|f|\,dx$, and variation takes values in $[0,\infty]$.
The same $v$ and $\varphi$ work for every compact $K$. The open set may be empty or
unbounded and has no boundary-regularity assumption.

## Why it matters

This provides a BV limit when only interior convergence is needed or the domain lacks
boundary regularity. It is also the local step in [[BV-Box-Compactness]].

## Proof idea

Choose a compact exhaustion of $\Omega$ and smooth cutoffs equal to one on its members.
BV translation estimates and the uniform $L^1$ bound give translation equicontinuity for
each cutoff family. Its common compact support controls the tails, so Kolmogorov–Riesz
gives $L^1$ compactness. Compactness of the countable product yields one subsequence for
all cutoffs. The resulting local limits agree almost everywhere on overlaps and can be
assembled into an ambient representative $v$. Monotone convergence along the exhaustion
and the global bound give $v\in L^1(\Omega)$. Lower semicontinuity of variation gives the
displayed inequality and finite variation, hence $v\in BV(\Omega)$.

## Fidelity

This is a localized extension of Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition (2015), §5.2.3, Theorem 5.5, printed p. 203 (PDF p. 219), combined
with §5.2.1, Theorem 5.2, printed p. 199 (PDF p. 215). Theorem 5.5 is stated on a bounded
open set with Lipschitz boundary and concludes convergence in $L^1$ on the whole domain.
Here the domain is any open set, possibly unbounded, and convergence is asserted on every
compact subset. The hypothesis remains a global uniform BV norm bound, and the limit
belongs to global $BV(\Omega)$, not merely to the local BV class. This is not a statement
with only locally uniform bounds, nor does it assert global $L^1(\Omega)$ convergence.

The variation inequality makes the lower semicontinuity step explicit, with the lower
limit along the extracted subsequence. Lean uses the divergence-test supremum of
[[Bounded-Variation]] rather than a derivative measure mass, and expands the BV norm bound
as the sum of the $L^1$ norm and that supremum. No identification with a derivative measure
is part of this conclusion.

Functions are real-valued ambient representatives with unrestricted values outside
$\Omega$. The formal norms are extended nonnegative `eLpNorm` values at exponent one
for restricted Lebesgue measure. BV membership explicitly includes integrability of both
the sequence and the limit; restriction to a compact subset preserves it, so the displayed
integrals cannot use a nonintegrable default value. Dimension zero and the empty open set
are included. The implementation uses cutoffs, translation estimates and Kolmogorov–Riesz
directly, rather than the source's smooth approximation and Sobolev compactness argument.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.BoxCompactness`

**Lean:** `AnalysisBase.BoundedVariation.bv_local_compactness`, in `AnalysisBase.BoundedVariation.BoxCompactness`

```lean
AnalysisBase.BoundedVariation.bv_local_compactness {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : ℕ → AnalysisBase.BoundedVariation.E d → ℝ}
  (hu : ∀ (k : ℕ), AnalysisBase.BoundedVariation.MemBV Ω (u k))
  (hbound :
    ⨆ k,
        MeasureTheory.eLpNorm (u k) 1 (MeasureTheory.volume.restrict Ω) +
          AnalysisBase.BoundedVariation.variation Ω (u k) <
      ⊤) :
  ∃ v φ,
    StrictMono φ ∧
      AnalysisBase.BoundedVariation.MemBV Ω v ∧
        (∀ K ⊆ Ω,
            IsCompact K →
              Filter.Tendsto
                (fun k => MeasureTheory.eLpNorm (u (φ k) - v) 1 (MeasureTheory.volume.restrict K))
                Filter.atTop (nhds 0)) ∧
          AnalysisBase.BoundedVariation.variation Ω v ≤
            Filter.liminf (fun k => AnalysisBase.BoundedVariation.variation Ω (u (φ k)))
              Filter.atTop
```

**Proof record:** [[BV-Local-Compactness.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
