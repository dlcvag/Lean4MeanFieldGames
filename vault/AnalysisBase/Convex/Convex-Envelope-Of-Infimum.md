---
type: "definition"
title: "Lower semicontinuous convex envelope of an infimum"
summary: "The largest member of Cvx(R^n) lying below every member of a family, the pointwise supremum of all such members."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.convexEnvelopeInf"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $\{f_\alpha\}_{\alpha \in \mathcal{A}}$ be a family of functions $\mathbb{R}^n \to [-\infty, +\infty]$. Its **convex envelope of the infimum** is
$$
\check{\inf_\alpha}\, f_\alpha\,(x) = \sup \{ g(x) : g \in \mathrm{Cvx}(\mathbb{R}^n),\ g \le f_\alpha \text{ for every } \alpha \},
$$
with $\mathrm{Cvx}(\mathbb{R}^n)$ as in [[Legendre-Characterization-Class]].

## Why it matters

It is the operation that an order-reversing involution exchanges with the pointwise supremum ([[Order-Reversing-Involution-Lattice-Identities]]).

## Behaviour

The constant $-\infty$ is in the class and below everything, so the supremum is over a nonempty set. When every $f_\alpha$ is in the class, the supremum of the admissible $g$ is itself in the class and below every $f_\alpha$, so it is the largest such member. For one function $f$ in the class, the envelope is $f$. For the empty family it is the constant $+\infty$.

## Fidelity

Tran (2021), Appendix C, `appendix-L-characterization.tex`, line 53, where $\check\inf_\alpha f_\alpha$ is called the convex envelope of $\inf_\alpha f_\alpha$. Moved unchanged into `AnalysisBase.Spec.Convex.LegendreCharacterization` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Difference: the book says "convex envelope"; since the class requires lower semicontinuity, the envelope taken within the class is the lower semicontinuous convex envelope, which is what the book's proofs use (the envelope must be in $\mathrm{Cvx}(\mathbb{R}^n)$ for $T$ to apply to it).

Vacuity check: the supremum is over a nonempty set, as said above, so no junk value arises; the values are in the complete lattice $[-\infty, +\infty]$. No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.convexEnvelopeInf`, in `AnalysisBase.Spec.Convex.LegendreCharacterization`

```lean
AnalysisBase.Convex.convexEnvelopeInf.{u_1} {n : ℕ} {ι : Type u_1}
  (f : ι → EuclideanSpace ℝ (Fin n) → EReal) : EuclideanSpace ℝ (Fin n) → EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
