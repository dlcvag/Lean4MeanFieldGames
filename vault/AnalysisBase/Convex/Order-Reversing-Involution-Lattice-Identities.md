---
type: "theorem"
title: "An order-reversing involution exchanges suprema and envelopes of infima"
summary: "For an order-reversing involution T of Cvx(R^n) and a family in Cvx(R^n), T of the convex envelope of the infimum is the supremum of the images, and the envelope of the infimum of the images is T of the supremum."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.orderReversingInvolution_convexEnvelopeInf", "AnalysisBase.Convex.orderReversingInvolution_iSup"]
challenge: "Challenges.AnalysisBase.Convex.LegendreCharacterization"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $T$ be an [[Order-Reversing-Involution]] of $\mathrm{Cvx}(\mathbb{R}^n)$ ([[Legendre-Characterization-Class]]) and let $\{f_\alpha\}_{\alpha \in \mathcal{A}}$ be any family in $\mathrm{Cvx}(\mathbb{R}^n)$. Then, with $\check\inf$ the [[Convex-Envelope-Of-Infimum]],
$$
T\bigl(\check{\inf_\alpha}\, f_\alpha\bigr) = \sup_\alpha T(f_\alpha) \qquad \text{and} \qquad \check{\inf_\alpha}\, T(f_\alpha) = T\bigl(\sup_\alpha f_\alpha\bigr),
$$
where the suprema are pointwise.

## Why it matters

It reduces the study of $T$ to its action on the delta-type functions, since every member of the class is the envelope of an infimum of them; it is the first step of the proof of [[Legendre-Transform-Characterization]].

## Proof idea

Each $f_\alpha$ lies above the envelope, so $T$ of the envelope lies above every $T(f_\alpha)$. Conversely the supremum of the $T(f_\alpha)$ is in the class, so it is $Tg$ for $g = T(\sup_\alpha T f_\alpha)$; then $g \le f_\alpha$ for every $\alpha$, so $g$ lies below the envelope, and applying $T$ reverses this. The second identity is the first applied to the family $T(f_\alpha)$.

## Fidelity

Tran (2021), Lemma C.2, `appendix-L-characterization.tex`, lines 61–68, proof lines 71–86 (the book proves the first identity and says the second is analogous; the Lean proves both).

Differences: the class is the corrected one of [[Legendre-Characterization-Class]] (misprint 34, finding `TRAN-APP-C-CVX-CLASS`); the envelope is the lower semicontinuous convex one, taken within the class. The index type $\mathcal{A}$ is any type, possibly empty: then the supremum is the constant $-\infty$ and the envelope the constant $+\infty$, and the identities say $T(+\infty) = -\infty$ and $+\infty = T(-\infty)$, which hold.

Vacuity check: the hypotheses are satisfiable, with $T$ the Legendre transform and any family of affine functions. The envelope and suprema are in the complete lattice $[-\infty, +\infty]$, and no derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LegendreCharacterization`

**Lean:** `AnalysisBase.Convex.orderReversingInvolution_convexEnvelopeInf`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic`

```lean
AnalysisBase.Convex.orderReversingInvolution_convexEnvelopeInf.{u_1} {n : ℕ} {ι : Type u_1}
  {T : (EuclideanSpace ℝ (Fin n) → EReal) → EuclideanSpace ℝ (Fin n) → EReal}
  (hT : AnalysisBase.Convex.IsOrderReversingInvolution T) {f : ι → EuclideanSpace ℝ (Fin n) → EReal}
  (hf : ∀ (α : ι), f α ∈ AnalysisBase.Convex.CvxClass n) :
  T (AnalysisBase.Convex.convexEnvelopeInf f) = fun x => ⨆ α, T (f α) x
```

**Proof record:** [[Order-Reversing-Involution-Lattice-Identities.proof]]

## Lean dependencies

- [[Convex-Envelope-Of-Infimum]]
- [[Legendre-Characterization-Class]]
- [[Order-Reversing-Involution]]
<!-- generated:end -->
