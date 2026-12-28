---
type: "theorem"
title: "The refined product bound in $C^{0,\\alpha}$"
summary: "For a continuous bilinear map B and α-Hölder functions a and h, ‖B(a, h)‖_{0,α} ≤ ‖B‖(‖a‖_∞‖h‖_{0,α} + [a]_α‖h‖_∞); in particular ‖a h‖_{0,α} ≤ ‖a‖_∞‖h‖_{0,α} + [a]_α‖h‖_∞ for real-valued a."
tags: ["analysis", "holder-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Holder.norm_holderSpace_compBilinear_refined_le", "AnalysisBase.Holder.norm_holderSpace_smul_refined_le"]
challenge: "Challenges.AnalysisBase.Holder.ProductRefinedBound"
sources: ["GilTru"]
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a metric space, $\alpha \ge 0$, and $G_1, G_2, G_3$ real normed spaces. Norms and
seminorms are those of the [[Holder-Space]] $C^{0,\alpha}$: $\|f\|_{0,\alpha} = \|f\|_\infty +
[f]_\alpha$.

1. If $B : G_1 \times G_2 \to G_3$ is continuous and bilinear, $a \in C^{0,\alpha}(X; G_1)$ and
   $h \in C^{0,\alpha}(X; G_2)$, then the product $B(a, h) : x \mapsto B(a(x), h(x))$ satisfies
   $$\|B(a, h)\|_{0,\alpha} \le \|B\|\bigl(\|a\|_\infty \|h\|_{0,\alpha} + [a]_\alpha
   \|h\|_\infty\bigr).$$
2. In particular, if $a \in C^{0,\alpha}(X; \mathbb{R})$ and $h \in C^{0,\alpha}(X; F)$ for a
   real normed space $F$, then
   $$\|a h\|_{0,\alpha} \le \|a\|_\infty \|h\|_{0,\alpha} + [a]_\alpha \|h\|_\infty.$$

## Why it matters

The plain bound $\|a h\|_{0,\alpha} \le \|a\|_{0,\alpha}\|h\|_{0,\alpha}$ puts the Hölder seminorm
of the coefficient in front of the full norm of $h$. In the perturbation step of the Schauder
estimates with variable coefficients, $a$ is the oscillation of the coefficients on a small
cylinder, whose supremum is small while its seminorm is not; the refined bound puts only
$\|a\|_\infty$ in front of the highest-order norm, so that term can be absorbed, and the seminorm
of $a$ multiplies only the supremum of $h$.

## Proof idea

The supremum of $B(a, h)$ is at most $\|B\|\|a\|_\infty\|h\|_\infty$. For the seminorm, write
$B(a(x), h(x)) - B(a(y), h(y)) = B(a(x), h(x) - h(y)) + B(a(x) - a(y), h(y))$, which gives
$[B(a, h)]_\alpha \le \|B\|(\|a\|_\infty [h]_\alpha + [a]_\alpha \|h\|_\infty)$. Adding the two
bounds gives (1), since $\|h\|_\infty + [h]_\alpha = \|h\|_{0,\alpha}$. Item (2) is (1) with $B$
scalar multiplication, whose norm is at most $1$.

## Fidelity

1. Proposal `docs/proposals/PARABOLIC-SCHAUDER-VARIABLE-COEFFICIENTS.md`, items 1 and 2, proved
   in `AnalysisBase.Holder.ParabolicInterpolation`. The proposal cites Gilbarg and Trudinger,
   Chapter 6, as the model, without a page; no copy of the book is in `literature/`, so the
   citation was not checked. This is a project lemma: the inequality is the standard product rule
   for Hölder seminorms, stated with the norms of the [[Holder-Space]].
2. Generality: $X$ is any metric space, the values lie in real normed spaces, and $\alpha \ge 0$ is
   unrestricted. For $\alpha = 0$ the seminorm is the oscillation, and the bound still holds.
3. The product in (2) is written in Lean as the bilinear product induced by scalar multiplication
   $\mathbb{R} \times F \to F$, which is the pointwise product $a(x) h(x)$.
4. Vacuity check: there are no hypotheses beyond membership in the Hölder spaces. The seminorm
   $[a]_\alpha$ is Mathlib's Hölder norm, which is finite and attained for every element of the
   space, so it is not a junk value; the bound is sharp for constants, where $[a]_\alpha = 0$ and
   both sides equal $|a|\,\|h\|_{0,\alpha}$ in (2).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Holder.ProductRefinedBound`

**Lean:** `AnalysisBase.Holder.norm_holderSpace_compBilinear_refined_le`, in `AnalysisBase.Holder.ParabolicInterpolation`

```lean
AnalysisBase.Holder.norm_holderSpace_compBilinear_refined_le.{u_1, u_2, u_3, u_4} {α : NNReal}
  {X : Type u_1} {G₁ : Type u_2} {G₂ : Type u_3} {G₃ : Type u_4} [MetricSpace X]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃)
  (a : AnalysisBase.Holder.HolderSpace α X G₁) (h : AnalysisBase.Holder.HolderSpace α X G₂) :
  ‖((AnalysisBase.Holder.holderSpace_compBilinear B) a) h‖ ≤
    ‖B‖ *
      (‖AnalysisBase.Holder.holderSpace_toBCF a‖ * ‖h‖ +
        ↑(nnHolderNorm α ⇑↑a.toHolderSubmodule) * ‖AnalysisBase.Holder.holderSpace_toBCF h‖)
```

**Proof record:** [[Holder-Product-Refined-Bound.proof]]

## Lean dependencies

- [[Holder-Space]]
<!-- generated:end -->
