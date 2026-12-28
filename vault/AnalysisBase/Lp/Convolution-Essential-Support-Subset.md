---
type: "theorem"
title: "Essential Support of a Convolution"
summary: "For f ∈ L¹(ℝᵈ) and g ∈ Lᵖ(ℝᵈ) (1 ≤ p ≤ ∞), the essential support of f ⋆ g is contained in the closure of the sum of the essential supports of f and g."
tags: ["lp-spaces", "convolution", "essential-support"]
aliases: ["Convolution-Essential-Support-Subset", "Brezis Proposition 4.18"]
lean: ["AnalysisBase.Lp.essential_support_convolution_subset"]
challenge: "Challenges.AnalysisBase.Lp.ConvolutionSupport"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $p \in [1, \infty]$, and let $f \in L^1(\mathbb{R}^d)$ and $g \in L^p(\mathbb{R}^d)$ be real-valued functions. Writing $\operatorname{supp}_{\mathrm{ess}} u$ for the essential support of $u$ (the measure support of Lebesgue measure restricted to $\{x \in \mathbb{R}^d \mid u(x) \ne 0\}$), we have

$$\operatorname{supp}_{\mathrm{ess}}(f \star g) \subseteq \overline{\operatorname{supp}_{\mathrm{ess}} f + \operatorname{supp}_{\mathrm{ess}} g}.$$

## Why it matters

Controlling the support of convolutions is essential when mollifying functions with compact support or localizing PDE solutions without losing support constraints.

## Proof idea

Let $S_f$ and $S_g$ be the essential supports of $f$ and $g$. By `essential_support`, $f(y) = 0$ for almost every $y \notin S_f$ and $g(x - y) = 0$ for almost every $y$ with $x - y \notin S_g$. If $x \notin S_f + S_g$, then for every $y \in \mathbb{R}^d$ either $y \notin S_f$ or $x - y \notin S_g$, so $f(y) g(x - y) = 0$ for almost every $y$ and hence $(f \star g)(x) = 0$. Thus the pointwise support of $f \star g$ is contained in $S_f + S_g$, and taking the measure support yields inclusion in $\overline{S_f + S_g}$.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 4, Section 4.4, Proposition 4.18, printed p. 106.
- **Differences:** Exact match on `EuclideanSpace ℝ (Fin d)` using Mathlib's `(volume.restrict (Function.support u)).support` for the essential support.
- **Vacuity check:** Although the proof of the inclusion uses only the a.e. vanishing outside $S_f$ and $S_g$, the hypotheses `1 ≤ p`, `Integrable f volume`, and `MemLp g p volume` are retained (matching Brezis) so that the convolution `f ⋆ g` is guaranteed to converge a.e. and lie in $L^p(\mathbb{R}^d)$ by Young's inequality.

## References

- [@brezisFunctionalAnalysisSobolev2010, Proposition 4.18, p. 106] exact: Brezis's $\operatorname{supp}$ of a function in $L^p$ is defined in Proposition 4.17 (p. 105) as the essential support, which is what ours is, written with Mathlib's measure support of Lebesgue measure restricted to $\{u \ne 0\}$; the closure of $\operatorname{supp} f + \operatorname{supp} g$ is printed there as here. Anchor: "Proposition 4.18".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ConvolutionSupport`

**Lean:** `AnalysisBase.Lp.essential_support_convolution_subset`, in `AnalysisBase.Lp.ConvolutionSupport`

```lean
AnalysisBase.Lp.essential_support_convolution_subset {d : ℕ} {p : ENNReal} (_hp : 1 ≤ p)
  {f g : EuclideanSpace ℝ (Fin d) → ℝ} (_hf : MeasureTheory.Integrable f MeasureTheory.volume)
  (_hg : MeasureTheory.MemLp g p MeasureTheory.volume) :
  (MeasureTheory.volume.restrict
        (Function.support
          (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ)
            MeasureTheory.volume))).support ⊆
    closure
      ((MeasureTheory.volume.restrict (Function.support f)).support +
        (MeasureTheory.volume.restrict (Function.support g)).support)
```

**Proof record:** [[Convolution-Essential-Support-Subset.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
