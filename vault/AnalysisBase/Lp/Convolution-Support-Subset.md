---
type: "theorem"
title: "Pointwise support of a convolution"
summary: "The pointwise and topological supports of the convolution integral $f \\star g$ lie in the sum of the supports of $f$ and $g$, and compact support is preserved."
tags: ["analysis", "lp-spaces", "convolution", "mollification", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.convolution_support_subset"]
challenge: "Challenges.AnalysisBase.Lp.Mollification"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $1 \le p \le \infty$, let $f \in L^1(\mathbb{R}^d)$, and let $g \in L^p(\mathbb{R}^d)$, as functions rather than classes. Write $f \star g$ for the function
$$
(f \star g)(x) = \int_{\mathbb{R}^d} f(y)\, g(x - y)\, dy
$$
at every $x$ where $y \mapsto f(y) g(x-y)$ is integrable, and $(f \star g)(x) = 0$ at every other $x$. Write $\operatorname{support}$ for the set where a function is nonzero, and $\operatorname{tsupport}$ for its closure. Then:

1. $\operatorname{support}(f \star g) \subseteq \operatorname{support}(f) + \operatorname{support}(g)$;
2. $\operatorname{tsupport}(f \star g) \subseteq \overline{\operatorname{tsupport}(f) + \operatorname{tsupport}(g)}$;
3. if $f$ has compact support, then $\operatorname{tsupport}(f \star g) \subseteq \operatorname{tsupport}(f) + \operatorname{tsupport}(g)$;
4. if both $f$ and $g$ have compact support, then $f \star g$ has compact support.

## Why it matters

Mollifying a compactly supported function keeps it compactly supported, inside a slightly enlarged neighbourhood. The library's mollification proofs use this pointwise form, since they work with the convolution function itself.

## Proof idea

If $x \notin \operatorname{support}(f) + \operatorname{support}(g)$, then for every $y$ either $f(y) = 0$ or $g(x-y) = 0$, so the integrand vanishes identically and $(f \star g)(x) = 0$. This is Mathlib's `support_convolution_subset`. Taking closures gives (2). When $f$ has compact support, $\operatorname{tsupport}(f) + \operatorname{tsupport}(g)$ is already closed, the sum of a compact set and a closed set, which gives (3). For (4), the sum of two compact sets is compact (`HasCompactSupport.convolution`).

## Fidelity

No source prints this result; it is a project lemma. Brezis (2011), Proposition 4.18, printed p. 106, is the corresponding statement for $L^p$ classes, with essential supports, and that is the note [[Convolution-Essential-Support-Subset]]. This note is the pointwise version that Mathlib's convolution supports, and it is not Proposition 4.18: an earlier version of the note said it was.

- **Pointwise supports.** $\operatorname{support}$ and $\operatorname{tsupport}$ depend on the function, not on its almost-everywhere class. Changing $f$ on a null set can enlarge them, so the statement is about the given representatives.
- **The value where the integral diverges.** Lean's `MeasureTheory.convolution` is a Bochner integral, which is $0$ where the integrand isn't integrable, and the Statement says so. Part (1) holds with that convention, and would hold under any convention giving $0$ there. For $f \in L^1$ and $g \in L^p$ the integral converges almost everywhere.
- **Unused hypotheses.** The Lean keeps `_hp : 1 ≤ p`, `_hf : Integrable f volume` and `_hg : MemLp g p volume`, which the proof doesn't use. They restrict the statement and don't change what it says on functions that satisfy them.
- **Lean docstring.** The module docstring of `AnalysisBase.Lp.Mollification` still cites Proposition 4.18 for this lemma, and should be corrected when that file next changes.

Vacuity check: any compactly supported continuous $f$ and $g$ satisfy all hypotheses, and then all four parts are informative.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Mollification`

**Lean:** `AnalysisBase.Lp.convolution_support_subset`, in `AnalysisBase.Lp.Mollification`

```lean
AnalysisBase.Lp.convolution_support_subset {d : ℕ} {p : ENNReal} (_hp : 1 ≤ p)
  {f g : EuclideanSpace ℝ (Fin d) → ℝ} (_hf : MeasureTheory.Integrable f MeasureTheory.volume)
  (_hg : MeasureTheory.MemLp g p MeasureTheory.volume) :
  Function.support
        (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) ⊆
      Function.support f + Function.support g ∧
    tsupport (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) ⊆
        closure (tsupport f + tsupport g) ∧
      (HasCompactSupport f →
          tsupport
              (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) ⊆
            tsupport f + tsupport g) ∧
        (HasCompactSupport f →
          HasCompactSupport g →
            HasCompactSupport
              (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume))
```

**Proof record:** [[Convolution-Support-Subset.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
