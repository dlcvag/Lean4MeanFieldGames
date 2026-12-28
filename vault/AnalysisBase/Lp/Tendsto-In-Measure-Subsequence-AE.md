---
type: "theorem"
title: "Convergence in measure and almost everywhere convergent subsequences"
summary: "On a finite measure space, convergence in measure has an almost everywhere convergent subsequence, and almost everywhere convergence implies convergence in measure."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.tendstoInMeasure_subsequence_ae"]
challenge: "Challenges.AnalysisBase.Lp.Vitali"
sources: ["Bog07", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(X,\mathcal{A},\mu)$ be a finite measure space. Let $f_n:X\to\mathbb{R}$ be
almost everywhere strongly measurable for each $n\in\mathbb{N}$, meaning that
each $f_n$ agrees $\mu$-almost everywhere with a strongly measurable function,
and let $g:X\to\mathbb{R}$ be any function. Convergence in measure to $g$ means
that for every real $\eta>0$,
$$
\mu\bigl(\{x\in X:\eta\le |f_n(x)-g(x)|\}\bigr)\longrightarrow 0.
$$
For a set that is not measurable, $\mu$ in this formula denotes its outer measure.
Then both of the following assertions hold.

If $f_n\to g$ in measure, there is a strictly increasing map $k\mapsto n_k$
from $\mathbb{N}$ to $\mathbb{N}$ such that $f_{n_k}(x)\to g(x)$ for
$\mu$-almost every $x$.

If $f_n(x)\to g(x)$ for $\mu$-almost every $x$, then $f_n\to g$ in measure.

## Why it matters

Convergence in measure can be converted into pointwise convergence along a
subsequence, which is useful when identifying limits of nonlinear expressions.
The converse allows almost everywhere convergence on finite domains to feed into
[[Vitali-Convergence-Theorem]].

## Proof idea

From convergence in measure, choose strictly increasing indices so that the
exceptional set at error threshold $2^{-k}$ has measure at most $2^{-k}$.
The sum of these measures is finite, so almost every point belongs to only
finitely many exceptional sets, and the subsequence converges there.
For the converse, use measurable representatives and continuity of finite
measure on the decreasing unions of the error sets.
The Lean proof combines Mathlib's `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`
and `MeasureTheory.tendstoInMeasure_of_tendsto_ae`.

## Fidelity

Bogachev (2007), Vol. I, Theorem 2.2.3, printed p. 111, supplies the
almost-everywhere-to-measure implication; Theorem 2.2.5(i), printed p. 112
(proof continuing on p. 113), supplies the subsequence implication. The
proposal and proof docstring incorrectly locate these theorems on pp. 113–114.
Brezis (2011), Exercise 4.14(1), printed p. 122, supports only the
almost-everywhere-to-measure implication. Bogachev's Theorem 2.2.5(ii), concerning
sequences that are Cauchy in measure, is not included here.

The Lean declaration combines the two implications under a shared
finite-nonnegative-measure hypothesis. It does not assert that the existence
of one almost everywhere convergent subsequence implies convergence in measure
of the full sequence. It assumes almost everywhere strong measurability of the
$f_n$, allowing null-set modifications of measurable representatives, and
imposes no separate measurability assumption on $g$. Brezis uses measurable
$f_n$; Bogachev's convention is measurability for the completed measure and
permits functions undefined or infinite on null sets. Lean's functions are
everywhere real-valued. Bogachev includes measurability of the limit in his
definition of convergence in measure; here the needed almost everywhere
measurability follows from the hypotheses rather than being separately assumed.

Mathlib evaluates the measure of an arbitrary set by its induced outer measure,
so the displayed formula also applies to representatives on an incomplete measure
space. Its non-strict error threshold gives the usual notion of convergence in
measure, since all positive thresholds are tested. No project-specific definitions
occur.

## References

- [@Bog07, Vol. I, Theorem 2.2.3, p. 111] generalized: for the implication from almost everywhere convergence to convergence in measure. Bogachev takes a finite measure and $\mu$-measurable $f_n$ and limit $f$; ours takes almost everywhere strongly measurable real $f_n$ and any function $g$ as limit (its measurability follows), with the measure of a non-measurable set read as outer measure. Anchor: "then it converges to f in measure".
- [@Bog07, Vol. I, Theorem 2.2.5(i), p. 112] generalized: for the implication from convergence in measure to an almost everywhere convergent subsequence, with the same differences in measurability. Bogachev puts the proof on pp. 112-113 and does not state the two implications as one theorem; ours is their conjunction. Anchor: "gives a partial converse".
- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.14, part 1, p. 122] variant: only the implication from almost everywhere convergence to convergence in measure, for measurable $f_n$ on a set of finite measure with $f$ finite almost everywhere, and with the strict inequality $|f_n - f| > \alpha$. Ours also gives the subsequence implication, which Brezis does not state. Anchor: "Let α > 0 be fixed".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Vitali`

**Lean:** `AnalysisBase.Lp.tendstoInMeasure_subsequence_ae`, in `AnalysisBase.Lp.Vitali`

```lean
AnalysisBase.Lp.tendstoInMeasure_subsequence_ae.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
  (hf : ∀ (n : ℕ), MeasureTheory.AEStronglyMeasurable (f n) μ) :
  (MeasureTheory.TendstoInMeasure μ f Filter.atTop g →
      ∃ ns,
        StrictMono ns ∧
          ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun i => f (ns i) x) Filter.atTop (nhds (g x))) ∧
    ((∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) →
      MeasureTheory.TendstoInMeasure μ f Filter.atTop g)
```

**Proof record:** [[Tendsto-In-Measure-Subsequence-AE.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
