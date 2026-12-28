---
type: "theorem"
title: "Existence of the Essential Supremum of a Family of Measurable Functions"
summary: "On a σ-finite measure space, every family of measurable extended real-valued functions admits a measurable essential supremum."
tags: ["measure-theory", "essential-supremum", "measurable-functions"]
aliases: ["Essential-Supremum-Family-Exists", "Bogachev Theorem 4.7.1"]
lean: ["AnalysisBase.Lp.exists_essential_supremum_ereal"]
challenge: "Challenges.AnalysisBase.Lp.EssentialEnvelope"
sources: ["Bog07", "gomesExistenceStructureFirstOrder2026"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a $\sigma$-finite measure space and let $(f_i)_{i \in \iota}$ be an arbitrary family of measurable functions $f_i : \alpha \to [-\infty, \infty]$. Then there exists a measurable function $g : \alpha \to [-\infty, \infty]$ such that:

1. $f_i \le g$ $\mu$-almost everywhere for every $i \in \iota$;
2. for every function $h : \alpha \to [-\infty, \infty]$ satisfying $f_i \le h$ $\mu$-almost everywhere for every $i \in \iota$, we have $g \le h$ $\mu$-almost everywhere.

## Why it matters

Pointwise suprema of uncountable families of measurable functions need not be measurable; the essential supremum provides a canonical measurable least upper bound in the almost-everywhere order, used in envelope constructions for Hamilton–Jacobi equations and mean field games.

## Proof idea

For each rational $q \in \mathbb{Q}$, apply the $\sigma$-finite countable exhaustion lemma (`Measure.exists_ae_subset_biUnion_countable`) to the family of superlevel sets $\{x \mid q < f_i(x)\}$ to extract a countable index set $J_q \subseteq \iota$ whose union covers every $\{q < f_i\}$ almost everywhere. Letting $K = \bigcup_{q \in \mathbb{Q}} J_q$, the countable pointwise supremum $g(x) = \sup_{j \in K} f_j(x)$ is measurable, dominates every $f_i$ almost everywhere by density of $\mathbb{Q}$ in $[-\infty, \infty]$, and is bounded above almost everywhere by any common a.e. upper bound $h$.

## Fidelity

- **Source:** V. I. Bogachev, *Measure Theory*, Vol. I (Springer, 2007), §4.7(i), Theorem 4.7.1, printed p. 277; cited in D. Gomes and M. Üçer (2026), Lemma `lub-lemma`.
- **Differences:** A disclosed generalization. Bogachev states the theorem for real-valued µ-measurable functions on a σ-finite space: a family with a measurable upper bound $h$ has a supremum in the a.e. order, realized by an at most countable subfamily $\{f_n\}$ with $f \le \sup_n f_n \le h$. Here the values are extended reals (`EReal`), so no upper bound is assumed (an unbounded family has a supremum taking the value $+\infty$), and the least-upper-bound property holds against every $h : \alpha \to [-\infty,\infty]$, measurable or not.
- **Vacuity check:** Handles empty index types cleanly (giving $g \equiv -\infty$) as well as unbounded families; no degenerate conventions occur.

## References

- [@Bog07, Vol. I, Theorem 4.7.1, p. 277] variant: Bogachev states real-valued $\mu$-measurable functions with a $\mu$-measurable upper bound $h$ and also gives an at most countable subfamily realizing the supremum; this note drops the bound (extended-real values, supremum possibly $+\infty$), makes the supremum least against every a.e. upper bound, measurable or not, and does not assert the countable subfamily. Anchor: "at most countable set".
- [@gomesExistenceStructureFirstOrder2026, Lemma 2.17, p. 21] variant: the paper's lemma gives the countable subfamily and an a.e. upper bound $f^*$ for Lebesgue measurable functions on a domain; ours keeps only the existence of a measurable a.e. supremum, with extended-real values, on any $\sigma$-finite measure space, adds the least-upper-bound property, and allows an empty family. Anchor: "Our statement of this classic result".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.EssentialEnvelope`

**Lean:** `AnalysisBase.Lp.exists_essential_supremum_ereal`, in `AnalysisBase.Lp.EssentialEnvelope`

```lean
AnalysisBase.Lp.exists_essential_supremum_ereal.{u_1, u_2} {α : Type u_1} {ι : Type u_2}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
  {f : ι → α → EReal} (hf : ∀ (i : ι), Measurable (f i)) :
  ∃ g,
    Measurable g ∧
      (∀ (i : ι), f i ≤ᵐ[μ] g) ∧ ∀ (h : α → EReal), (∀ (i : ι), f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h
```

**Proof record:** [[Essential-Supremum-Family-Exists.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
