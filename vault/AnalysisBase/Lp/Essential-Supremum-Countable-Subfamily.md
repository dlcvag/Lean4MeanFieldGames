---
type: "theorem"
title: "Countable-Subfamily Realization of the Essential Supremum"
summary: "On a σ-finite measure space, the essential supremum of a nonempty family of measurable EReal-valued functions is realized by the pointwise supremum of a countable subfamily."
tags: ["measure-theory", "essential-supremum", "measurable-functions"]
aliases: ["Essential-Supremum-Countable-Subfamily", "Bogachev Theorem 4.7.1"]
lean: ["AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_ereal"]
challenge: "Challenges.AnalysisBase.Lp.EssentialEnvelope"
sources: ["Bog07", "gomesExistenceStructureFirstOrder2026"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a $\sigma$-finite measure space and let $(f_i)_{i \in \iota}$ be a nonempty family of measurable functions $f_i : \alpha \to [-\infty, \infty]$. Then there exists a sequence of indices $u : \mathbb{N} \to \iota$ such that the pointwise supremum $g(x) = \sup_{n \in \mathbb{N}} f_{u(n)}(x)$ satisfies:

1. $g$ is measurable;
2. $f_i \le g$ $\mu$-almost everywhere for every $i \in \iota$;
3. for every $h : \alpha \to [-\infty, \infty]$ with $f_i \le h$ $\mu$-almost everywhere for all $i \in \iota$, we have $g \le h$ $\mu$-almost everywhere;
4. for every $x \in \alpha$, the finite partial maxima $\sup_{k \le n} f_{u(k)}(x)$ converge to $g(x)$ as $n \to \infty$.

## Why it matters

Realizing the essential supremum by a countable subfamily allows monotone convergence and measurability arguments to pass from an uncountable family of functions to a sequence of finite maxima.

## Proof idea

Starting from the countable index set $K \subseteq \iota$ constructed via rational superlevel sets, adjoin an arbitrary index $i_0 \in \iota$ so that $K' = K \cup \{i_0\}$ is nonempty and countable, and enumerate $K'$ as the range of $u : \mathbb{N} \to \iota$. Then $\sup_n f_{u(n)}$ is measurable, dominates every $f_i$ almost everywhere, is bounded by every a.e. upper bound $h$, and is the monotone limit of its finite partial maxima at every $x \in \alpha$.

## Fidelity

- **Source:** V. I. Bogachev, *Measure Theory*, Vol. I (Springer, 2007), §4.7(i), Theorem 4.7.1, printed p. 277; D. Gomes and M. Üçer (2026), Lemma `lub-lemma`.
- **Differences:** A disclosed generalization. Bogachev states the theorem for real-valued µ-measurable functions on a σ-finite space: a family with a measurable upper bound $h$ has a supremum in the a.e. order, realized by an at most countable subfamily $\{f_n\}$ with $f \le \sup_n f_n \le h$. Here the values are extended reals, so no upper bound is assumed, and the least-upper-bound property holds against every $h$, measurable or not. Indexing the countable subfamily by `u : ℕ → ι` requires `[Nonempty ι]`. Item 4, convergence of the finite partial maxima, is the construction in Bogachev's proof rather than part of the printed statement.
- **Vacuity check:** `[SigmaFinite μ]` and `[Nonempty ι]` are standard and non-vacuous; pointwise convergence of the partial maxima holds everywhere in `EReal`.

## References

- [@Bog07, Vol. I, Theorem 4.7.1, p. 277] generalized: Bogachev states real-valued $\mu$-measurable functions with a $\mu$-measurable upper bound $h$; here the values are extended reals, no upper bound is assumed, and $g$ is least among all a.e. upper bounds, measurable or not. The convergence of the finite partial maxima (everywhere) is taken from Bogachev's proof and is not part of the printed statement; the countable subfamily is indexed by $u:\mathbb N\to\iota$, which needs $\iota$ nonempty. Anchor: "at most countable set".
- [@gomesExistenceStructureFirstOrder2026, Lemma 2.17, p. 21] generalized: the paper's lemma is for Lebesgue measurable functions on a domain, and holds as stated once the values are extended reals, as here (for $f_n \equiv n$ the supremum is $+\infty$). Ours is on any $\sigma$-finite measure space, takes $f^*$ to be the pointwise supremum of the subfamily, so that the partial maxima converge everywhere rather than a.e., and adds the least-upper-bound property. Anchor: "Our statement of this classic result".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.EssentialEnvelope`

**Lean:** `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_ereal`, in `AnalysisBase.Lp.EssentialEnvelope`

```lean
AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_ereal.{u_1, u_2} {α : Type u_1}
  {ι : Type u_2} [MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
  [Nonempty ι] {f : ι → α → EReal} (hf : ∀ (i : ι), Measurable (f i)) :
  ∃ u,
    (Measurable fun x => ⨆ n, f (u n) x) ∧
      (∀ (i : ι), f i ≤ᵐ[μ] fun x => ⨆ n, f (u n) x) ∧
        (∀ (h : α → EReal), (∀ (i : ι), f i ≤ᵐ[μ] h) → (fun x => ⨆ n, f (u n) x) ≤ᵐ[μ] h) ∧
          ∀ (x : α),
            Filter.Tendsto (fun n => ⨆ k, ⨆ (_ : k ≤ n), f (u k) x) Filter.atTop
              (nhds (⨆ n, f (u n) x))
```

**Proof record:** [[Essential-Supremum-Countable-Subfamily.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
