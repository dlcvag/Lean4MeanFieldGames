---
type: "theorem"
title: "Directed-Family Realization of the Essential Supremum"
summary: "If a nonempty family of measurable EReal-valued functions on a σ-finite measure space is directed upward almost everywhere, its essential supremum is the a.e. limit of an a.e. increasing sequence in the family."
tags: ["measure-theory", "essential-supremum", "monotone-sequence", "project-lemma"]
aliases: ["Essential-Supremum-Directed-Increasing", "Bogachev Theorem 4.7.1"]
lean: ["AnalysisBase.Lp.exists_monotone_seq_essential_supremum_ereal"]
challenge: "Challenges.AnalysisBase.Lp.EssentialEnvelope"
sources: ["Bog07"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a $\sigma$-finite measure space and let $(f_i)_{i \in \iota}$ be a nonempty family of measurable functions $f_i : \alpha \to [-\infty, \infty]$ that is directed upward almost everywhere: for every $i, j \in \iota$, there exists $k \in \iota$ such that $f_i \le f_k$ and $f_j \le f_k$ $\mu$-almost everywhere. Then there exist a sequence of indices $v : \mathbb{N} \to \iota$ and a measurable function $g : \alpha \to [-\infty, \infty]$ such that:

1. $f_i \le g$ $\mu$-almost everywhere for every $i \in \iota$;
2. for every $h : \alpha \to [-\infty, \infty]$ with $f_i \le h$ $\mu$-almost everywhere for all $i \in \iota$, we have $g \le h$ $\mu$-almost everywhere;
3. $f_{v(n)} \le f_{v(n+1)}$ $\mu$-almost everywhere for every $n \in \mathbb{N}$;
4. $f_{v(n)}(x) \to g(x)$ as $n \to \infty$ for $\mu$-almost every $x \in \alpha$.

## Why it matters

For families closed under pairwise maxima (such as subsolutions of a PDE or value functions of control problems), this theorem yields an increasing sequence inside the family itself that converges almost everywhere to the essential supremum, enabling direct application of the monotone convergence theorem.

## Proof idea

First extract a countable realizing sequence $u : \mathbb{N} \to \iota$ for the essential supremum $g = \sup_n f_{u(n)}$. Using upward directedness recursively, define $v(0) = u(0)$ and choose $v(n + 1)$ so that $f_{v(n)} \le f_{v(n+1)}$ and $f_{u(n+1)} \le f_{v(n+1)}$ almost everywhere. Intersecting countably many full-measure sets shows that $f_{v(n)}(x)$ is monotone increasing with $\sup_n f_{v(n)}(x) = g(x)$ for almost every $x$, hence $f_{v(n)}(x) \to g(x)$ almost everywhere.

## Fidelity

- **Source:** V. I. Bogachev, *Measure Theory*, Vol. I (Springer, 2007), §4.7(i), Theorem 4.7.1, printed p. 277.
- **Differences:** A disclosed generalization and a consequence of the theorem, not a printed statement. Bogachev states the theorem for real-valued µ-measurable functions on a σ-finite space: a family with a measurable upper bound $h$ has a supremum in the a.e. order, realized by an at most countable subfamily $\{f_n\}$ with $f \le \sup_n f_n \le h$. Here the values are extended reals, no upper bound is assumed, and the least-upper-bound property holds against every $h$, measurable or not. For an upward-directed family the countable subfamily can be taken increasing, which is the step of Bogachev's proof that passes to $\max(g_n, g_{n-1})$; Bogachev doesn't state this case separately.
- **Vacuity check:** Upward directedness is stated in the almost-everywhere order (`≤ᵐ[μ]`), matching the natural closure of subsolution families; no degenerate conventions occur.

## References

- [@Bog07, Vol. I, Theorem 4.7.1, p. 277] variant: Bogachev gives, for a family with a measurable upper bound $h$, an at most countable subfamily with $f\le\sup_n f_n\le h$, for real-valued functions. This note is a consequence for extended-real functions, with no upper bound, of a family directed upward a.e., for which the countable subfamily can be taken increasing a.e. and convergent a.e. to $g$; Bogachev does not state this case. Anchor: "at most countable set".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.EssentialEnvelope`

**Lean:** `AnalysisBase.Lp.exists_monotone_seq_essential_supremum_ereal`, in `AnalysisBase.Lp.EssentialEnvelope`

```lean
AnalysisBase.Lp.exists_monotone_seq_essential_supremum_ereal.{u_1, u_2} {α : Type u_1}
  {ι : Type u_2} [MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
  [Nonempty ι] {f : ι → α → EReal} (hf : ∀ (i : ι), Measurable (f i))
  (hdir : ∀ (i j : ι), ∃ k, f i ≤ᵐ[μ] f k ∧ f j ≤ᵐ[μ] f k) :
  ∃ v g,
    Measurable g ∧
      (∀ (i : ι), f i ≤ᵐ[μ] g) ∧
        (∀ (h : α → EReal), (∀ (i : ι), f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h) ∧
          (∀ (n : ℕ), f (v n) ≤ᵐ[μ] f (v (n + 1))) ∧
            ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f (v n) x) Filter.atTop (nhds (g x))
```

**Proof record:** [[Essential-Supremum-Directed-Increasing.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
