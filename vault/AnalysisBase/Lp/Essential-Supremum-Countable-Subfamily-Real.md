---
type: "theorem"
title: "Finite-Valued Essential Supremum Under an Upper Bound"
summary: "A nonempty family of measurable real-valued functions bounded above a.e. by a real-valued function admits a real-valued measurable essential supremum realized as the a.e. limit of finite partial maxima of a countable subfamily."
tags: ["measure-theory", "essential-supremum", "measurable-functions"]
aliases: ["Essential-Supremum-Countable-Subfamily-Real", "Gomes-Ucer Lemma lub-lemma"]
lean: ["AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_real"]
challenge: "Challenges.AnalysisBase.Lp.EssentialEnvelope"
sources: ["gomesExistenceStructureFirstOrder2026", "Bog07"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a $\sigma$-finite measure space and let $(f_i)_{i \in \iota}$ be a nonempty family of measurable real-valued functions $f_i : \alpha \to \mathbb{R}$. Suppose there exists a function $B : \alpha \to \mathbb{R}$ such that $f_i \le B$ $\mu$-almost everywhere for every $i \in \iota$. Then there exist a sequence of indices $u : \mathbb{N} \to \iota$ and a measurable real-valued function $g : \alpha \to \mathbb{R}$ such that:

1. $f_i \le g$ $\mu$-almost everywhere for every $i \in \iota$, and $g \le B$ $\mu$-almost everywhere;
2. for every $h : \alpha \to \mathbb{R}$ with $f_i \le h$ $\mu$-almost everywhere for all $i \in \iota$, we have $g \le h$ $\mu$-almost everywhere;
3. for $\mu$-almost every $x \in \alpha$, the finite partial maxima $\max_{0 \le k \le n} f_{u(k)}(x)$ converge to $g(x)$ as $n \to \infty$.

## Why it matters

This finite-valued corollary gives the exact real-valued envelope statement needed when constructing maximal subsolutions of first-order mean field games under an a priori finite upper bound.

## Proof idea

Apply `exists_countable_subfamily_essential_supremum_ereal` to the `EReal`-valued lift of $(f_i)$ to obtain $u : \mathbb{N} \to \iota$ and $g_E(x) = \sup_n f_{u(n)}(x)$. Because $f_{u(0)}(x) \le g_E(x) \le B(x)$ holds almost everywhere, $g_E$ is finite almost everywhere, so $g = \operatorname{toReal} \circ g_E$ is measurable, real-valued, satisfies $(g(x) : \mathrm{EReal}) = g_E(x)$ almost everywhere, inherits the least upper bound property, and is the almost-everywhere limit of the finite partial maxima in $\mathbb{R}$.

## Fidelity

- **Source:** V. I. Bogachev, *Measure Theory*, Vol. I (Springer, 2007), §4.7(i), Theorem 4.7.1, printed p. 277; D. Gomes and M. Üçer (2026), Lemma `lub-lemma`, whose finite-valued reading needs an upper bound (row `gap:envelope-finite` of `paper_registry/analysis/GomesUcer2026-graph.md`).
- **Differences:** Bogachev's theorem with real values: a family with an a.e. upper bound has a supremum in the a.e. order, realized by a countable subfamily. Here the bound $B$ need not be measurable, and the realization is stated as convergence of finite partial maxima, which is the construction in Bogachev's proof. The unconditional real-valued reading of Gomes and Üçer's lemma fails for unbounded families (such as $f_n \equiv n$), so the upper bound $B$ is needed. An earlier version also assumed `Integrable B μ`, which the proof never used; it was removed by the owner's decision R6 of 2 December 2026 (`pending_decisions.md`).
- **Vacuity check:** Non-vacuous and directly usable for bounded-above families of measurable real-valued functions; finite partial maxima are formed with `Finset.sup'` over `Finset.range (n + 1)`.

## References

- [@Bog07, Vol. I, Theorem 4.7.1, p. 277] generalized: Bogachev assumes a $\mu$-measurable upper bound $h$ and gives an at most countable subfamily with $f\le\sup_n f_n\le h$; here the bound $B$ is an arbitrary (not necessarily measurable) function, the supremum $g$ is real-valued and measurable and least among all a.e. upper bounds, and the convergence of the finite partial maxima to $g$ is read off Bogachev's proof, not stated there. Anchor: "at most countable set".
- [@gomesExistenceStructureFirstOrder2026, Lemma 2.17, p. 21] variant: the paper's lemma, adapted from Bogachev's proof, is for Lebesgue measurable functions on a domain, with no upper bound; read with real values it fails for unbounded families (such as $f_n \equiv n$), so ours assumes an a.e. upper bound $B$, which need not be measurable. Ours is on any $\sigma$-finite measure space and adds the least-upper-bound property and $g \le B$. Anchor: "Our statement of this classic result".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.EssentialEnvelope`

**Lean:** `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_real`, in `AnalysisBase.Lp.EssentialEnvelope`

```lean
AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_real.{u_1, u_2} {α : Type u_1}
  {ι : Type u_2} [MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
  [Nonempty ι] {f : ι → α → ℝ} (hf : ∀ (i : ι), Measurable (f i)) {B : α → ℝ}
  (hbdd : ∀ (i : ι), f i ≤ᵐ[μ] B) :
  ∃ u g,
    Measurable g ∧
      (∀ (i : ι), f i ≤ᵐ[μ] g) ∧
        g ≤ᵐ[μ] B ∧
          (∀ (h : α → ℝ), (∀ (i : ι), f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h) ∧
            ∀ᵐ (x : α) ∂μ,
              Filter.Tendsto (fun n => (Finset.range (n + 1)).sup' ⋯ fun k => f (u k) x)
                Filter.atTop (nhds (g x))
```

**Proof record:** [[Essential-Supremum-Countable-Subfamily-Real.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
