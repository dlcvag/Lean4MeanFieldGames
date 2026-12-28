---
type: "theorem"
title: "Coincidence of an outer measure with its metric outer measure"
summary: "If every set of the covering class can be covered almost optimally by sets of the class of arbitrarily small diameter, the outer measure built from the class coincides with the metric outer measure built from it."
tags: ["measure-theory", "outer-measure", "metric-outer-measure"]
aliases: ["Friedman Theorem 1.9.2"]
lean: ["AnalysisBase.Lp.mkMetric'_eq_boundedBy_of_class_cover"]
challenge: "Challenges.AnalysisBase.Lp.MetricOuterMeasureCoincidence"
task: "FRIEDMAN-METRIC-OUTER-MEASURE"
sources: []
authored_by: ["claude"]
---

## Statement

Let $(X, d)$ be a metric space, in which distances may be infinite, let $\mathcal{K}$ be a class of subsets of $X$, and let $\lambda$ assign to each set of $\mathcal{K}$ a value in $[0, \infty]$. Let $\mu^*$ be the outer measure determined by $(\mathcal{K}, \lambda)$,
$$\mu^*(A) = \inf \Big\{ \sum_{k=1}^\infty \lambda(E_k) : E_k \in \mathcal{K} \text{ or } E_k = \emptyset, \ A \subseteq \bigcup_{k=1}^\infty E_k \Big\},$$
where an empty $E_k$ contributes $0$ to the sum, whether or not $\emptyset \in \mathcal{K}$, and $\inf \emptyset = \infty$. In particular $\mu^*(\emptyset) = 0$, so $\mu^*$ is an outer measure for every $\mathcal{K}$ and $\lambda$. For $n \ge 1$ let $\mathcal{K}_n$ be the class of the sets of $\mathcal{K}$ of diameter at most $1/n$, let $\mu^*_n$ be the outer measure determined in the same way by $(\mathcal{K}_n, \lambda)$, and let $\mu^*_0(A) = \lim_{n \to \infty} \mu^*_n(A)$ be the metric outer measure. Assume that for every $A \in \mathcal{K}$, every $\varepsilon > 0$ and every $n \ge 1$ there is a sequence $(E_k)$ in $\mathcal{K}_n$ with
$$A \subseteq \bigcup_{k=1}^\infty E_k \quad\text{and}\quad \sum_{k=1}^\infty \lambda(E_k) \le \lambda(A) + \varepsilon.$$
Then $\mu^* = \mu^*_0$.

## Why it matters

It identifies outer measures built from a class of sets, such as Lebesgue outer measure built from intervals, with metric outer measures, so that every Borel set is measurable for them by Carathéodory's criterion for metric outer measures (Friedman, Section 1.8).

## Proof idea

Since $\mathcal{K}_n \subseteq \mathcal{K}$, $\mu^* \le \mu^*_n$ for every $n$, so $\mu^* \le \mu^*_0$. Conversely, given $A$, $\varepsilon > 0$ and $n$, take a cover $(E_j)$ of $A$ by sets of $\mathcal{K}$ with $\sum_j \lambda(E_j) \le \mu^*(A) + \varepsilon/2$, and replace each $E_j$ by a cover by sets of $\mathcal{K}_n$ with total value at most $\lambda(E_j) + \varepsilon/2^{j+1}$. This gives $\mu^*_n(A) \le \mu^*(A) + \varepsilon$, and letting $\varepsilon \to 0$ and $n \to \infty$ gives $\mu^*_0 \le \mu^*$.

## Fidelity

- **Source:** Friedman (1982), *Foundations of Modern Analysis*, Section 1.9, Theorem 1.9.2, printed p. 21, with the outer measure of (1.4.1) (Theorem 1.4.1) and the metric outer measure (1.9.1) of Theorem 1.9.1, printed p. 20 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`), read from the scan.
- **Encoding:** The pair $(\mathcal{K}, \lambda)$ is one set function $m$, equal to $\lambda$ on $\mathcal{K}$ and to $\infty$ off it, written `fun A => ⨅ _ : A ∈ 𝒦, lam A`. Covers using a set outside $\mathcal{K}$ then cost $\infty$, so Mathlib's `OuterMeasure.boundedBy m` is $\mu^*$ of (1.4.1), and `OuterMeasure.mkMetric' m`, the supremum over $r > 0$ of the same construction from the sets of diameter at most $r$, is $\mu^*_0$: the supremum over $r > 0$ equals the limit along $r = 1/n$, since the outer measures increase as $r$ decreases. Mathlib proves Theorem 1.9.1 as `OuterMeasure.mkMetric'_isMetric`.
- **Standing assumptions:** Friedman assumes that $\emptyset \in \mathcal{K}$, $\lambda(\emptyset) = 0$, and each $\mathcal{K}_n$ is a sequential covering class. Under the first two, the formula of the Statement is Friedman's (1.4.1): an empty $E_k$ is then a set of $\mathcal{K}$ of value $0$. Without them (1.4.1) need not vanish at $\emptyset$, so it need not be an outer measure: for $X = \{a\}$, $\mathcal{K} = \{\{a\}\}$ and $\lambda(\{a\}) = \infty$ it gives $\emptyset$ the value $\infty$. The Statement therefore doesn't use (1.4.1) as printed. It lets a cover use empty sets at no cost, which is what Mathlib's `boundedBy` and `mkMetric'` do: they replace the set function $m$ by one that is $0$ at $\emptyset$ and otherwise unchanged. This is a generalization of the source's setting, with the same conclusion, and it changes the value of $\lambda(\emptyset)$ only inside $\mu^*$ and $\mu^*_n$: the hypothesis uses $\lambda$ as given. The covering-class assumption isn't needed either: when a set has no cover, the infimum is $\infty$ on both sides. The space is an extended metric space, with distances and diameters in $[0, \infty]$, as the Statement says.
- **Vacuity check:** The hypothesis holds, for example, for the open intervals of $\mathbb{R}$ with their lengths (Problem 1.9.2), and trivially for $\lambda = 0$ on all sets. The conclusion is an equality of outer measures, with no partial operation in it.
- **Origin:** Salvaged on 3 December 2026 from the archived branch `archive/feat/friedman-a` (file `lean/AnalysisBase/Lp/MetricOuterMeasureCoincidence.lean`), where it was written by Claude.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MetricOuterMeasureCoincidence`

**Lean:** `AnalysisBase.Lp.mkMetric'_eq_boundedBy_of_class_cover`, in `AnalysisBase.Lp.MetricOuterMeasureCoincidence`

```lean
AnalysisBase.Lp.mkMetric'_eq_boundedBy_of_class_cover.{u_1} {X : Type u_1} [EMetricSpace X]
  (𝒦 : Set (Set X)) (lam : Set X → ENNReal)
  (h :
    ∀ A ∈ 𝒦,
      ∀ (ε : ENNReal),
        0 < ε →
          ∀ (n : ℕ),
            0 < n →
              ∃ E,
                (∀ (k : ℕ), E k ∈ 𝒦) ∧
                  (∀ (k : ℕ), Metric.ediam (E k) ≤ (↑n)⁻¹) ∧
                    A ⊆ ⋃ k, E k ∧ ∑' (k : ℕ), lam (E k) ≤ lam A + ε) :
  (MeasureTheory.OuterMeasure.mkMetric' fun A => ⨅ (_ : A ∈ 𝒦), lam A) =
    MeasureTheory.OuterMeasure.boundedBy fun A => ⨅ (_ : A ∈ 𝒦), lam A
```

**Proof record:** [[Metric-Outer-Measure-Coincidence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
