---
type: "theorem"
title: "A sequence realizing the essential supremum of a bounded family"
summary: "On a finite measure space, a nonempty family of a.e.-measurable real functions bounded above a.e. by one function has a sequence of members whose running maxima converge a.e. to an upper bound of the family; consequently a set closed under maxima and monotone limits contains an a.e. dominating element."
tags: ["analysis", "lp-spaces", "essential-supremum", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.exists_seq_runningMax_tendsto_ae_upper", "AnalysisBase.Lp.exists_mem_ae_dominating"]
challenge: "Challenges.AnalysisBase.Lp.EssentialSupSequence"
task: "LP-ESSENTIAL-SUP-SEQUENCE-REAL"
sources: []
authored_by: ["claude"]
---

## Statement

Let $(X, \mu)$ be a finite measure space.

1. Let $\mathcal{F}$ be a nonempty set of $\mu$-a.e. measurable functions $X \to \mathbb{R}$, and suppose there is $B : X \to \mathbb{R}$ with $g \le B$ $\mu$-a.e. for every $g \in \mathcal{F}$. Then there are $f_n \in \mathcal{F}$, $n \in \mathbb{N}$, and an a.e. measurable $f^* : X \to \mathbb{R}$ such that $\max(f_0(x), \dots, f_n(x)) \to f^*(x)$ for $\mu$-a.e. $x$, and $g \le f^*$ $\mu$-a.e. for every $g \in \mathcal{F}$.
2. Let $\mathcal{U} \subseteq \mathcal{S}$ be sets of functions $X \to \mathbb{R}$ such that $\mathcal{U}$ is nonempty; the members of $\mathcal{S}$ are a.e. measurable and bounded above a.e. by one function $B$; $u \vee s \in \mathcal{U}$ whenever $u \in \mathcal{U}$ and $s \in \mathcal{S}$; and whenever $v_n \in \mathcal{U}$ with $n \mapsto v_n(x)$ nondecreasing for every $x$ and $v_n \to w$ $\mu$-a.e. for some $w : X \to \mathbb{R}$, then $w \in \mathcal{U}$. Then there is $u^* \in \mathcal{U}$ with $s \le u^*$ $\mu$-a.e. for every $s \in \mathcal{S}$.

## Why it matters

Item 1 is the essential supremum of a family of functions, realized by a countable subfamily, in the form used to construct maximal subsolutions or value functions: item 2 is that construction, from closure of a class under maxima and under monotone limits.

## Proof idea

1. Maximize $J(g) = \int \arctan g\,d\mu$ over the finite maxima $g$ of members of $\mathcal{F}$; $J$ is defined for every a.e. measurable $g$ and bounded by $\frac{\pi}{2}\mu(X)$. Choose finite maxima $g_n$ with $J(g_n) > \sup J - 1/(n+1)$, enumerate the countably many members of $\mathcal{F}$ involved as $f_0, f_1, \dots$, and let $f^*$ be the limit of the running maxima, which exists a.e. by the bound $B$. Dominated convergence gives $J(f^*) = \sup J$, and also $J(f^* \vee g) \le \sup J$ for $g \in \mathcal{F}$, so $\int (\arctan(f^* \vee g) - \arctan f^*) = 0$ with a nonnegative integrand; since $\arctan$ is injective, $g \le f^*$ a.e.
2. Apply 1 to $\mathcal{S}$ and take $v_n = u_0 \vee f_0 \vee \dots \vee f_n \in \mathcal{U}$, for any $u_0 \in \mathcal{U}$; $v_n$ increases to $u_0 \vee f^* \in \mathcal{U}$, which dominates $\mathcal{S}$.

## Fidelity

The running maximum is written as `(Finset.range (n + 1)).sup'` of $k \mapsto f_k(x)$, so it is a genuine finite maximum. The family need not be directed. The upper bound $B$ is needed: without it the limit can be $+\infty$ on a set of positive measure (take $\mathcal{F}$ the constant functions $n$), and the conclusion is real valued. Item 1 does not say $f^*$ is the least a.e. upper bound; it is, since each $f_n \in \mathcal{F}$, but only the upper bound property is stated. In 2, closure of $\mathcal{S}$ under $\vee$ is not assumed, the monotonicity of $v_n$ is required at every point, and the limit $w$ must be real valued. The library's `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_real` is a related result for measurable functions on a σ-finite space, proved through extended-real essential suprema; deriving item 1 from it would need the passage from a.e. measurable to measurable functions and the running-maximum form, so the shorter self-contained $\arctan$ proof was kept. No printed source states these results in this form: they are project lemmas (section 7 of `plan.md`), standard facts of measure theory. The Lean proofs were adapted from an earlier formalization in this project.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.EssentialSupSequence`

**Lean:** `AnalysisBase.Lp.exists_seq_runningMax_tendsto_ae_upper`, in `AnalysisBase.Lp.EssentialSupSequence`

```lean
AnalysisBase.Lp.exists_seq_runningMax_tendsto_ae_upper.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ] (ℱ : Set (X → ℝ))
  (hne : ℱ.Nonempty) (hm : ∀ f ∈ ℱ, AEMeasurable f μ)
  (hB : ∃ B, ∀ f ∈ ℱ, ∀ᵐ (x : X) ∂μ, f x ≤ B x) :
  ∃ f fs,
    (∀ (n : ℕ), f n ∈ ℱ) ∧
      AEMeasurable fs μ ∧
        (∀ᵐ (x : X) ∂μ,
            Filter.Tendsto (fun n => (Finset.range (n + 1)).sup' ⋯ fun k => f k x) Filter.atTop
              (nhds (fs x))) ∧
          ∀ g ∈ ℱ, ∀ᵐ (x : X) ∂μ, g x ≤ fs x
```

**Proof record:** [[Lp-Essential-Sup-Sequence-Real.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
