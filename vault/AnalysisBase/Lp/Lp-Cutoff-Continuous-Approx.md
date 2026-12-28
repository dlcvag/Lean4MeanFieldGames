---
type: "theorem"
title: "Continuous approximation with a prescribed trace on a null closed set"
summary: "On a pseudometric space with a finite Borel measure, a bounded nonnegative Borel function is the a.e. limit of uniformly bounded nonnegative continuous functions equal to a given continuous G on a nonempty closed null set K; with the distance cutoffs used to build them."
tags: ["analysis", "lp-spaces", "approximation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.exists_continuous_tendsto_ae_eqOn_of_measure_zero", "AnalysisBase.Lp.continuous_infDist_cutoff", "AnalysisBase.Lp.infDist_cutoff_nonneg", "AnalysisBase.Lp.infDist_cutoff_le_one", "AnalysisBase.Lp.infDist_cutoff_of_mem", "AnalysisBase.Lp.eventually_infDist_cutoff_eq_zero"]
challenge: "Challenges.AnalysisBase.Lp.CutoffContinuousApprox"
task: "LP-CUTOFF-CONTINUOUS-APPROX"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a pseudometric space, $K \subseteq X$, and for $k \in \mathbb{N}$ let $c_k(x) = \max\bigl(0, 1 - (k+1)\operatorname{dist}(x, K)\bigr)$, where $\operatorname{dist}(x, K) = \inf_{y \in K} \operatorname{dist}(x, y)$, which is $0$ for $K = \emptyset$.

1. Each $c_k$ is continuous, $0 \le c_k \le 1$, and $c_k = 1$ on $K$.
2. If $K$ is closed and nonempty and $x \notin K$, then $c_k(x) = 0$ for all sufficiently large $k$.
3. Let $X$ carry its Borel $\sigma$-algebra and a finite measure $\rho$. Let $f : X \to \mathbb{R}$ be Borel measurable with $0 \le f \le M$, let $K$ be closed, nonempty, with $\rho(K) = 0$, and let $G : X \to \mathbb{R}$ be continuous with $0 \le G \le M_G$. Then there are continuous $F_n : X \to \mathbb{R}$ with $0 \le F_n \le \max(M, M_G)$, $F_n = G$ on $K$ for every $n$, and $F_n(x) \to f(x)$ for $\rho$-a.e. $x$.

## Why it matters

When a measure is tested against continuous functions with prescribed values on a singular set (for instance a boundary or a time slice of measure zero for another measure), this lets one pass from continuous test functions to bounded Borel ones without changing the values on that set.

## Proof idea

Bounded continuous functions are dense in $L^1(\rho)$ (`MemLp.exists_boundedContinuous_eLpNorm_sub_le`), so there are bounded continuous $g_n \to f$ in $L^1$, hence in measure, and a subsequence $g_{n_k} \to f$ $\rho$-a.e. Truncate: $\operatorname{clip}(y) = \max(0, \min(y, M))$ is continuous and fixes the values of $f$. Set $F_k = (1 - c_k)\operatorname{clip}(g_{n_k}) + c_k G$, a convex combination of two functions with values in $[0, \max(M, M_G)]$. On $K$, $c_k = 1$ gives $F_k = G$. Off $K$, which is $\rho$-almost everywhere, $c_k(x) = 0$ for large $k$ (item 2), so $F_k(x) = \operatorname{clip}(g_{n_k}(x)) \to f(x)$.

## Fidelity

The cutoff is written out as the expression $\max(0, 1 - (k+1)\operatorname{infDist}(x, K))$ in the statements, with no new definition. Nonemptiness of $K$ is needed in 2 (for $K = \emptyset$, $\operatorname{infDist} = 0$ and $c_k \equiv 1$) and is assumed in 3; for empty $K$ item 3 is the plain a.e. approximation, which is not stated here. The bound $\max(M, M_G)$ is uniform in $n$. The limit is almost everywhere, not uniform, and $\rho$ is finite. $M \ge 0$ follows from $0 \le f \le M$ and $K \ne \emptyset$. A different statement with a similar purpose, vector-valued and of Lusin type, is in the Convex chapter (`ActionConjugateEquality`); the names here avoid it. No printed source states these results in this form: they are project lemmas (section 7 of `plan.md`), standard facts of measure theory. The Lean proofs were adapted from an earlier formalization in this project.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CutoffContinuousApprox`

**Lean:** `AnalysisBase.Lp.exists_continuous_tendsto_ae_eqOn_of_measure_zero`, in `AnalysisBase.Lp.CutoffContinuousApprox`

```lean
AnalysisBase.Lp.exists_continuous_tendsto_ae_eqOn_of_measure_zero.{u_1} {X : Type u_1}
  [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] (ρ : MeasureTheory.Measure X)
  [MeasureTheory.IsFiniteMeasure ρ] {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ (x : X), 0 ≤ f x)
  {M : ℝ} (hfM : ∀ (x : X), f x ≤ M) {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
  (hρK : ρ K = 0) {G : X → ℝ} (hG : Continuous G) (hG0 : ∀ (x : X), 0 ≤ G x) {MG : ℝ}
  (hGM : ∀ (x : X), G x ≤ MG) :
  ∃ F,
    (∀ (n : ℕ), Continuous (F n)) ∧
      (∀ (n : ℕ) (x : X), 0 ≤ F n x) ∧
        (∀ (n : ℕ) (x : X), F n x ≤ max M MG) ∧
          (∀ (n : ℕ), ∀ x ∈ K, F n x = G x) ∧
            ∀ᵐ (x : X) ∂ρ, Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (f x))
```

**Proof record:** [[Lp-Cutoff-Continuous-Approx.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
