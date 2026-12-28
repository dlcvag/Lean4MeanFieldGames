---
type: "theorem"
title: "Chebyshev Inequality and Embedding of $L^p$ into Weak $L^p$"
summary: "For 0 < p < ∞, every f ∈ Lᵖ(μ) satisfies t^p μ{t < ‖f‖ₑ} ≤ ‖f‖_{Lᵖ}^p and its weak-Lᵖ quasi-norm is bounded by ‖f‖_{Lᵖ} < ∞."
tags: ["lp-spaces", "weak-lp", "chebyshev-inequality", "distribution-function"]
aliases: ["Lp-Subset-Weak-Lp", "Folland Proposition 6.24"]
lean: ["AnalysisBase.Lp.lp_subset_weak_lp"]
challenge: "Challenges.AnalysisBase.Lp.Marcinkiewicz"
sources: ["FollandRealAnalysis"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $F$ be a topological space equipped with a continuous extended norm, and let $p \in (0, \infty)$ ($p \ne 0$ and $p \ne \infty$). For every $f \in L^p(\mu)$:

1. for every $t \in [0, \infty]$,
   $$t^p \, \mu\bigl(\{x \in \alpha \mid t < \|f(x)\|_e\}\bigr) \le \|f\|_{L^p(\mu)}^p;$$
2. the weak-$L^p$ quasi-norm satisfies
   $$\sup_{t \in [0, \infty]} t \, \mu\bigl(\{x \in \alpha \mid t < \|f(x)\|_e\}\bigr)^{1/p} \le \|f\|_{L^p(\mu)} < \infty.$$

## Why it matters

This Chebyshev bound embeds $L^p(\mu)$ continuously into weak $L^p(\mu)$ ($L^{p, \infty}(\mu)$), establishing that strong-type $(p, p)$ operators are automatically of weak type $(p, p)$ and setting up Marcinkiewicz interpolation.

## Proof idea

By monotonicity of measure, $\mu(\{x \mid t < \|f(x)\|_e\}) \le \mu(\{x \mid t \le \|f(x)\|_e\})$, so Mathlib's Markov–Chebyshev inequality `mul_meas_ge_le_pow_eLpNorm'` gives $t^p \mu(\{t < \|f\|_e\}) \le \|f\|_{L^p(\mu)}^p$. Raising both sides to the power $1/p$ and taking the supremum over $t \in [0, \infty]$ bounds the weak-$L^p$ quasi-norm by $\|f\|_{L^p(\mu)}$, which is finite since $f \in L^p(\mu)$.

## Fidelity

- **Source:** G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (Wiley, 1999), Chapter 6, Section 6.4, Proposition 6.24 and weak-$L^p$ embedding, printed pp. 197–199.
- **Differences:** Stated for any measure space $(\alpha, \mu)$ and any target space $F$ with `[TopologicalSpace F] [ContinuousENorm F]`, expressing the weak-$L^p$ quasi-norm directly via `⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)` without introducing a separate public definition.
- **Vacuity check:** The hypotheses `p ≠ 0`, `p ≠ ∞`, and `MemLp f p μ` are standard and non-vacuous; finiteness of the weak-$L^p$ quasi-norm is asserted explicitly.

## References

- [@FollandRealAnalysis, remark after the definition of weak Lp, p. 198] generalized: Folland states, after defining $[f]_p = \sup_{\alpha>0} \alpha\, \lambda_f(\alpha)^{1/p}$, that $L^p \subset$ weak $L^p$ with $[f]_p \le \Vert f \Vert_p$, "just a restatement of Chebyshev's inequality"; it is not Proposition 6.24, which is the layer-cake formula. Ours states the pointwise bound $t^p \mu(\{t < \Vert f \Vert_e\}) \le \Vert f \Vert_p^p$ for every $t \in [0,\infty]$, as well as the weak norm bound, for functions with values in a space with a continuous extended norm, where Folland has scalar-valued functions. Anchor: "Chebyshev's inequality".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Marcinkiewicz`

**Lean:** `AnalysisBase.Lp.lp_subset_weak_lp`, in `AnalysisBase.Lp.Marcinkiewicz`

```lean
AnalysisBase.Lp.lp_subset_weak_lp.{u_1, u_2} {α : Type u_1} {F : Type u_2} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [TopologicalSpace F] [ContinuousENorm F] {p : ENNReal} (hp₀ : p ≠ 0)
  (hp_top : p ≠ ⊤) {f : α → F} (hf : MeasureTheory.MemLp f p μ) :
  (∀ (t : ENNReal), t ^ p.toReal * μ {x | t < ‖f x‖ₑ} ≤ MeasureTheory.eLpNorm f p μ ^ p.toReal) ∧
    ⨆ t, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal) ≤ MeasureTheory.eLpNorm f p μ ∧
      ⨆ t, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal) < ⊤
```

**Proof record:** [[Lp-Subset-Weak-Lp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
