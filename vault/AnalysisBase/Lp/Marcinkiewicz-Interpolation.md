---
type: "theorem"
title: "Diagonal Marcinkiewicz Interpolation Theorem"
summary: "A sublinear operator of weak types (p₀, p₀) and (p₁, p₁) on an s-finite measure space (1 ≤ p₀ < p < p₁ < ∞) is of strong type (p, p) with an explicit norm bound."
tags: ["lp-spaces", "interpolation", "marcinkiewicz", "weak-lp"]
aliases: ["Marcinkiewicz-Interpolation"]
lean: ["AnalysisBase.Lp.marcinkiewicz_interpolation"]
challenge: "Challenges.AnalysisBase.Lp.Marcinkiewicz"
sources: ["FollandRealAnalysis"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $(\alpha, \mu)$ be an $s$-finite measure space, let $\beta$ be a normed additive commutative group, and let $p_0, p, p_1, A_0, A_1 \in \mathbb{R}$ satisfy $1 \le p_0 < p < p_1$ and $A_0 \ge 0$, $A_1 \ge 0$. Let $T : (\alpha \to \mathbb{R}) \to (\alpha \to \beta)$ be an operator such that:

1. $T$ is subadditive in norm on $L^{p_1} + L^{p_0}$ decompositions: whenever $f_L \in L^{p_1}(\mu)$ and $f_H \in L^{p_0}(\mu)$,
   $$\|T(f_L + f_H)(x)\| \le \|T f_L(x)\| + \|T f_H(x)\| \qquad \text{for } \mu\text{-almost every } x \in \alpha;$$
2. $T$ has weak type $(p_0, p_0)$ with constant $A_0$: for every $g \in L^{p_0}(\mu)$, $T g$ is almost everywhere strongly measurable and
   $$\sup_{t \in [0, \infty]} t \, \mu\bigl(\{x \mid t < \|T g(x)\|_e\}\bigr)^{1/p_0} \le A_0 \|g\|_{L^{p_0}(\mu)};$$
3. $T$ has weak type $(p_1, p_1)$ with constant $A_1$: for every $g \in L^{p_1}(\mu)$, $T g$ is almost everywhere strongly measurable and
   $$\sup_{t \in [0, \infty]} t \, \mu\bigl(\{x \mid t < \|T g(x)\|_e\}\bigr)^{1/p_1} \le A_1 \|g\|_{L^{p_1}(\mu)}.$$

Then for every $f \in L^p(\mu)$ such that $T f$ is almost everywhere strongly measurable, we have $T f \in L^p(\mu)$ and

$$\|T f\|_{L^p(\mu)} \le \left( 2^p \, p \left( \frac{A_0^{p_0}}{p - p_0} + \frac{A_1^{p_1}}{p_1 - p} \right) \right)^{1/p} \|f\|_{L^p(\mu)}.$$

## Why it matters

Marcinkiewicz interpolation converts endpoint weak-type bounds (such as weak $(1, 1)$ for the Hardy–Littlewood maximal operator or Calderón–Zygmund singular integrals) into strong $L^p$ estimates for all intermediate exponents $p_0 < p < p_1$.

## Proof idea

For each threshold $t > 0$, split $f = f_L + f_H$ with $f_L = f \mathbf{1}_{\{\|f\| \le t\}} \in L^{p_1}(\mu)$ and $f_H = f \mathbf{1}_{\{\|f\| > t\}} \in L^{p_0}(\mu)$. Subadditivity gives $\mu(\{2 t < \|T f\|_e\}) \le \mu(\{t < \|T f_L\|_e\}) + \mu(\{t < \|T f_H\|_e\})$, and the weak-type hypotheses bound these two terms by $A_1^{p_1} t^{-p_1} \int_{\{\|f\| \le t\}} \|f\|_e^{p_1} \, d\mu$ and $A_0^{p_0} t^{-p_0} \int_{\{\|f\| > t\}} \|f\|_e^{p_0} \, d\mu$. Substituting into the scaled layer-cake representation of $\|T f\|_{L^p(\mu)}^p$ and applying Tonelli's theorem (using `[SFinite μ]`) evaluates both $t$-integrals explicitly, yielding the stated constant.

## Fidelity

- **Source:** G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (Wiley, 1999), Chapter 6, Section 6.5, Theorem 6.28, printed pp. 203–205.
- **Differences:** Formalizes the diagonal finite-exponent case $1 \le p_0 < p < p_1 < \infty$ (omitting the $p_1 = \infty$ endpoint and off-diagonal exponents $p_i \ne q_i$) on an `SFinite` measure space $(\alpha, \mu)$ for operators $T : (\alpha \to \mathbb{R}) \to (\alpha \to \beta)$. Weak-type hypotheses are written inline using `⨆ t : ℝ≥0∞, t * μ {x | t < ‖T g x‖ₑ} ^ (1 / p_i)`, and `AEStronglyMeasurable (T f) μ` is taken as an explicit hypothesis.
- **Stepping stone:** this is the diagonal case of Folland's Theorem 6.28, not the theorem itself, and it is a stepping stone in the sense of section 7 of `plan.md`. The full theorem, with off-diagonal exponents $p_i \le q_i$ and the endpoint $p_1 = \infty$, is [[Marcinkiewicz-Interpolation-Theorem]], by the owner's decision R2 of 3 December 2026. Once that is proved, this note becomes its corollary.
- **Vacuity check:** All hypotheses (`1 ≤ p₀`, `p₀ < p`, `p < p₁`, `0 ≤ A₀`, `0 ≤ A₁`, `[SFinite μ]`) are non-vacuous and satisfied by standard sublinear operators (e.g. the identity or maximal operator); the denominators $p - p_0$ and $p_1 - p$ are strictly positive.

## References

- [@FollandRealAnalysis, Theorem 6.28, p. 203] variant: ours keeps only diagonal finite exponents $1\le p_0<p<p_1<\infty$ on one s-finite measure space, with real inputs but values in any normed abelian group. It requires subadditivity only for an $L^{p_1}+L^{p_0}$ decomposition, drops positive homogeneity, permits zero endpoint constants, and assumes a.e. strong measurability of Tf separately. Folland uses two arbitrary measure spaces and a scalar sublinear operator. Our explicit constant is $(2^p p(A_0^{p_0}/(p-p_0)+A_1^{p_1}/(p_1-p)))^{1/p}$, rather than the expression with factors $(p_j/p)^{q_j/p_j}$ printed on p. 205. Anchor: "The Marcinkiewicz Interpolation Theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Marcinkiewicz`

**Lean:** `AnalysisBase.Lp.marcinkiewicz_interpolation`, in `AnalysisBase.Lp.Marcinkiewicz`

```lean
AnalysisBase.Lp.marcinkiewicz_interpolation.{u_1, u_2} {α : Type u_1} {β : Type u_2}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.SFinite μ] [NormedAddCommGroup β]
  {p₀ p p₁ : ℝ} (hp₀_one : 1 ≤ p₀) (hpp₀ : p₀ < p) (hpp₁ : p < p₁) {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀)
  (hA₁ : 0 ≤ A₁) {T : (α → ℝ) → α → β}
  (hT_sub :
    ∀ ⦃fL fH : α → ℝ⦄,
      MeasureTheory.MemLp fL (ENNReal.ofReal p₁) μ →
        MeasureTheory.MemLp fH (ENNReal.ofReal p₀) μ →
          ∀ᵐ (x : α) ∂μ, ‖T (fL + fH) x‖ ≤ ‖T fL x‖ + ‖T fH x‖)
  (hT₀ :
    ∀ ⦃g : α → ℝ⦄,
      MeasureTheory.MemLp g (ENNReal.ofReal p₀) μ →
        MeasureTheory.AEStronglyMeasurable (T g) μ ∧
          ⨆ t, t * μ {x | t < ‖T g x‖ₑ} ^ (1 / p₀) ≤
            ENNReal.ofReal A₀ * MeasureTheory.eLpNorm g (ENNReal.ofReal p₀) μ)
  (hT₁ :
    ∀ ⦃g : α → ℝ⦄,
      MeasureTheory.MemLp g (ENNReal.ofReal p₁) μ →
        MeasureTheory.AEStronglyMeasurable (T g) μ ∧
          ⨆ t, t * μ {x | t < ‖T g x‖ₑ} ^ (1 / p₁) ≤
            ENNReal.ofReal A₁ * MeasureTheory.eLpNorm g (ENNReal.ofReal p₁) μ)
  {f : α → ℝ} (hf : MeasureTheory.MemLp f (ENNReal.ofReal p) μ)
  (hTf_meas : MeasureTheory.AEStronglyMeasurable (T f) μ) :
  MeasureTheory.MemLp (T f) (ENNReal.ofReal p) μ ∧
    MeasureTheory.eLpNorm (T f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 ^ p * p * (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) ^ (1 / p)) *
        MeasureTheory.eLpNorm f (ENNReal.ofReal p) μ
```

**Proof record:** [[Marcinkiewicz-Interpolation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
