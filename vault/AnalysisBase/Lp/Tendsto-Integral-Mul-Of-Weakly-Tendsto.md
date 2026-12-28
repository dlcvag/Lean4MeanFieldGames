---
type: "theorem"
title: "Integral pairing of a weak limit in Lp with an element of Lq"
summary: "For Hölder conjugate exponents p and q, weak convergence in Lp implies convergence of integrals against any fixed function in Lq."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.Lp.NonnegCone"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space and let $p, q \in [1, \infty]$ be Hölder conjugate exponents, meaning $1/p + 1/q = 1$ with $1/\infty = 0$. Let $(f_n)_{n \in \mathbb{N}}$ be a sequence in the real normed space $L^p(\mu)$ and let $f_0 \in L^p(\mu)$ satisfy $\varphi(f_n) \to \varphi(f_0)$ as $n \to \infty$ for every continuous linear functional $\varphi$ on $L^p(\mu)$. Then for every $g \in L^q(\mu)$,
$$
\int_\alpha f_n(x)\, g(x)\, d\mu(x) \longrightarrow \int_\alpha f_0(x)\, g(x)\, d\mu(x) \qquad \text{as } n \to \infty.
$$

## Why it matters

Weak formulations of PDEs and variational inequalities pair a weakly converging sequence in $L^p(\mu)$ against fixed test functions or coefficients in $L^q(\mu)$; this lemma passes those integral pairings directly to the limit, including at the endpoints $(p, q) = (1, \infty)$ and $(\infty, 1)$.

## Proof idea

By Hölder's inequality (`ContinuousLinearMap.lpPairing`), integration against a fixed $g \in L^q(\mu)$ defines a continuous linear functional $\varphi_g$ on $L^p(\mu)$ whose value at $h \in L^p(\mu)$ equals $\int_\alpha h(x) g(x)\, d\mu(x)$; applying the weak convergence hypothesis to $\varphi_g$ gives the limit.

## Fidelity

This result is standard and new to this project with no single source. In Lean, both `[Fact (1 ≤ p)]` and `[Fact (1 ≤ q)]` appear alongside `[ENNReal.HolderConjugate p q]` to supply the `NormedAddCommGroup` and `NormedSpace` instances on `Lp ℝ p μ` and `Lp ℝ q μ` (mathematically `HolderConjugate p q` already implies $p, q \ge 1$). Because $f_n, f_0 \in L^p(\mu)$ and $g \in L^q(\mu)$ with Hölder conjugate exponents, the products $f_n g$ and $f_0 g$ are genuinely $\mu$-integrable (so Lean's Bochner integral is never evaluated vacuously on a non-integrable integrand) and the integrals do not depend on the chosen almost-everywhere representatives. No $\sigma$-finiteness assumption on $\mu$ is needed because full $L^p$–$L^q$ surjectivity is not used.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NonnegCone`

**Lean:** `AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto`, in `AnalysisBase.Lp.NonnegCone`

```lean
AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  {f : ℕ → ↥(MeasureTheory.Lp ℝ p μ)} {f₀ : ↥(MeasureTheory.Lp ℝ p μ)}
  (hweak :
    ∀ (φ : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p μ)),
      Filter.Tendsto (fun n => φ (f n)) Filter.atTop (nhds (φ f₀)))
  (g : ↥(MeasureTheory.Lp ℝ q μ)) :
  Filter.Tendsto (fun n => ∫ (x : α), ↑↑(f n) x * ↑↑g x ∂μ) Filter.atTop
    (nhds (∫ (x : α), ↑↑f₀ x * ↑↑g x ∂μ))
```

**Proof record:** [[Tendsto-Integral-Mul-Of-Weakly-Tendsto.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
