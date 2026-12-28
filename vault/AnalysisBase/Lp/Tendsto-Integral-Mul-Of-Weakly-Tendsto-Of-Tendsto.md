---
type: "theorem"
title: "Weak–strong integral pairing in conjugate Lp spaces"
summary: "For Hölder conjugate exponents p and q, the integral of the product of a weakly convergent sequence in Lp and a norm-convergent sequence in Lq converges to the integral of the product of their limits."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto_of_tendsto"]
challenge: "Challenges.AnalysisBase.Lp.NonnegCone"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space and let $p, q \in [1, \infty]$ be Hölder conjugate exponents, meaning $1/p + 1/q = 1$ with $1/\infty = 0$. Let $(f_n)_{n \in \mathbb{N}}$ be a sequence in the real normed space $L^p(\mu)$ and let $f_0 \in L^p(\mu)$ satisfy $\varphi(f_n) \to \varphi(f_0)$ as $n \to \infty$ for every continuous linear functional $\varphi$ on $L^p(\mu)$. Let $(g_n)_{n \in \mathbb{N}}$ be a sequence in $L^q(\mu)$ converging in the $L^q(\mu)$ norm to $g_0 \in L^q(\mu)$. Then
$$
\int_\alpha f_n(x)\, g_n(x)\, d\mu(x) \longrightarrow \int_\alpha f_0(x)\, g_0(x)\, d\mu(x) \qquad \text{as } n \to \infty.
$$

## Why it matters

Nonlinear terms in PDE and mean-field game approximations frequently factor into a sequence $f_n$ converging only weakly in $L^p(\mu)$ and a sequence $g_n$ converging strongly in $L^q(\mu)$ (for instance via Rellich compactness or Nemytskii continuity); this theorem passes their product integral to the limit.

## Proof idea

The Hölder pairing map $g \mapsto \varphi_g \in (L^p(\mu))'$ is a continuous linear map from $L^q(\mu)$ into the strong dual of $L^p(\mu)$, so $g_n \to g_0$ in $L^q(\mu)$ implies $\varphi_{g_n} \to \varphi_{g_0}$ in dual norm; [[Weak-Strong-Pairing]] then yields $\varphi_{g_n}(f_n) \to \varphi_{g_0}(f_0)$.

## Fidelity

This result is standard and new to this project with no single source. As in [[Tendsto-Integral-Mul-Of-Weakly-Tendsto]], `[Fact (1 ≤ p)]` and `[Fact (1 ≤ q)]` supply the normed-space instances alongside `[ENNReal.HolderConjugate p q]`, every product $f_n g_n$ and $f_0 g_0$ is $\mu$-integrable by Hölder's inequality so the Bochner integrals are non-vacuous and representative-independent, and no $\sigma$-finiteness assumption on $\mu$ is needed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NonnegCone`

**Lean:** `AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto_of_tendsto`, in `AnalysisBase.Lp.NonnegCone`

```lean
AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto_of_tendsto.{u_1} {α : Type u_1}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [p.HolderConjugate q] {f : ℕ → ↥(MeasureTheory.Lp ℝ p μ)} {f₀ : ↥(MeasureTheory.Lp ℝ p μ)}
  (hweak :
    ∀ (φ : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p μ)),
      Filter.Tendsto (fun n => φ (f n)) Filter.atTop (nhds (φ f₀)))
  {g : ℕ → ↥(MeasureTheory.Lp ℝ q μ)} {g₀ : ↥(MeasureTheory.Lp ℝ q μ)}
  (hg : Filter.Tendsto g Filter.atTop (nhds g₀)) :
  Filter.Tendsto (fun n => ∫ (x : α), ↑↑(f n) x * ↑↑(g n) x ∂μ) Filter.atTop
    (nhds (∫ (x : α), ↑↑f₀ x * ↑↑g₀ x ∂μ))
```

**Proof record:** [[Tendsto-Integral-Mul-Of-Weakly-Tendsto-Of-Tendsto.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
