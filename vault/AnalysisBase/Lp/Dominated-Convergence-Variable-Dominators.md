---
type: "theorem"
title: "Dominated Convergence with Variable Dominators"
summary: "If f_k → f₀ a.e., |f_k| ≤ g_k a.e. with g_k, g₀ integrable, g_k → g₀ a.e., and ∫ g_k → ∫ g₀, then ∫ |f_k - f₀| → 0."
tags: ["measure-theory", "dominated-convergence", "integration"]
aliases: ["Dominated-Convergence-Variable-Dominators", "Evans-Gariepy Theorem 1.20", "Pratt-Lebesgue Dominated Convergence"]
lean: ["AnalysisBase.Lp.dominated_convergence_variable_dominators"]
challenge: "Challenges.AnalysisBase.Lp.Lusin"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space. Let $f_k, f_0 : \alpha \to \mathbb{R}$ ($k \in \mathbb{N}$) with each $f_k$ almost everywhere strongly measurable, and let $g_k, g_0 : \alpha \to \mathbb{R}$ ($k \in \mathbb{N}$) be $\mu$-integrable. Suppose that:

1. $f_k(x) \to f_0(x)$ as $k \to \infty$ for $\mu$-almost every $x \in \alpha$;
2. $\lvert f_k(x) \rvert \le g_k(x)$ for $\mu$-almost every $x \in \alpha$, for every $k \in \mathbb{N}$;
3. $g_k(x) \to g_0(x)$ as $k \to \infty$ for $\mu$-almost every $x \in \alpha$;
4. $\int_\alpha g_k \, d\mu \to \int_\alpha g_0 \, d\mu$ as $k \to \infty$.

Then

$$\int_\alpha \lvert f_k(x) - f_0(x) \rvert \, d\mu(x) \to 0 \qquad \text{as } k \to \infty.$$

## Why it matters

Variable-dominator dominated convergence (often called the generalized Lebesgue dominated convergence theorem) is essential whenever a sequence of functions is controlled by a converging sequence of energies or densities rather than a single fixed dominator.

## Proof idea

First deduce $\lvert f_0 \rvert \le g_0$ almost everywhere and integrability of $f_k$ and $f_0$. Apply standard dominated convergence to $G_k = g_k + g_0 - \lvert g_k - g_0 \rvert$ (which satisfies $0 \le G_k \le 2 g_0$ a.e. and $G_k \to 2 g_0$ a.e.) to obtain $\int \lvert g_k - g_0 \rvert \, d\mu \to 0$ (Scheffé's lemma). Then apply standard dominated convergence to $H_k = \max(\lvert f_k - f_0 \rvert - \lvert g_k - g_0 \rvert, 0)$ (which satisfies $0 \le H_k \le 2 g_0$ a.e. and $H_k \to 0$ a.e.) to obtain $\int H_k \, d\mu \to 0$, and squeeze $0 \le \int \lvert f_k - f_0 \rvert \le \int H_k + \int \lvert g_k - g_0 \rvert \to 0$.

## Fidelity

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (CRC Press, 2015), Chapter 1, Section 1.3, Theorem 1.20, printed p. 28.
- **Differences:** Stated on an arbitrary measure space $(\alpha, \mu)$ with `AEStronglyMeasurable (f k) μ`; measurability and integrability of $f_0$ and each $f_k$ are deduced from the hypotheses.
- **Vacuity check:** Because each $f_k$ and $f_0$ is proved integrable (`(hg k).mono' (hf k) (hdom k)` and `hg₀.mono' hf₀_meas hf₀_dom`), every integral $\int \lvert f_k - f_0 \rvert \, d\mu$ is a genuine non-vacuous Bochner integral.

## References

- [@evansgariepy2015, Theorem 1.20, p. 28] variant: the book works with a measure on an arbitrary set X, extended-real measurable f and f_k, summable g and g_k, and pointwise domination. Ours uses real-valued functions on any measure space, assumes only a.e. strong measurability of f_k and a.e. domination, and imposes no separate measurability assumption on the limit. Both versions deduce, rather than assume, integrability of the dominated limit and conclude that the integral of |f_k-f| tends to zero. Anchor: "Variant of Dominated Convergence".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Lusin`

**Lean:** `AnalysisBase.Lp.dominated_convergence_variable_dominators`, in `AnalysisBase.Lp.Lusin`

```lean
AnalysisBase.Lp.dominated_convergence_variable_dominators.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
  (hf : ∀ (k : ℕ), MeasureTheory.AEStronglyMeasurable (f k) μ)
  (hg : ∀ (k : ℕ), MeasureTheory.Integrable (g k) μ) (hg₀ : MeasureTheory.Integrable g₀ μ)
  (hf_lim : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun k => f k x) Filter.atTop (nhds (f₀ x)))
  (hdom : ∀ (k : ℕ), ∀ᵐ (x : α) ∂μ, |f k x| ≤ g k x)
  (hg_lim : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun k => g k x) Filter.atTop (nhds (g₀ x)))
  (hg_int :
    Filter.Tendsto (fun k => ∫ (x : α), g k x ∂μ) Filter.atTop (nhds (∫ (x : α), g₀ x ∂μ))) :
  Filter.Tendsto (fun k => ∫ (x : α), |f k x - f₀ x| ∂μ) Filter.atTop (nhds 0)
```

**Proof record:** [[Dominated-Convergence-Variable-Dominators.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
