---
type: "theorem"
title: "Split Lp bound for the logarithm of a probability density"
summary: "For p ≥ 1 and every unit-mass positive density m, the lower integral of |log m|^p is controlled by the sublevel lower integral, with a constant depending only on p."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_integral_abs_log_rpow_le"]
challenge: "Challenges.AnalysisBase.Lp.RegularityInequalities"
sources: ["GPV"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $p \ge 1$. There exists a constant $C > 0$ (depending only on $p$) such that for every measure space $(\alpha, \mu)$ and every integrable, $\mu$-almost-everywhere positive function $m : \alpha \to \mathbb{R}$ with $\int_\alpha m \, d\mu = 1$,
$$
\int_\alpha^- \lvert \ln m \rvert^p \, d\mu
\le C + C \int_{\{m \le 1\}}^- \left(\ln \frac{1}{m}\right)^p d\mu.
$$
Both integrals are nonnegative lower integrals with values in $[0,\infty]$; no logarithmic integrability is assumed. When the right side is finite, $|\ln m|^p$ is integrable and the corresponding real-valued bound follows. One may take $C = p^p$, including $C = 1$ at $p = 1$.

## Why it matters

In regularity theory for logarithmic mean-field game systems, controlling $\|\ln m\|_{L^p}$ reduces to controlling the singular region $\{m \le 1\}$ where $m$ approaches zero; the region $\{m > 1\}$ is controlled automatically by unit total mass.

## Proof idea

Split the domain into $\{m > 1\}$ and $\{m \le 1\}$. On $\{m > 1\}$, the elementary bound $(\ln z)^p \le p^p z$ for $z \ge 1$ bounds $\lvert \ln m \rvert^p$ by $p^p m$, whose integral is at most $p^p$. On $\{m \le 1\}$, $\lvert \ln m \rvert = \ln(1 / m)$ almost everywhere since $m > 0$ almost everywhere. Taking $C = \max(p^p, 1) = p^p$ completes the estimate.

## Fidelity

This formalizes Gomes, Pimentel, and Voskanyan (2016), Lemma 9.2, printed p. 84, generalized from the flat torus $\mathbb{T}^d$ to an arbitrary measure space $(\alpha, \mu)$ (no finiteness of $\mu$ is required). The source states $p > 1$ and assumes no integrability of the sublevel logarithmic moment. Removing that extra premise restores its coverage of every density. The endpoint $p = 1$ is our extension, proved by the same split argument. The constant is quantified before $\mu$ and $m$ and depends only on $p$.

The formal conclusion uses lower integrals in $[0,\infty]$ because Lean's real integral of a non-integrable function is zero. Thus it covers divergent logarithmic moments as well as finite ones. The finite real-valued form follows using a.e. measurability and nonnegativity. The objection recorded in `reviews/Log-Density-Lp-Split-Bound.comparison.md` is answered by this restatement; the revised note needs new audits.

## References

- [@GPV, Lemma 9.2, p. 84] generalized: the book works on the torus $\mathbb{T}^d$ with Lebesgue measure, for $p > 1$ and $m : \mathbb{T}^d \to \mathbb{R}^+$ integrable with $\int m = 1$, and ours is any measure space (no finiteness of $\mu$), $p \ge 1$, $m$ positive almost everywhere. The constant is explicit ($C = p^p$) and quantified before $\mu$ and $m$, where the book only asserts that a constant exists. Ours is stated with lower integrals in $[0,\infty]$, and assumes no integrability of the sublevel moment. Anchor: "ln z is sublinear".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RegularityInequalities`

**Lean:** `AnalysisBase.Lp.exists_integral_abs_log_rpow_le`, in `AnalysisBase.Lp.RegularityInequalities`

```lean
AnalysisBase.Lp.exists_integral_abs_log_rpow_le.{u_1} {α : Type u_1} [MeasurableSpace α] {p : ℝ}
  (hp : 1 ≤ p) :
  ∃ C > 0,
    ∀ (μ : MeasureTheory.Measure α) (m : α → ℝ),
      MeasureTheory.Integrable m μ →
        (∀ᵐ (x : α) ∂μ, 0 < m x) →
          ∫ (x : α), m x ∂μ = 1 →
            ∫⁻ (x : α), ENNReal.ofReal (|Real.log (m x)| ^ p) ∂μ ≤
              ENNReal.ofReal C +
                ENNReal.ofReal C *
                  ∫⁻ (x : α) in {x | m x ≤ 1}, ENNReal.ofReal (Real.log (1 / m x) ^ p) ∂μ
```

**Proof record:** [[Log-Density-Lp-Split-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
