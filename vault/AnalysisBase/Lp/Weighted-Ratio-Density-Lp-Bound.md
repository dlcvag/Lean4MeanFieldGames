---
type: "theorem"
title: "Weighted ratio-density Lp bound"
summary: "For p ≥ 1, r ≥ 1, and q = p r / (r + p - 1), the Lq integral of (θ m) is bounded by the weighted Hölder product and sum of ∫ θ^p m and ∫ m^r."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.integral_mul_rpow_le_rpow_mul_rpow", "AnalysisBase.Lp.integral_mul_rpow_le_add_integral"]
challenge: "Challenges.AnalysisBase.Lp.RegularityInequalities"
sources: ["GPV"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $p \ge 1$ and $r \ge 1$, and set $q = p r / (r + p - 1)$. Let $m, \theta : \alpha \to \mathbb{R}$ satisfy $m > 0$ $\mu$-almost everywhere, $\theta \ge 0$ $\mu$-almost everywhere, and that both $\theta^p m$ and $m^r$ are integrable with respect to $\mu$.
- Then $(\theta m)^q$ is integrable with respect to $\mu$ and
$$
\int_\alpha (\theta m)^q \, d\mu \le \left(\int_\alpha \theta^p m \, d\mu\right)^{q / p} \left(\int_\alpha m^r \, d\mu\right)^{1 - q / p}.
$$
- Moreover, $(\theta m)^q$ is integrable with respect to $\mu$ and
$$
\int_\alpha (\theta m)^q \, d\mu \le \int_\alpha \theta^p m \, d\mu + \int_\alpha m^r \, d\mu.
$$

## Why it matters

When $\rho = \theta m$ is a weighted density (such as $m \lvert Du \rvert$ in Fokker–Planck estimates), this converts a weighted energy bound $\int \theta^p m$ and an $L^r$ density bound $\int m^r$ into an $L^q$ bound on $\rho$.

## Proof idea

For $p > 1$, write $(\theta m)^q = (\theta^p m)^{q / p} (m^r)^{1 - q / p}$, verify that $p / q > 1$ and $1 / (1 - q / p) > 1$ are conjugate Hölder exponents, and apply Hölder's inequality for the first bound. Applying Young's inequality $a^{q / p} b^{1 - q / p} \le a + b$ yields the additive bound with constant $1$. At $p = 1$, $q = 1$ and the multiplicative bound is an identity; the additive bound adds a nonnegative moment. At $r = 1$ and $p > 1$, $q = 1$ and the same Hölder proof applies with weight $1/p$; the pointwise estimate $\theta \le \theta^p + 1$ gives integrability by domination and the additive bound.

## Fidelity

This formalizes the additive estimate of Gomes, Pimentel, and Voskanyan (2016), §4.5, Lemma 4.24, (4.38)–(4.42), generalized from $\mathbb{T}^d$ to any measure space $(\alpha, \mu)$ with explicit constant $C = 1$. The multiplicative Hölder bound is our strengthening. The source has $q > 1$ and $r > 1$, corresponding to $p > 1$ and $r > 1$ in this parametrization. Two standing assumptions from Section 4.5 of the book (the exponent restriction $p > 1$ and $\theta \ge 0$ a.e.) are made explicit, with the first extended here to $p \ge 1$; unrestricted exponents or signed ratios would make the printed estimate false (e.g. $r = 2, p = -2$ or $p = 3, r = 4, \theta = -M$).

The endpoints $p = 1$ and $r = 1$ (where $q = 1$) are ours, not claims made by the source. They follow from the direct arguments above. The objection recorded in `reviews/Weighted-Ratio-Density-Lp-Bound.comparison.md` is answered by these extensions; the revised note needs new audits.

Vacuity check: a.e. positivity of $m$, a.e. non-negativity of $\theta$, and integrability of $\theta^p m$ and $m^r$ are explicit hypotheses, and integrability of $(\theta m)^q$ is concluded in both theorems.

## References

- [@GPV, Lemma 4.24, p. 47] generalized: the book assumes m>0 solves (4.31), rho solves (4.32), and (4.33), with theta=rho/m, r>1 and $q=pr/(r+p-1)>1$. It concludes the additive torus estimate with an unspecified C. Ours drops the PDE and initial-data assumptions, uses any measure space with m>0 and theta>=0 a.e. and integrable theta^p m and m^r, permits p,r>=1, proves integrability of (theta m)^q, and gives both the multiplicative Hölder estimate and the additive estimate with C=1. Anchor: "Let m solve (4.31), with m > 0".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RegularityInequalities`

**Lean:** `AnalysisBase.Lp.integral_mul_rpow_le_rpow_mul_rpow`, in `AnalysisBase.Lp.RegularityInequalities`

```lean
AnalysisBase.Lp.integral_mul_rpow_le_rpow_mul_rpow.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) {m θ : α → ℝ}
  (hm_pos : ∀ᵐ (x : α) ∂μ, 0 < m x) (hθ_nonneg : 0 ≤ᵐ[μ] θ)
  (hθm : MeasureTheory.Integrable (fun x => θ x ^ p * m x) μ)
  (hmr : MeasureTheory.Integrable (fun x => m x ^ r) μ) :
  have q := p * r / (r + p - 1);
  MeasureTheory.Integrable (fun x => (θ x * m x) ^ q) μ ∧
    ∫ (x : α), (θ x * m x) ^ q ∂μ ≤
      (∫ (x : α), θ x ^ p * m x ∂μ) ^ (q / p) * (∫ (x : α), m x ^ r ∂μ) ^ (1 - q / p)
```

**Proof record:** [[Weighted-Ratio-Density-Lp-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
