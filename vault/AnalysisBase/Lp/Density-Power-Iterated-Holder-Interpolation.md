---
type: "theorem"
title: "Iterated Hölder interpolation for density powers"
summary: "For d > 2, θ > 1, and β > 0, Hölder's inequality interpolates ∫ m^(θβ) between ∫ m^β and the critical Sobolev-exponent integral ∫ m^(2* θβ / 2)."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_iterated"]
challenge: "Challenges.AnalysisBase.Lp.RegularityInequalities"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $d > 2$, $\theta > 1$, and $\beta > 0$, and set $s = 2 d / (d - 2)$ and $\kappa = 2 / (d (\theta - 1) + 2)$. Let $m : \alpha \to \mathbb{R}$ be $\mu$-almost-everywhere non-negative such that $m^\beta$ and $m^{s \theta \beta / 2}$ are integrable with respect to $\mu$. Then $m^{\theta \beta}$ is integrable with respect to $\mu$ and
$$
\int_\alpha m^{\theta \beta} \, d\mu \le \left(\int_\alpha m^\beta \, d\mu\right)^{\theta \kappa} \left(\int_\alpha m^{s \theta \beta / 2} \, d\mu\right)^{2 (1 - \kappa) / s}.
$$

## Why it matters

This $q = 1$ endpoint of [[Density-Power-Lq-Holder-Interpolation]] is used to advance the exponent from $\beta$ to $\theta \beta$ in Moser iteration for densities in dimension $d > 2$.

## Proof idea

Apply the general Hölder interpolation lemma with $q = 1$ (using $1 < d / (d - 2)$ for $d > 2$), for which $\kappa$ simplifies to $2 / (d (\theta - 1) + 2)$.

## Fidelity

This formalizes Gomes, Pimentel, and Voskanyan (2016), Lemma 4.18, printed p. 44, generalized from smooth functions on $\mathbb{T}^d$ to $\mu$-a.e. non-negative functions on an arbitrary measure space $(\alpha, \mu)$ with real dimension parameter $d > 2$.

Vacuity check: a.e. non-negativity of $m$ and integrability of $m^\beta$ and $m^{s \theta \beta / 2}$ are assumed, and integrability of $m^{\theta \beta}$ is proved in the conclusion.

## References

- [@GPV, Lemma 4.18, p. 44] generalized: the printed lemma is for a smooth non-negative $m:\mathbb T^d\to\mathbb R$ with $d>2$ and exponents $\beta_n,\beta_{n+1}=\theta\beta_n$ of an iteration; this note takes an a.e. non-negative function on an arbitrary measure space, a real $d>2$, any $\beta>0$, assumes the two endpoint integrals finite, and concludes integrability of $m^{\theta\beta}$. Anchor: "be a smooth, non-negative function".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RegularityInequalities`

**Lean:** `AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_iterated`, in `AnalysisBase.Lp.RegularityInequalities`

```lean
AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_iterated.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {d θ β : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β) {m : α → ℝ}
  (hm_nonneg : 0 ≤ᵐ[μ] m) (hm_β : MeasureTheory.Integrable (fun x => m x ^ β) μ)
  (hm_sob : MeasureTheory.Integrable (fun x => m x ^ (2 * d / (d - 2) * (θ * β) / 2)) μ) :
  have s := 2 * d / (d - 2);
  have κ := 2 / (d * (θ - 1) + 2);
  MeasureTheory.Integrable (fun x => m x ^ (θ * β)) μ ∧
    ∫ (x : α), m x ^ (θ * β) ∂μ ≤
      (∫ (x : α), m x ^ β ∂μ) ^ (θ * κ) *
        (∫ (x : α), m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s)
```

**Proof record:** [[Density-Power-Iterated-Holder-Interpolation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
