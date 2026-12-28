---
type: "theorem"
title: "Hölder interpolation step for the polynomial Fokker–Planck iteration"
summary: "For d > 2, θ > 1, 1 < q < d/(d-2), β_{n+1} = θβ_n and κ from GPV (4.23), every continuous m ≥ 0 satisfies ‖m^{β_{n+1}}‖_{L^q} ≤ (∫ m^{β_n})^{θκ} (∫ (m^{β_{n+1}/2})^{2*})^{2(1-κ)/2*} on the unit cell (GPV (4.24))."
tags: ["analysis", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_power_interpolation"]
challenge: "Challenges.PDEBase.FokkerPlanck.PowerIteration"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ with $d > 2$, $2^* = \frac{2d}{d-2}$, $\theta > 1$, $1 < q < \frac{d}{d-2}$, $\beta_n > 0$, $\beta_{n+1} = \theta\beta_n$, and let $\kappa$ be given by (4.23) as in [[Power-Iteration-Exponent-Relations]]. Let $m : \mathbb{R}^d \to \mathbb{R}$ be continuous with $m \ge 0$, and $Q = (0, 1]^d$ ([[Torus-Measure]]). Then
$$
\Bigl(\int_Q \bigl(m^{\beta_{n+1}}\bigr)^q dx\Bigr)^{1/q} \le \Bigl(\int_Q m^{\beta_n}dx\Bigr)^{\theta\kappa}\Bigl(\int_Q \bigl(m^{\beta_{n+1}/2}\bigr)^{2^*}dx\Bigr)^{2(1-\kappa)/2^*}.
$$

## Why it matters

It interpolates the $L^{q\beta_{n+1}}$ norm between the norm controlled at the previous step and the Sobolev norm produced by the dissipation; with the Sobolev inequality it gives [[Fokker-Planck-Power-Sobolev-Interpolation]] (GPV Lemma 4.14).

## Proof idea

By the defining identity of $\kappa$, $\frac{1}{q\beta_{n+1}} = \frac{\kappa}{\beta_n} + \frac{1 - \kappa}{2^*\beta_{n+1}/2}$, so Hölder's (interpolation) inequality gives $\|m\|_{L^{q\beta_{n+1}}} \le \|m\|_{L^{\beta_n}}^{\kappa}\|m\|_{L^{2^*\beta_{n+1}/2}}^{1-\kappa}$, with $0 < \kappa < 1$ from [[Power-Iteration-Exponent-Relations]]. Raising to the power $\beta_{n+1} = \theta\beta_n$ gives the claim.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.2, proof of Lemma 4.14, the Hölder inequality and (4.24), printed p. 42.
2. Differences from the source: the book's Lemma 4.14 is about a smooth nonnegative $m$ on $\mathbb{T}^d$ with $\int m = 1$; (4.24) uses neither smoothness nor the normalization, and the Lean states it for continuous $m \ge 0$ on $\mathbb{R}^d$ over the unit cell, with no periodicity.
3. Vacuity check: $m$ is continuous and $Q$ is bounded, so every integrand (a nonnegative real power of $m$) is integrable on $Q$; no integral is a junk value. Real powers are of nonnegative numbers; the divisions are by $q > 0$ and $d - 2 > 0$. Not trivial: for constant $m = c > 0$ both sides equal $c^{\beta_{n+1}}$, since $\theta\kappa\beta_n + (1-\kappa)\beta_{n+1} = \beta_{n+1}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PowerIteration`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_power_interpolation`, in `PDEBase.FokkerPlanck.PowerIteration`

```lean
PDEBase.FokkerPlanck.fokker_planck_power_interpolation {d : ℕ} {θ q βn βnext κ : ℝ} (hd : 2 < ↑d)
  (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < ↑d / (↑d - 2)) (hβn : 0 < βn) (hβnext : βnext = θ * βn)
  (hκ : κ = (↑d + 2 * q - ↑d * q) / (q * ((θ - 1) * ↑d + 2))) {m : EuclideanSpace ℝ (Fin d) → ℝ}
  (hm_cont : Continuous m) (hm_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m x) :
  (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) ^
      (1 / q) ≤
    (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (θ * κ) *
      (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (m x ^ (βnext / 2)) ^ (2 * ↑d / (↑d - 2))) ^
        (2 * (1 - κ) / (2 * ↑d / (↑d - 2)))
```

**Proof record:** [[Fokker-Planck-Power-Interpolation.proof]]

## Lean dependencies

- [[Torus-Measure]]
<!-- generated:end -->
