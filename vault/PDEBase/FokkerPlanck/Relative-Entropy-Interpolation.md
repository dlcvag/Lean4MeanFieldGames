---
type: "theorem"
title: "Interpolation between relative entropy and integrability of the reference density"
summary: "For 0 < a < 1, q > 1, p = q/a and r = (q - a)/(1 - a), nonnegative continuous m, θ with ρ = θm satisfy ∫ ρ^q ≤ ∫ θ^p m + ∫ m^r over the unit cell (GPV Lemma 4.24)."
tags: ["analysis", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.relativeEntropy_interpolation_le"]
challenge: "Challenges.PDEBase.FokkerPlanck.RelativeEntropyIntegral"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $0 < a < 1$, $q > 1$, $p = \frac qa$ and $r = \frac{q - a}{1 - a}$. Let $m, \theta : \mathbb{R}^d \to \mathbb{R}$ be continuous and nonnegative, and $\rho = \theta m$. With $Q = (0, 1]^d$ ([[Torus-Measure]]),
$$
\int_Q \rho^q\,dx \le \int_Q \theta^p m\,dx + \int_Q m^r\,dx.
$$

## Why it matters

It converts a bound on the relative entropy $\int\theta^p m$ and on $\int m^r$ into $L^q$ integrability of $\rho$, the step behind [[Relative-Entropy-Lq-Bound]].

## Proof idea

Write $\theta^q m^q = (\theta^p m)^a\,(m^r)^{1-a}$, which holds because $pa = q$ and $a + r(1 - a) = q$. Young's inequality $X^a Y^{1-a} \le aX + (1 - a)Y \le X + Y$ for $X, Y \ge 0$ gives $\rho^q \le \theta^p m + m^r$ pointwise; integrate.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.5, Lemma 4.24 with (4.38)–(4.42), printed p. 47.
2. Differences from the source: the book states $\int\rho^q \le C\int\theta^p m + C\int m^r$ with $q = \frac{pr}{r + p - 1}$ and $r > 1$, for solutions $m > 0$, $\rho$ of (4.31)–(4.33), and proves it by the pointwise inequality (4.40) with $p, r$ given by $a$ through (4.41)–(4.42). The Lean states the result in terms of $a$ through (4.41)–(4.42) (from which (4.38) and $r > 1$ follow), with $C = 1$, for any continuous nonnegative $m, \theta$; no equation, positivity or periodicity is used. The same lemma is formalized on a general measure space in [[Weighted-Ratio-Density-Lp-Bound]], and the registry records its standing assumptions as the deviation `GPV-4-24-STANDING` of `paper_registry/GomesPimentelVoskanyan2016.toml`; here $p = q/a > 1$ and $\theta \ge 0$ hold by hypothesis.
3. Vacuity check: $m$, $\theta$ and $\rho$ are continuous and $Q$ is bounded, so every integrand is integrable on $Q$ and no integral is Lean's junk value $0$; the real powers are of nonnegative numbers; the divisions are by $a > 0$ and $1 - a > 0$. Not trivial: for constants $\theta = m = 1$ it reads $1 \le 2$, and for $m = 1$ it bounds $\int\theta^q$ by $\int\theta^{q/a} + 1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.RelativeEntropyIntegral`

**Lean:** `PDEBase.FokkerPlanck.relativeEntropy_interpolation_le`, in `PDEBase.FokkerPlanck.RelativeEntropyIntegral`

```lean
PDEBase.FokkerPlanck.relativeEntropy_interpolation_le {d : ℕ} {a q p r : ℝ} (ha0 : 0 < a)
  (ha1 : a < 1) (hq : 1 < q) (hp_eq : p = q / a) (hr_eq : r = (q - a) / (1 - a))
  {m ρ θ : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m) (hθ_cont : Continuous θ)
  (hm_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m x)
  (hθ_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ θ x)
  (hρ_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), ρ x = θ x * m x) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, ρ x ^ q ≤
    (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, θ x ^ p * m x) +
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m x ^ r
```

**Proof record:** [[Relative-Entropy-Interpolation.proof]]

## Lean dependencies

- [[Torus-Measure]]
<!-- generated:end -->
