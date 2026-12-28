---
type: "theorem"
title: "Hölder interpolation step for the Fokker–Planck power iteration"
summary: "For d > 2, β_n ≥ 0 and β_{n+1} = (2/d)(β_n + 1), the integral of m^(2β_{n+1}+1) over the unit cell is at most (∫ m^(β_n+1))^(2/d) times the 2/2* power of ∫ (m^((β_{n+1}+1)/2))^(2*), for every continuous m ≥ 0."
tags: ["analysis", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_divergence_holder_step"]
challenge: "Challenges.PDEBase.FokkerPlanck.DivergenceBound"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ with $d > 2$, put $2^* = \frac{2d}{d-2}$, let $\beta_n \ge 0$ and $\beta_{n+1} = \frac{2}{d}(\beta_n + 1)$. Let $m : \mathbb{R}^d \to \mathbb{R}$ be continuous with $m \ge 0$, and let $Q = (0, 1]^d$ be the unit cell ([[Torus-Measure]]). Then
$$
\int_Q m^{2\beta_{n+1}+1}\,dx \le \Bigl(\int_Q m^{\beta_n+1}\,dx\Bigr)^{2/d} \Bigl(\int_Q \bigl(m^{(\beta_{n+1}+1)/2}\bigr)^{2^*}\,dx\Bigr)^{2/2^*}.
$$

## Why it matters

It is the interpolation inequality that closes each step of the iteration in [[Fokker-Planck-Divergence-Bound-Step]]: the $L^{2\beta_{n+1}+1}$ norm, which appears when the divergence term is estimated, is bounded by the norm already controlled at step $n$ and by the Sobolev norm produced by the dissipation in [[Fokker-Planck-Divergence-Power-Identity]].

## Proof idea

Write $m^{2\beta_{n+1}+1} = m^{\frac{2}{d}(\beta_n+1)} \cdot m^{\beta_{n+1}+1}$, which uses $2\beta_{n+1} + 1 = \frac{2}{d}(\beta_n + 1) + \beta_{n+1} + 1$. Hölder's inequality with the conjugate exponents $\frac{d}{2}$ and $\frac{d}{d-2}$ gives the product of $(\int m^{\beta_n+1})^{2/d}$ and $(\int m^{(\beta_{n+1}+1)\frac{d}{d-2}})^{(d-2)/d}$, and $(\beta_{n+1}+1)\frac{d}{d-2} = \frac{\beta_{n+1}+1}{2}\, 2^*$, $\frac{d-2}{d} = \frac{2}{2^*}$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.1, proof of Theorem 4.11, the Hölder inequality with exponent (4.13) and its consequence (4.14), printed pp. 39–40.
2. Differences from the source: the book interpolates $\|m\|_{L^{2\beta_{n+1}+1}}$ between $L^{1+\beta_n}$ and $L^{q_n}$, $q_n = \frac{2^*}{2}(\beta_{n+1}+1)$, with the exponent $\lambda_n$ of (4.13), and uses the induction bound $\|m\|_{L^{1+\beta_n}} \le C$ to get (4.14). The Lean states the inequality before the induction bound is used, with the exponents worked out ($\lambda_n(2\beta_{n+1}+1) = \beta_{n+1}+1$), for any continuous $m \ge 0$ on $\mathbb{R}^d$ rather than a solution on $\mathbb{T}^d$; no periodicity is needed. It is a single Hölder inequality with exponents $d/2$ and $d/(d-2)$.
3. Vacuity check: $m$ is continuous and $Q$ is bounded, so every integrand (a nonnegative real power of $m$) is continuous on $\mathbb{R}^d$ and integrable on $Q$; no integral is Lean's junk value $0$. Real powers of the nonnegative number $m(x)$ and of the nonnegative integrals are the usual ones. No derivative or division by a quantity that can vanish appears ($d - 2 > 0$). The inequality is not trivial: for $m = 2$ and $d = 3$, $\beta_n = 0$, both sides are $2^{7/3}$, so it holds with equality for constants.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.DivergenceBound`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_divergence_holder_step`, in `PDEBase.FokkerPlanck.DivergenceBound`

```lean
PDEBase.FokkerPlanck.fokker_planck_divergence_holder_step {d : ℕ} {βn βnext : ℝ} (hd : 2 < ↑d)
  (hβn : 0 ≤ βn) (hβnext : βnext = 2 / ↑d * (βn + 1)) {m : EuclideanSpace ℝ (Fin d) → ℝ}
  (hm_cont : Continuous m) (hm_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m x) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m x ^ (2 * βnext + 1) ≤
    (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m x ^ (βn + 1)) ^
        (2 / ↑d) *
      (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (m x ^ ((βnext + 1) / 2)) ^ (2 * ↑d / (↑d - 2))) ^
        (2 / (2 * ↑d / (↑d - 2)))
```

**Proof record:** [[Fokker-Planck-Divergence-Holder-Step.proof]]

## Lean dependencies

- [[Torus-Measure]]
<!-- generated:end -->
