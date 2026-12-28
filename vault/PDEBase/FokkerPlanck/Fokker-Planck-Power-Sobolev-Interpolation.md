---
type: "theorem"
title: "Sobolev interpolation bound for powers of a density"
summary: "Under the hypotheses of the Hölder step (4.24) and a Sobolev inequality for m^{β_{n+1}/2} with constant C_S, ‖m^{β_{n+1}}‖_{L^q} ≤ C_S^{1-κ} (∫ m^{β_n})^{θκ} (1 + (∫ |D(m^{β_{n+1}/2})|²)^{1-κ}) (GPV Lemma 4.14)."
tags: ["analysis", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_power_sobolev_interpolation"]
challenge: "Challenges.PDEBase.FokkerPlanck.PowerIteration"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d, 2^*, \theta, q, \beta_n, \beta_{n+1}, \kappa$ be as in [[Fokker-Planck-Power-Interpolation]], let $C_S > 0$, and let $m : \mathbb{R}^d \to \mathbb{R}$ be continuous with $m \ge 0$. Put $f = m^{\beta_{n+1}/2}$ and $Q = (0, 1]^d$ ([[Torus-Measure]]). Suppose that $f$ is differentiable on $\mathbb{R}^d$, with classical gradient $\nabla f$, that $\|\nabla f\|^2$ is integrable on $Q$, so that $\int_Q \|\nabla f\|^2dx$ is a finite energy, and that
$$
\Bigl(\int_Q f^{2^*}dx\Bigr)^{2/2^*} \le C_S\Bigl(\int_Q \|\nabla f\|^2dx + 1\Bigr).
$$
Then
$$
\Bigl(\int_Q \bigl(m^{\beta_{n+1}}\bigr)^q dx\Bigr)^{1/q} \le C_S^{1-\kappa}\Bigl(\int_Q m^{\beta_n}dx\Bigr)^{\theta\kappa}\Bigl(1 + \Bigl(\int_Q \|\nabla f\|^2dx\Bigr)^{1-\kappa}\Bigr).
$$

## Why it matters

Combined with [[Fokker-Planck-Power-Differential-Inequality]] it bounds the growth of $\int m^{\beta_{n+1}}$ in terms of $\int m^{\beta_n}$ and the drift, the step of GPV's polynomial iteration (Proposition 4.15) for subquadratic mean-field games.

## Proof idea

By [[Fokker-Planck-Power-Interpolation]] it suffices to bound $(\int_Q f^{2^*})^{2(1-\kappa)/2^*}$, the $(1 - \kappa)$-th power of the left side of the hypothesis. Raise the hypothesis to the power $1 - \kappa \in (0, 1)$ and use $(a + b)^{1-\kappa} \le a^{1-\kappa} + b^{1-\kappa}$ for $a, b \ge 0$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.2, Lemma 4.14, with (4.24) and (4.25), printed p. 42.
2. Differences from the source:
   - **The Sobolev inequality is a hypothesis.** The book obtains (4.25) from Proposition 4.10 and $\int m = 1$. The Lean assumes the inequality for $f = m^{\beta_{n+1}/2}$ with constant $C_S$ (the form Proposition 4.10 takes for this $f$ when $\int m = 1$) and does not assume $\int m = 1$. Proposition 4.10 is proved separately as [[Torus-Sobolev-Subquadratic-Power-Bound]], in the setting of the torus Sobolev space; it is not used here.
   - The book's constant $C$ is unspecified; the Lean's is $C_S^{1-\kappa}$.
   - The book takes $m$ smooth on $\mathbb{T}^d$; the Lean takes $m$ continuous and nonnegative on $\mathbb{R}^d$, with integrals over the unit cell, and asks only what makes the energy $\int_Q \|\nabla f\|^2$ meaningful: $f = m^{\beta_{n+1}/2}$ differentiable (`hf_diff`) and $\|\nabla f\|^2$ integrable on $Q$ (`hf_grad`). Both hold for the book's smooth positive densities ($f$ is then $C^1$, and a continuous function is integrable on the bounded cell); Proposition 4.15 (`fokker_planck_power_iteration`) supplies them so from $m > 0$ and $m(\cdot, t) \in C^2$. The proof uses neither: they are there so that the Statement, read as mathematics, is the book's.
3. Vacuity check: with `hf_diff`, Mathlib's `gradient` of $f$ is the classical gradient, and with `hf_grad` the Bochner integral of $\|\nabla f\|^2$ is the genuine (finite) energy, not the junk value $0$ of a nonintegrable function. The other integrands are continuous on the bounded cell. Satisfiable: for $m = 1$ the hypothesis holds when $C_S \ge 1$ and both sides of the conclusion are explicit numbers ($1 \le C_S^{1-\kappa}$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PowerIteration`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_power_sobolev_interpolation`, in `PDEBase.FokkerPlanck.PowerIteration`

```lean
PDEBase.FokkerPlanck.fokker_planck_power_sobolev_interpolation {d : ℕ} {θ q βn βnext κ C_S : ℝ}
  (hd : 2 < ↑d) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < ↑d / (↑d - 2)) (hβn : 0 < βn)
  (hβnext : βnext = θ * βn) (hκ : κ = (↑d + 2 * q - ↑d * q) / (q * ((θ - 1) * ↑d + 2)))
  (hCS : 0 < C_S) {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m)
  (hm_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m x)
  (hf_diff : Differentiable ℝ fun y => m y ^ (βnext / 2))
  (hf_grad :
    MeasureTheory.IntegrableOn (fun x => ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2)
      (AnalysisBase.Domains.euclideanCell d) MeasureTheory.volume)
  (hsob :
    (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (m x ^ (βnext / 2)) ^ (2 * ↑d / (↑d - 2))) ^
        (2 / (2 * ↑d / (↑d - 2))) ≤
      C_S *
        ((∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) +
          1)) :
  (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) ^
      (1 / q) ≤
    C_S ^ (1 - κ) *
        (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^
          (θ * κ) *
      (1 +
        (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) ^
          (1 - κ))
```

**Proof record:** [[Fokker-Planck-Power-Sobolev-Interpolation.proof]]

## Lean dependencies

- [[Torus-Measure]]
<!-- generated:end -->
