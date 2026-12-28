---
type: "theorem"
title: "Dissipation of power relative entropies for the Fokker–Planck equation"
summary: "If m > 0 and ρ = θm (θ > 0) are periodic C2 solutions of the same Fokker–Planck equation and p > 1, then ∫ θ^p m at time t equals its initial value minus (4(p-1)/p) ∫_0^t ∫ |D(θ^(p/2))|² m; in particular it does not increase (GPV Lemma 4.23)."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.relativeEntropy_rpow_integral_identity", "PDEBase.FokkerPlanck.relativeEntropy_rpow_integral_le"]
challenge: "Challenges.PDEBase.FokkerPlanck.RelativeEntropyIntegral"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$ and $p > 1$. Let $m, \theta$ be $C^2$ and $b$ be $C^1$ on $\mathbb{R}^d \times [0, T]$, all three $\mathbb{Z}^d$-periodic in $x$ for each $t \in [0, T]$ ([[Smooth-Periodic-Function]]), with $m > 0$ and $\theta > 0$ there. Let $\rho = \theta m$ on $\mathbb{R}^d \times [0, T]$, and suppose $m$ and $\rho$ both solve $\partial_t u + \operatorname{div}(b u) = \Delta u$ classically there, as in [[Relative-Entropy-Ratio-Equation]]. Let $Q = (0, 1]^d$ ([[Torus-Measure]]). Then for every $t \in [0, T]$
$$
\int_Q \theta(x, t)^p m(x, t)\,dx - \int_Q \theta(x, 0)^p m(x, 0)\,dx = -\frac{4(p-1)}{p}\int_{(0, t]}\int_Q \sum_{i=1}^d \bigl(\partial_{x_i}\theta(x, s)^{p/2}\bigr)^2\, m(x, s)\,dx\,ds,
$$
and consequently $\int_Q \theta(x, t)^p m(x, t)\,dx \le \int_Q \theta(x, 0)^p m(x, 0)\,dx$.

## Why it matters

The $p$-relative entropy of $\rho$ with respect to $m$ is a Lyapunov functional of the Fokker–Planck flow. With [[Relative-Entropy-Interpolation]] it transfers integrability from one solution $m$ to another $\rho$, [[Relative-Entropy-Lq-Bound]].

## Proof idea

Multiply (4.36) of [[Relative-Entropy-Ratio-Equation]] by $m$ and the equation of $m$ by $\theta^p$ and add: $\partial_t(\theta^p m) = -\operatorname{div}(b\,\theta^p m) + \Delta(\theta^p m) - p(p-1)\theta^{p-2}|D\theta|^2 m$, where the terms with $Dm$ combine into $\Delta(\theta^p m)$. Integrated over the unit cell, the divergence and the Laplacian of periodic $C^1$ functions vanish, and $p(p-1)\theta^{p-2}|D\theta|^2 = \frac{4(p-1)}{p}|D\theta^{p/2}|^2$. Integrating in time gives the identity, whose right side is $\le 0$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.5, Lemma 4.23, (4.37), printed p. 47.
2. Differences from the source:
   - The book states the differential identity $\frac{d}{dt}\int\theta^p m = -C_p\int|D\theta^{p/2}|^2 m$ "for some constant $C_p > 0$". The Lean states it integrated in time, from $0$ to $t$, with $C_p = \frac{4(p-1)}{p}$, and adds the monotonicity consequence.
   - The book's Lemma 4.23 has $p$ implicit (from (4.36), $p > 1$) and no positivity of $\theta$; the Lean assumes $\theta > 0$ so that $\theta^p$ and $\theta^{p/2}$ are $C^2$ for every $p > 1$.
   - Regularity is $C^2$ for $m$, $\theta$ and $C^1$ for $b$, with periodicity, instead of smooth functions on $\mathbb{T}^d \times [0, T]$; the torus is the unit cell.
3. Vacuity check: $\theta > 0$ is $C^2$, so $\theta^{p/2}$ has a genuine coordinate derivative; all integrands are continuous on $\mathbb{R}^d \times [0, T]$, so the cell integrals are finite and continuous in $s$, and the time integral over $(0, t]$ is of an integrable function; none is a junk value. Satisfiable: $m = 1$, $b = 0$, $\theta = 2 + e^{-4\pi^2 t}\cos(2\pi x_1)$ (periodic, positive, solving the heat equation), for which both sides are negative for $t > 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.RelativeEntropyIntegral`

**Lean:** `PDEBase.FokkerPlanck.relativeEntropy_rpow_integral_identity`, in `PDEBase.FokkerPlanck.RelativeEntropyIntegral`

```lean
PDEBase.FokkerPlanck.relativeEntropy_rpow_integral_identity {d : ℕ} {T p : ℝ} (hT : 0 < T)
  (hp : 1 < p) {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
  (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
  (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
  (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t))
  (hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => θ (x, t))
  (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t))
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
  (hθ_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t))
  (hρ_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t))
  (hm_pde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * m (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x)
  (hρ_pde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * ρ (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x)
  (t : ℝ) :
  t ∈ Set.Icc 0 T →
    (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          θ (x, t) ^ p * m (x, t)) -
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          θ (x, 0) ^ p * m (x, 0) =
      -(4 * (p - 1) / p) *
        ∫ (s : ℝ) in Set.Ioc 0 t,
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            (∑ i, AnalysisBase.Domains.partialDeriv i (fun y => θ (y, s) ^ (p / 2)) x ^ 2) *
              m (x, s)
```

**Proof record:** [[Relative-Entropy-Power-Identity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
