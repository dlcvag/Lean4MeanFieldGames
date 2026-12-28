---
type: "theorem"
title: "Equation for the ratio of two Fokker–Planck solutions"
summary: "If m > 0 and ρ = θm solve the same Fokker–Planck equation u_t + div(b u) = Δu, then θ solves θ_t + (b - 2Dm/m)·Dθ = Δθ, and φ(θ) solves the same equation with the extra term -φ''(θ)|Dθ|², in particular for φ(z) = z^p (GPV Lemma 4.22)."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.relativeEntropy_theta_pde", "PDEBase.FokkerPlanck.relativeEntropy_phi_theta_pde", "PDEBase.FokkerPlanck.relativeEntropy_theta_rpow_pde"]
challenge: "Challenges.PDEBase.FokkerPlanck.RelativeEntropy"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $m, \theta : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be $C^2$ and $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be $C^1$ on $\mathbb{R}^d \times [0, T]$, with $m > 0$ there, and let $\rho = \theta m$ on $\mathbb{R}^d \times [0, T]$. Suppose $m$ and $\rho$ both solve
$$
\partial_t u + \sum_{i=1}^d \partial_{x_i}(b_i u) = \sum_{i=1}^d \partial_{x_i}^2 u \quad \text{on } \mathbb{R}^d \times [0, T],
$$
with $\partial_t$ the derivative within $[0, T]$ and $\partial_{x_i}$ the classical coordinate derivative ([[Smooth-Periodic-Function]]). Write $\beta_i = b_i - 2\,\partial_{x_i} m / m$. Then at every $(x, t) \in \mathbb{R}^d \times [0, T]$:

1. (4.34) $\partial_t\theta + \sum_i \beta_i\,\partial_{x_i}\theta = \sum_i \partial_{x_i}^2\theta$;
2. (4.35) for every $\varphi : \mathbb{R} \to \mathbb{R}$ that is $C^2$ near each value $\theta(x, t)$, $(x, t) \in \mathbb{R}^d \times [0, T]$,
$$
\partial_t\varphi(\theta) + \sum_i \beta_i\,\partial_{x_i}\varphi(\theta) = \sum_i \partial_{x_i}^2\varphi(\theta) - \varphi''(\theta)\sum_i(\partial_{x_i}\theta)^2;
$$
3. (4.36) if moreover $\theta > 0$ on $\mathbb{R}^d \times [0, T]$, then for every real $p$
$$
\partial_t(\theta^p) + \sum_i \beta_i\,\partial_{x_i}(\theta^p) = \sum_i \partial_{x_i}^2(\theta^p) - p(p - 1)\theta^{p-2}\sum_i(\partial_{x_i}\theta)^2.
$$

## Why it matters

The ratio $\theta = \rho/m$ of two solutions of the same Fokker–Planck equation solves a drift–diffusion equation without zeroth-order term, so convex functions of it are subsolutions. Integrated against $m$, this gives the monotonicity of the relative entropies $\int \varphi(\theta)\, m$, [[Relative-Entropy-Power-Identity]].

## Proof idea

From $\rho = \theta m$: $\rho_t = \theta_t m + \theta m_t$, $\operatorname{div}(b\rho) = \theta\operatorname{div}(bm) + m\, b \cdot D\theta$ and $\Delta\rho = m\Delta\theta + \theta\Delta m + 2D\theta \cdot Dm$. Subtracting $\theta$ times the equation of $m$ from the equation of $\rho$ and dividing by $m > 0$ gives (4.34). Multiplying (4.34) by $\varphi'(\theta)$ and using the chain rule $\Delta\varphi(\theta) = \varphi'(\theta)\Delta\theta + \varphi''(\theta)|D\theta|^2$ gives (4.35); (4.36) is $\varphi(z) = z^p$, which is $C^2$ near every $z > 0$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.5, (4.31)–(4.33) and Lemma 4.22 with (4.34)–(4.36), printed p. 46.
2. Differences from the source:
   - The book states (4.35) "for any convex function $\varphi$" and (4.36) for $p > 1$. Convexity plays no role in the identity; the Lean asks only that $\varphi$ be $C^2$ near the values of $\theta$, and (4.36) holds for every real $p$ when $\theta > 0$. The extra hypothesis $\theta > 0$ in (4.36) makes $z^p$ smooth at the values of $\theta$, including $1 < p < 2$; the book does not state it.
   - The book's $m$, $\rho$, $b$ are smooth on $\mathbb{T}^d \times [0, T]$. The Lean asks $C^2$ for $m$ and $\theta$ and $C^1$ for $b$ on $\mathbb{R}^d \times [0, T]$ and uses no periodicity: the identities are pointwise.
3. Vacuity check: $m$ and $\theta$ are $C^2$ on $\mathbb{R}^d \times [0, T]$ and $\rho$ agrees with $\theta m$ there, so the time derivatives within $[0, T]$ and the first and second coordinate derivatives in $x$ at $(x, t)$ with $t \in [0, T]$ are genuine; the division is by $m > 0$; $\varphi''$ is a genuine second derivative since $\varphi$ is $C^2$ near $\theta(x, t)$. The hypotheses are satisfiable ($m = 1$, $b = 0$ and $\theta$ any $C^2$ solution of the heat equation, for example $\theta(x, t) = 2 + e^{-t}\cos x_1$ when $d \ge 1$), and the conclusions are nontrivial PDEs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.RelativeEntropy`

**Lean:** `PDEBase.FokkerPlanck.relativeEntropy_theta_pde`, in `PDEBase.FokkerPlanck.RelativeEntropy`

```lean
PDEBase.FokkerPlanck.relativeEntropy_theta_pde {d : ℕ} {T : ℝ} (hT : 0 < T)
  {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
  (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
  (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
  (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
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
  (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
  t ∈ Set.Icc 0 T →
    derivWithin (fun s => θ (x, s)) (Set.Icc 0 T) t +
        ∑ i,
          ((b (x, t)).ofLp i -
              2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
            AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x =
      ∑ i,
        AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => θ (z, t)) y) x
```

**Proof record:** [[Relative-Entropy-Ratio-Equation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
