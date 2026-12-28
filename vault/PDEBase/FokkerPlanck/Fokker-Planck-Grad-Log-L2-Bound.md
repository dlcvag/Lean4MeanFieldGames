---
type: "theorem"
title: "Integrated logarithmic gradient L^2 bound for Fokker–Planck"
summary: "Integrating the logarithmic entropy dissipation inequality bounds the space-time L^2 norm of the gradient of ln m by the L^2 norm of the drift and a constant depending on a positive lower bound for m_0."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_grad_log_l2_bound"]
challenge: "Challenges.PDEBase.FokkerPlanck.EntropyDissipation"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

For every $\gamma > 0$, there exist constants $C > 0$ and $C_\gamma > 0$ (depending only on $\gamma$) such that for every $d \in \mathbb{N}$, every $T > 0$, and all functions $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$, and $m_0 : \mathbb{R}^d \to \mathbb{R}$ such that $m$ and $b$ are continuously differentiable on $\mathbb{R}^d \times [0, T]$, for every $t \in [0, T]$ the slice $x \mapsto m(x, t)$ is twice continuously differentiable on $\mathbb{R}^d$, $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]), and strictly positive ($m(x, t) > 0$ for all $x \in \mathbb{R}^d$), for every $t \in [0, T]$ the slice $x \mapsto b(x, t)$ is $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]), and for every $x \in \mathbb{R}^d$ and $t \in [0, T]$ the Fokker–Planck equation
$$
\partial_t m(x, t) + \sum_{i=1}^d \partial_{x_i}\bigl(b_i(x, t)\,m(x, t)\bigr) = \sum_{i=1}^d \partial_{x_i}^2 m(x, t)
$$
holds (where $\partial_t$ is the derivative within $[0, T]$ and $\partial_{x_i}$ is the $i$-th spatial coordinate partial derivative, [[Smooth-Periodic-Function]]), if moreover $m(x, 0) = m_0(x)$ for all $x \in \mathbb{R}^d$, $\int_{(0, 1]^d} m_0(x)\,dx = 1$ over the half-open unit cell $(0, 1]^d$ ([[Torus-Measure]]), and $m_0(x) > \gamma$ for all $x \in \mathbb{R}^d$, then
$$
\int_0^T \int_{(0, 1]^d} \lVert \nabla_x \ln m(x, t) \rVert^2\,dx\,dt \le C \int_0^T \int_{(0, 1]^d} \lVert b(x, t) \rVert^2\,dx\,dt + C_\gamma.
$$

## Why it matters

This corollary is a foundational a priori estimate for time-dependent mean-field game systems: whenever the drift $b$ is controlled in $L^2(\mathbb{T}^d \times [0, T])$ and the initial probability density $m_0$ is bounded strictly away from zero, $\nabla_x \ln m$ is controlled in $L^2(\mathbb{T}^d \times [0, T])$, independent of the time horizon $T$.

## Proof idea

Integrate the logarithmic differential inequality of [[Fokker-Planck-Log-Entropy-Dissipation]] over $t \in [0, T]$ using the fundamental theorem of calculus for the $C^1$ function $t \mapsto \int_{(0, 1]^d} \ln m(x, t)\,dx$. Conservation of mass $\int_{(0, 1]^d} m(x, T)\,dx = \int_{(0, 1]^d} m_0(x)\,dx = 1$ (obtained by applying [[Fokker-Planck-Entropy-Dissipation]] to $\phi(z) = z$) together with $\ln z \le z - 1$ gives $\int_{(0, 1]^d} \ln m(x, T)\,dx \le 0$. Meanwhile, $m_0 > \gamma > 0$ gives $\int_{(0, 1]^d} \ln m(x, 0)\,dx \ge \ln \gamma$. Rearranging and dividing by $c > 0$ yields the bound with $C = C_0 / c_0$ and $C_\gamma = (\lvert \ln \gamma \rvert + 1) / c_0$.

## Fidelity

This is Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Chapter 4, §4.2, Corollary 4.6, inequality (4.10), printed p. 37.

- **Quantification of $C$:** Both $C > 0$ and $C_\gamma > 0$ are quantified after $\gamma > 0$ and before $d$, $T$, $m$, $b$, $m_0$, so the statement allows $C$ to depend on $\gamma$ (even though the proof supplies the universal value $C = 2$). In `GPV`, $C$ is implicitly independent of $\gamma$.
- **Regularity and torus model:** As in [[Fokker-Planck-Entropy-Dissipation]], smoothness on $\mathbb{T}^d \times [0, T]$ is formalized via `ContDiffOn ℝ 1`, spatial `ContDiff ℝ 2`, `AnalysisBase.Domains.IsPeriodic`, and integrals over `AnalysisBase.Domains.euclideanCell d`, with $d = 0$ allowed.
- **Vacuity check:** Note that for $\gamma \ge 1$, the hypotheses $\int_{(0, 1]^d} m_0 = 1$ and $m_0(x) > \gamma$ everywhere are incompatible for continuous $m_0$ (since the unit cell has volume $1$), so the inner universal quantifier is vacuously satisfied when $\gamma \ge 1$; this mirrors `GPV` Corollary 4.6, which states $m_0 > \gamma > 0$ and $\int_{\mathbb{T}^d} m_0 = 1$ without writing $\gamma < 1$. For every $0 < \gamma < 1$, the hypotheses are satisfiable (for example, $m \equiv 1$, $m_0 \equiv 1$, $b \equiv 0$). All derivatives and integrals are non-vacuous: $0 < T$ and $m > 0$ ensure genuine classical derivatives and smooth $\ln m$, all spatial integrands are continuous on $\mathbb{R}^d$, and the resulting functions of $t$ are continuous on $[0, T]$ and hence genuinely interval-integrable on $[0, T]$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.EntropyDissipation`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_grad_log_l2_bound`, in `PDEBase.FokkerPlanck.EntropyDissipation`

```lean
PDEBase.FokkerPlanck.fokker_planck_grad_log_l2_bound {γ : ℝ} (hγ : 0 < γ) :
  ∃ C > 0,
    ∃ Cγ > 0,
      ∀ {d : ℕ} {T : ℝ},
        0 < T →
          ∀ {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
            {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
            {m₀ : EuclideanSpace ℝ (Fin d) → ℝ},
            ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
              (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => m (x, t)) →
                (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t)) →
                  (∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
                    ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
                      (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t)) →
                        (∀ (x : EuclideanSpace ℝ (Fin d)),
                            ∀ t ∈ Set.Icc 0 T,
                              derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
                                  ∑ i,
                                    AnalysisBase.Domains.partialDeriv i
                                      (fun y => (b (y, t)).ofLp i * m (y, t)) x =
                                ∑ i,
                                  AnalysisBase.Domains.partialDeriv i
                                    (AnalysisBase.Domains.partialDeriv i fun y => m (y, t)) x) →
                          (∀ (x : EuclideanSpace ℝ (Fin d)), m (x, 0) = m₀ x) →
                            ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                  AnalysisBase.Domains.euclideanCell d, m₀ x =
                                1 →
                              (∀ (x : EuclideanSpace ℝ (Fin d)), γ < m₀ x) →
                                ∫ (t : ℝ) in 0..T,
                                    ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                      AnalysisBase.Domains.euclideanCell d,
                                      ‖gradient (fun y => Real.log (m (y, t))) x‖ ^ 2 ≤
                                  (C *
                                      ∫ (t : ℝ) in 0..T,
                                        ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                          AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2) +
                                    Cγ
```

**Proof record:** [[Fokker-Planck-Grad-Log-L2-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
