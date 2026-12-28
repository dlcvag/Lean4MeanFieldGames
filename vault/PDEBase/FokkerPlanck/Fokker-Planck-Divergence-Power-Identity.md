---
type: "theorem"
title: "Power identity for the Fokker–Planck equation"
summary: "For a positive periodic classical solution of m_t + div(b m) = Δm and β > 0, the integral of m^(β+1) over the unit cell is C1 in time, and its derivative plus (4β/(β+1)) times the Dirichlet energy of m^((β+1)/2) equals -β times the integral of (div b) m^(β+1)."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_divergence_power_identity"]
challenge: "Challenges.PDEBase.FokkerPlanck.DivergenceBound"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$ and $\beta > 0$. Let $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be $C^1$ on $\mathbb{R}^d \times [0, T]$, and for every $t \in [0, T]$ let $m(\cdot, t)$ be $C^2$, $\mathbb{Z}^d$-periodic and strictly positive, and $b(\cdot, t)$ be $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]). Suppose that for all $x$ and $t \in [0, T]$
$$
\partial_t m(x, t) + \sum_{i=1}^d \partial_{x_i}\bigl(b_i(x, t)\, m(x, t)\bigr) = \sum_{i=1}^d \partial_{x_i}^2 m(x, t),
$$
with $\partial_t$ the derivative within $[0, T]$. Let $Q = (0, 1]^d$ be the unit cell ([[Torus-Measure]]). Then $F(s) = \int_Q m(x, s)^{\beta+1}\,dx$ is $C^1$ on $[0, T]$ and for every $t \in [0, T]$, with $F'$ the derivative within $[0, T]$,
$$
F'(t) + \frac{4\beta}{\beta+1}\int_Q \bigl\|\nabla_x \bigl(m(x, t)^{(\beta+1)/2}\bigr)\bigr\|^2\,dx = -\beta \int_Q \Bigl(\sum_{i=1}^d \partial_{x_i} b_i(x, t)\Bigr)\, m(x, t)^{\beta+1}\,dx.
$$

## Why it matters

This is the energy identity behind the $L^p$ iteration of [[Fokker-Planck-Divergence-Integrability]]: the time derivative of a power of $m$ is controlled by the divergence of the drift, and the dissipation term is the $H^1$ seminorm of a power of $m$, which a Sobolev inequality turns into a higher $L^p$ norm.

## Proof idea

Apply [[Fokker-Planck-Entropy-Dissipation]] with $\phi(z) = z^{\beta+1}$, which is $C^2$ on $(0, \infty)$. Its first identity gives $F'(t) + \beta\int_Q (\operatorname{div} b)\, m^{\beta+1} = -\beta(\beta+1)\int_Q m^{\beta-1}\|\nabla m\|^2$, since $m\phi'(m) - \phi(m) = \beta m^{\beta+1}$ and $\phi''(m) = \beta(\beta+1)m^{\beta-1}$. Finally $\nabla(m^{(\beta+1)/2}) = \tfrac{\beta+1}{2} m^{(\beta-1)/2}\nabla m$, so $\beta(\beta+1)m^{\beta-1}\|\nabla m\|^2 = \tfrac{4\beta}{\beta+1}\|\nabla m^{(\beta+1)/2}\|^2$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.1, proof of Theorem 4.11, the identity obtained from Proposition 4.4 with $\varphi(z) = z^{\beta+1}$ and its integrated form (4.15), printed p. 40.
2. Differences from the source:
   - The book writes the identity in the form $\frac{d}{dt}\int m^{\beta+1} = -\beta\int \operatorname{div}(b)\, m^{\beta+1} - \beta(\beta+1)\int m^{\beta-1}|D_x m|^2$ and then integrates it in time to get (4.15) with the term $\frac{4\beta}{\beta+1}\int\int|D_x m^{(\beta+1)/2}|^2$. The Lean states the differential identity with the $\frac{4\beta}{\beta+1}$ form of the dissipation, and $C^1$ regularity of $F$; (4.15) follows by integrating.
   - The book's solution is a positive $C^\infty$ function on $\mathbb{T}^d \times [0, T]$ and $b$ is smooth. The Lean asks $C^{2,1}$ regularity of $m$, $C^1$ regularity of $b$, both on $\mathbb{R}^d \times [0, T]$ and periodic in $x$, and positivity of $m$; no initial condition or normalization is used.
   - The torus is modelled by periodic functions on $\mathbb{R}^d$ and integrals over the unit cell $(0, 1]^d$. The gradient is Mathlib's `gradient` of $x \mapsto m(x, t)^{(\beta+1)/2}$.
3. Vacuity check: $m(\cdot, t) > 0$ and is $C^2$, so $m^{(\beta+1)/2}$ is differentiable and `gradient` is the genuine gradient; $m$ and $b$ are $C^1$ in $x$, so every `partialDeriv` is genuine. The integrands are continuous on $\mathbb{R}^d$ and $Q$ is bounded, so all integrals are of integrable functions, not Lean's junk value $0$. $F$ is proved $C^1$ on $[0, T]$ with $T > 0$, so `derivWithin` is a genuine one-sided or two-sided derivative. The hypotheses are satisfiable ($m = 1$, $b = 0$; then both sides are $0$, and for $b = 0$, $m = 1 + \tfrac12 e^{-4\pi^2 t}\cos(2\pi x_1)$ the identity is nontrivial).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.DivergenceBound`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_divergence_power_identity`, in `PDEBase.FokkerPlanck.DivergenceBound`

```lean
PDEBase.FokkerPlanck.fokker_planck_divergence_power_identity {d : ℕ} {T β : ℝ} (hT : 0 < T)
  (hβ : 0 < β) {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
  (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
  (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => m (x, t))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t))
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
  (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
  (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t))
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * m (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i fun y => m (y, t)) x) :
  ContDiffOn ℝ 1
      (fun s =>
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          m (x, s) ^ (β + 1))
      (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      derivWithin
            (fun s =>
              ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                m (x, s) ^ (β + 1))
            (Set.Icc 0 T) t +
          4 * β / (β + 1) *
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ ((β + 1) / 2)) x‖ ^ 2 =
        -β *
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            (∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i) x) *
              m (x, t) ^ (β + 1)
```

**Proof record:** [[Fokker-Planck-Divergence-Power-Identity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
