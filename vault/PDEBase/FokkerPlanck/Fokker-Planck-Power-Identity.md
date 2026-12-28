---
type: "theorem"
title: "Power identity for the Fokker–Planck equation, drift form"
summary: "For a positive periodic classical solution of m_t + div(b m) = Δm and β > 1, ∫ m^β over the unit cell is C1 in time with derivative β(β-1) ∫ m^(β-1) ⟨Dm, b⟩ - (4(β-1)/β) ∫ |D(m^(β/2))|²."
tags: ["pde", "fokker-planck", "entropy"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_power_identity"]
challenge: "Challenges.PDEBase.FokkerPlanck.PowerIteration"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, $\beta > 1$, and let $m > 0$ and $b$ be as in [[Fokker-Planck-Entropy-Dissipation]] ($C^1$ on $\mathbb{R}^d \times [0, T]$, $m(\cdot, t)$ of class $C^2$, both $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]) in $x$, solving $\partial_t m + \operatorname{div}(b m) = \Delta m$ classically on $\mathbb{R}^d \times [0, T]$). Let $Q = (0, 1]^d$ ([[Torus-Measure]]). Then $F(s) = \int_Q m(x, s)^\beta\,dx$ is $C^1$ on $[0, T]$, and for every $t \in [0, T]$, with $F'$ the derivative within $[0, T]$,
$$
F'(t) = \beta(\beta - 1)\int_Q m(x, t)^{\beta - 1}\,\langle \nabla_x m(x, t), b(x, t)\rangle\,dx - \frac{4(\beta - 1)}{\beta}\int_Q \bigl\|\nabla_x\bigl(m(x, t)^{\beta/2}\bigr)\bigr\|^2\,dx.
$$

## Why it matters

This is the identity from which GPV derive Proposition 4.12, [[Fokker-Planck-Power-Differential-Inequality]], the first step of the polynomial estimates for the Fokker–Planck equation in terms of norms of the drift. It is the drift form of the identity, as opposed to the divergence form [[Fokker-Planck-Divergence-Power-Identity]].

## Proof idea

The second identity of [[Fokker-Planck-Entropy-Dissipation]] with $\phi(z) = z^\beta$ gives $F'(t) = \int_Q m\phi''(m)\langle\nabla m, b\rangle - \int_Q \phi''(m)\|\nabla m\|^2$, with $m\phi''(m) = \beta(\beta - 1)m^{\beta-1}$. The dissipation term is rewritten with $\nabla(m^{\beta/2}) = \frac\beta2 m^{\beta/2 - 1}\nabla m$, so $\beta(\beta - 1)m^{\beta - 2}\|\nabla m\|^2 = \frac{4(\beta-1)}{\beta}\|\nabla m^{\beta/2}\|^2$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.2, the first display in the proof of Proposition 4.12 (Proposition 4.4 with $\varphi(z) = z^\beta$), printed p. 41.
2. Differences from the source: the book writes the dissipation as $\beta(\beta - 1)\int m^{\beta - 2}|Dm|^2$; the Lean writes the equal quantity $\frac{4(\beta-1)}{\beta}\int|D(m^{\beta/2})|^2$, and adds that $F$ is $C^1$. The book's solution is smooth on $\mathbb{T}^d \times [0, T]$; the Lean asks $C^{2,1}$ regularity of $m$, $C^1$ of $b$, periodicity and positivity, on $\mathbb{R}^d \times [0, T]$ with integrals over the unit cell. Gradients are Mathlib's `gradient`, and $\langle\cdot, \cdot\rangle$ the Euclidean inner product.
3. Vacuity check: $m(\cdot, t) > 0$ is $C^2$, so $m^{\beta - 1}$, $m^{\beta/2}$ and their gradients are genuine; the integrands are continuous on $\mathbb{R}^d$ and $Q$ is bounded, so no integral is a junk value. $F$ is proved $C^1$ on $[0, T]$, $T > 0$, so `derivWithin` is a genuine derivative. Satisfiable: $m = 1$, $b = 0$ (both sides $0$), and the heat-equation solution $m = 1 + \tfrac12 e^{-4\pi^2 t}\cos(2\pi x_1)$, $b = 0$ (a nonzero dissipation).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PowerIteration`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_power_identity`, in `PDEBase.FokkerPlanck.PowerIteration`

```lean
PDEBase.FokkerPlanck.fokker_planck_power_identity {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 1 < β)
  {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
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
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
      (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      derivWithin
          (fun s =>
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
          (Set.Icc 0 T) t =
        (β * (β - 1) *
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) -
          4 * (β - 1) / β *
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2
```

**Proof record:** [[Fokker-Planck-Power-Identity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
