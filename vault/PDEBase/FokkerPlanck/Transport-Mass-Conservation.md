---
type: "theorem"
title: "Conservation of mass for the transport equation on the torus"
summary: "A classical spatially periodic solution of the transport equation conserves its integral over the unit cell."
tags: ["pde", "fokker-planck"]
aliases: []
lean: ["PDEBase.FokkerPlanck.transport_mass_conservation"]
challenge: "Challenges.PDEBase.FokkerPlanck.ClassicalBasics"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be continuously differentiable ($C^1$) on $\mathbb{R}^d \times [0, T]$ and [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] in $x$ for every $t \in [0, T]$, and let $m_0 : \mathbb{R}^d \to \mathbb{R}$. Assume that $m(x, 0) = m_0(x)$ for all $x \in \mathbb{R}^d$, and that for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$,
$$
\partial_t m(x, t) + \sum_{i=1}^d \partial_{x_i}\bigl(b_i(x, t)\, m(x, t)\bigr) = 0,
$$
where $\partial_t m(x, t)$ is the time derivative within $[0, T]$ and $\partial_{x_i}$ is the [[Smooth-Periodic-Function|classical coordinate partial derivative]]. Then for every $t \in [0, T]$, integrating with respect to Lebesgue measure over the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
\int_{(0, 1]^d} m(x, t)\,dx = \int_{(0, 1]^d} m_0(x)\,dx.
$$

## Why it matters

Together with [[Transport-Positivity-Preservation]], this shows that classical periodic solutions of the first-order transport equation preserve probability densities on the torus, which is the density-evolution component of first-order mean-field game systems.

## Proof idea

For each $s \in [0, T]$, the flux $y \mapsto b_i(y, s) m(y, s)$ is $C^1$ and $\mathbb{Z}^d$-periodic, so the integral of its $i$th partial derivative over $(0, 1]^d$ vanishes by the box Gauss–Green formula and cancellation on opposite faces. Hence $\int_{(0, 1]^d} \partial_t m(x, s)\,dx = 0$ for every $s \in [0, T]$. Applying the fundamental theorem of calculus in time for each $x$ and exchanging the space and time integrals by Fubini's theorem on $(0, 1]^d \times (0, t]$ yields $\int_{(0, 1]^d} m(x, t)\,dx = \int_{(0, 1]^d} m_0(x)\,dx$.

## Fidelity

This corresponds to Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 4, §4.1, Proposition 4.1 (for the transport equation (4.1) with initial condition (4.3)), printed p. 35.

Differences from the source:
- In the source, the standing setup of §4.1 assumes $m_0 \ge 0$ and $\int_{\mathbb{T}^d} m_0(x)\,dx = 1$, and Proposition 4.1 concludes $\int_{\mathbb{T}^d} m(x, t)\,dx = 1$ for all $t \in [0, T]$. Here neither $m_0 \ge 0$ nor unit normalization is assumed; the theorem states conservation of the general integral, which specializes to $1$ whenever $\int_{(0, 1]^d} m_0(x)\,dx = 1$.
- The source works with smooth functions on $\mathbb{T}^d \times [0, T]$. Here $\mathbb{T}^d$ is modeled by $\mathbb{Z}^d$-periodic functions (`AnalysisBase.Domains.IsPeriodic`) integrated over `AnalysisBase.Domains.euclideanCell d`, and smoothness is relaxed to $C^1$ on $\mathbb{R}^d \times [0, T]$ (`ContDiffOn ℝ 1`). The dimension $d \in \mathbb{N}$ also allows $d = 0$, where the spatial sum is empty and $m$ is constant in $t$.

Vacuity check:
- Because $0 < T$, `Set.Icc 0 T` has `UniqueDiffOn ℝ (Set.Icc 0 T)`, and `ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T)` guarantees that `s ↦ m (x, s)` is $C^1$ on $[0, T]$. Thus `derivWithin` is a genuine derivative (two-sided on $(0, T)$, one-sided at $0$ and $T$), never a junk value.
- For each $t \in [0, T]$, `y ↦ b (y, t) i * m (y, t)` is globally $C^1$ on $\mathbb{R}^d$, so `partialDeriv i` is a genuine classical partial derivative and never defaults to $0$ from non-differentiability.
- Continuity of `x ↦ m (x, t)` and `m₀ = x ↦ m (x, 0)` on the compact closure $[0, 1]^d$ guarantees integrability on `euclideanCell d`, so both Bochner integrals are genuine.
- The hypotheses are satisfiable, e.g. by any constant $m(x, t) = c$ with $b = 0$, or by a traveling wave $m(x, t) = 1 + \sin(2\pi(x_1 - t))$ with $b = e_1$ (for $d \ge 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.ClassicalBasics`

**Lean:** `PDEBase.FokkerPlanck.transport_mass_conservation`, in `PDEBase.FokkerPlanck.ClassicalBasics`

```lean
PDEBase.FokkerPlanck.transport_mass_conservation {d : ℕ} {T : ℝ} (hT : 0 < T)
  {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t))
  (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
  (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t))
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * m (y, t)) x =
          0)
  (hm₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), m (x, 0) = m₀ x) (t : ℝ) :
  t ∈ Set.Icc 0 T →
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m (x, t) =
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₀ x
```

**Proof record:** [[Transport-Mass-Conservation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
