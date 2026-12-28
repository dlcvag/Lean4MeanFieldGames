---
type: "theorem"
title: "Conservation of mass for the Fokker–Planck equation on the torus"
summary: "A classical spatially periodic solution of the Fokker–Planck equation conserves its integral over the unit cell."
tags: ["pde", "fokker-planck"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_mass_conservation"]
challenge: "Challenges.PDEBase.FokkerPlanck.ClassicalBasics"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be continuously differentiable ($C^1$) on $\mathbb{R}^d \times [0, T]$, with $x \mapsto m(x, t)$ twice continuously differentiable ($C^2$) on $\mathbb{R}^d$ and [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for every $t \in [0, T]$. Let $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be $C^1$ on $\mathbb{R}^d \times [0, T]$ and [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] in $x$ for every $t \in [0, T]$, and let $m_0 : \mathbb{R}^d \to \mathbb{R}$. Assume that $m(x, 0) = m_0(x)$ for all $x \in \mathbb{R}^d$, and that for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$,
$$
\partial_t m(x, t) + \sum_{i=1}^d \partial_{x_i}\bigl(b_i(x, t)\, m(x, t)\bigr) = \sum_{i=1}^d \partial_{x_i}^2 m(x, t),
$$
where $\partial_t m(x, t)$ is the time derivative within $[0, T]$ and $\partial_{x_i}$ is the [[Smooth-Periodic-Function|classical coordinate partial derivative]]. Then for every $t \in [0, T]$, integrating with respect to Lebesgue measure over the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
\int_{(0, 1]^d} m(x, t)\,dx = \int_{(0, 1]^d} m_0(x)\,dx.
$$

## Why it matters

Together with [[Fokker-Planck-Positivity-Preservation]], this ensures that classical periodic solutions of the second-order Fokker–Planck equation remain probability densities over time, which is fundamental to second-order time-dependent mean-field games.

## Proof idea

For each $s \in [0, T]$ and each coordinate $i$, both $y \mapsto b_i(y, s) m(y, s)$ and $y \mapsto \partial_{x_i} m(y, s)$ are $C^1$ and $\mathbb{Z}^d$-periodic, so their $i$th partial derivatives integrate to $0$ over $(0, 1]^d$ by the box Gauss–Green formula and periodic face cancellation. Hence $\int_{(0, 1]^d} \partial_t m(x, s)\,dx = 0$ for all $s \in [0, T]$. Combining the fundamental theorem of calculus in time with Fubini's theorem on $(0, 1]^d \times (0, t]$ yields $\int_{(0, 1]^d} m(x, t)\,dx = \int_{(0, 1]^d} m_0(x)\,dx$.

## Fidelity

This corresponds to Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 4, §4.1, Proposition 4.1 (for the Fokker–Planck equation (4.2) with initial condition (4.3)), printed p. 35.

Differences from the source:
- In the source, the standing setup of §4.1 assumes $m_0 \ge 0$ and $\int_{\mathbb{T}^d} m_0(x)\,dx = 1$, and Proposition 4.1 concludes $\int_{\mathbb{T}^d} m(x, t)\,dx = 1$ for all $t \in [0, T]$. Here neither $m_0 \ge 0$ nor unit normalization is assumed; the theorem states conservation of the general integral, which immediately specializes to $1$ when $\int_{(0, 1]^d} m_0(x)\,dx = 1$.
- Smoothness on $\mathbb{T}^d \times [0, T]$ is formalized as parabolic $C^{2,1}$ regularity (`ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T)` together with `∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))`), and $\mathbb{T}^d$ is modeled by $\mathbb{Z}^d$-periodic functions (`AnalysisBase.Domains.IsPeriodic`) integrated over `AnalysisBase.Domains.euclideanCell d`. The dimension $d \in \mathbb{N}$ also allows $d = 0$, where both spatial sums are empty and $m$ is constant in $t$.

Vacuity check:
- Because $0 < T$, `Set.Icc 0 T` satisfies `UniqueDiffOn ℝ (Set.Icc 0 T)` and `ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T)` ensures `s ↦ m (x, s)` is $C^1$ on $[0, T]$, so `derivWithin` is a genuine derivative.
- For each $t \in [0, T]$, `y ↦ b (y, t) i * m (y, t)` is $C^1$ and `y ↦ m (y, t)` is $C^2$ on $\mathbb{R}^d$, so both `partialDeriv i (fun y => b (y, t) i * m (y, t))` and `partialDeriv i (partialDeriv i (fun y => m (y, t)))` are genuine classical derivatives and never take junk values.
- Continuity of `x ↦ m (x, t)` and `m₀ = x ↦ m (x, 0)` ensures integrability on `euclideanCell d`, so both Bochner integrals are genuine.
- The hypotheses are satisfiable, e.g. by any constant $m(x, t) = c$ with $b = 0$, or by $m(x, t) = 1 + e^{-4\pi^2 t}\cos(2\pi x_1)$ with $b = 0$ (for $d \ge 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.ClassicalBasics`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_mass_conservation`, in `PDEBase.FokkerPlanck.ClassicalBasics`

```lean
PDEBase.FokkerPlanck.fokker_planck_mass_conservation {d : ℕ} {T : ℝ} (hT : 0 < T)
  {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
  (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => m (x, t))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => m (x, t))
  (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
  (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t))
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * m (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i fun y => m (y, t)) x)
  (hm₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), m (x, 0) = m₀ x) (t : ℝ) :
  t ∈ Set.Icc 0 T →
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m (x, t) =
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₀ x
```

**Proof record:** [[Fokker-Planck-Mass-Conservation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
