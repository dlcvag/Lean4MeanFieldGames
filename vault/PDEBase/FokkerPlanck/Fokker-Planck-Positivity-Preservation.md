---
type: "theorem"
title: "Positivity preservation for the Fokker–Planck equation on the torus"
summary: "A classical spatially periodic solution of the Fokker–Planck equation with nonnegative initial data remains nonnegative."
tags: ["pde", "fokker-planck"]
aliases: []
lean: ["PDEBase.FokkerPlanck.fokker_planck_nonneg"]
challenge: "Challenges.PDEBase.FokkerPlanck.ClassicalBasics"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be continuously differentiable ($C^1$) on $\mathbb{R}^d \times [0, T]$, with $x \mapsto m(x, t)$ twice continuously differentiable ($C^2$) on $\mathbb{R}^d$ and [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for every $t \in [0, T]$. Let $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be $C^1$ on $\mathbb{R}^d \times [0, T]$ and [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] in $x$ for every $t \in [0, T]$, and let $m_0 : \mathbb{R}^d \to \mathbb{R}$ satisfy $m_0(x) \ge 0$ for all $x \in \mathbb{R}^d$. Assume that $m(x, 0) = m_0(x)$ for all $x \in \mathbb{R}^d$, and that for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$,
$$
\partial_t m(x, t) + \sum_{i=1}^d \partial_{x_i}\bigl(b_i(x, t)\, m(x, t)\bigr) = \sum_{i=1}^d \partial_{x_i}^2 m(x, t),
$$
where $\partial_t m(x, t)$ is the time derivative within $[0, T]$ and $\partial_{x_i}$ is the [[Smooth-Periodic-Function|classical coordinate partial derivative]]. Then $m(x, t) \ge 0$ for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$.

## Why it matters

Along with [[Fokker-Planck-Mass-Conservation]], this guarantees that classical periodic solutions of the second-order Fokker–Planck equation preserve nonnegativity of population densities in second-order mean-field games.

## Proof idea

Let $c(x, t) = \sum_{i=1}^d \partial_{x_i} b_i(x, t)$ and choose $\lambda = \max(M, 0) + 1$ where $\lvert c \rvert \le M$ on the compact set $K = [0, 1]^d \times [0, T]$. By continuity and spatial periodicity, $w(x, t) = e^{-\lambda t} m(x, t)$ attains its global minimum on $\mathbb{R}^d \times [0, T]$ at some $(x_0, t_0) \in K$. If $m$ were negative anywhere, then $w(x_0, t_0) < 0$, forcing $t_0 \in (0, T]$ (since $m_0 \ge 0$) and $m(x_0, t_0) < 0$. At the spatial minimum $x_0$, every first spatial derivative $\partial_{x_i} m(x_0, t_0)$ vanishes and every second spatial derivative $\partial_{x_i}^2 m(x_0, t_0)$ is nonnegative, so the Fokker–Planck equation gives $\partial_t m(x_0, t_0) + c(x_0, t_0) m(x_0, t_0) \ge 0$. Meanwhile, minimality of $w$ in time gives $\partial_t m(x_0, t_0) \le \lambda m(x_0, t_0)$, yielding $0 \le (\lambda + c(x_0, t_0)) m(x_0, t_0) < 0$, a contradiction.

## Fidelity

This corresponds to Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 4, §4.1, Proposition 4.3 (for the Fokker–Planck equation (4.2) with initial condition (4.3)), printed p. 36 (the proposition is not an equation; the identity (4.6) printed there belongs to Proposition 4.4).

Differences from the source:
- As in [[Transport-Positivity-Preservation]], "positivity preservation" in the source means preservation of nonnegativity ($m_0 \ge 0 \implies m \ge 0$, Proposition 4.3 on printed p. 36), and unit normalization $\int_{\mathbb{T}^d} m_0 = 1$ from the chapter setup is omitted as unnecessary.
- The source outlines an adjoint-equation duality argument assuming existence of smooth solutions to a backward linear PDE. The Lean proof establishes the conclusion directly for every $C^{2,1}$ spatially periodic solution via an exponential-shift parabolic minimum principle.
- Smoothness on $\mathbb{T}^d \times [0, T]$ is formalized as $C^{2,1}$ regularity (`ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T)` together with `∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))`) and spatial periodicity (`AnalysisBase.Domains.IsPeriodic`), and $d \in \mathbb{N}$ allows $d = 0$. Spatial periodicity of $b$ (`hb_per`) is kept as a hypothesis to match the torus setting of the source, although the minimum-principle proof does not use it.

Vacuity check:
- Because $0 < T$ and `ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T)`, `derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t` is a genuine derivative at every $t \in [0, T]$.
- For each $t \in [0, T]$, `y ↦ b (y, t) i * m (y, t)` is $C^1$ and `y ↦ m (y, t)` is $C^2$ on $\mathbb{R}^d$, so both first and second `partialDeriv` expressions are genuine classical derivatives and never default to $0$ from non-differentiability.
- No integrals or divisions appear in the statement.
- The hypotheses are satisfiable, e.g. by $m(x, t) = c \ge 0$ with $b = 0$, or by $m(x, t) = 1 + e^{-4\pi^2 t}\cos(2\pi x_1)$ with $b = 0$ (for $d \ge 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.ClassicalBasics`

**Lean:** `PDEBase.FokkerPlanck.fokker_planck_nonneg`, in `PDEBase.FokkerPlanck.ClassicalBasics`

```lean
PDEBase.FokkerPlanck.fokker_planck_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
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
  (hm₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), m (x, 0) = m₀ x)
  (hm₀_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m₀ x) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
  t ∈ Set.Icc 0 T → 0 ≤ m (x, t)
```

**Proof record:** [[Fokker-Planck-Positivity-Preservation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
