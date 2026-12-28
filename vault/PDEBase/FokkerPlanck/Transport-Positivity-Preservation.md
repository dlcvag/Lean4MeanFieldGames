---
type: "theorem"
title: "Positivity preservation for the transport equation on the torus"
summary: "A classical spatially periodic solution of the transport equation with nonnegative initial data remains nonnegative."
tags: ["pde", "fokker-planck"]
aliases: []
lean: ["PDEBase.FokkerPlanck.transport_nonneg"]
challenge: "Challenges.PDEBase.FokkerPlanck.ClassicalBasics"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be continuously differentiable ($C^1$) on $\mathbb{R}^d \times [0, T]$ and [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] in $x$ for every $t \in [0, T]$, and let $m_0 : \mathbb{R}^d \to \mathbb{R}$ satisfy $m_0(x) \ge 0$ for all $x \in \mathbb{R}^d$. Assume that $m(x, 0) = m_0(x)$ for all $x \in \mathbb{R}^d$, and that for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$,
$$
\partial_t m(x, t) + \sum_{i=1}^d \partial_{x_i}\bigl(b_i(x, t)\, m(x, t)\bigr) = 0,
$$
where $\partial_t m(x, t)$ is the time derivative within $[0, T]$ and $\partial_{x_i}$ is the [[Smooth-Periodic-Function|classical coordinate partial derivative]]. Then $m(x, t) \ge 0$ for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$.

## Why it matters

Along with [[Transport-Mass-Conservation]], this guarantees that classical periodic solutions of the transport equation preserve nonnegativity of population densities in first-order mean-field games.

## Proof idea

Let $c(x, t) = \sum_{i=1}^d \partial_{x_i} b_i(x, t)$, which is continuous on the compact set $K = [0, 1]^d \times [0, T]$ and hence bounded in absolute value by some $M$. Set $\lambda = \max(M, 0) + 1$ so that $\lambda + c \ge 1$ on $K$, and consider $w(x, t) = e^{-\lambda t} m(x, t)$. By continuity on $K$ and spatial periodicity, $w$ attains its global minimum on $\mathbb{R}^d \times [0, T]$ at some $(x_0, t_0) \in K$. If $m$ were negative somewhere, then $w(x_0, t_0) < 0$, forcing $t_0 \in (0, T]$ since $m_0 \ge 0$, and $m(x_0, t_0) < 0$. At $(x_0, t_0)$, the time derivative of $w$ is nonpositive (giving $\partial_t m(x_0, t_0) \le \lambda m(x_0, t_0)$) and the spatial gradient of $m$ vanishes, so the transport equation reduces to $\partial_t m(x_0, t_0) + c(x_0, t_0) m(x_0, t_0) = 0$. This yields $0 \le (\lambda + c(x_0, t_0)) m(x_0, t_0) < 0$, a contradiction.

## Fidelity

This corresponds to Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 4, §4.1, Proposition 4.3 (for the transport equation (4.1) with initial condition (4.3)), printed p. 36 (the proposition is not an equation; the identity (4.6) printed there belongs to Proposition 4.4).

Differences from the source:
- Following the source's terminology, "positivity preservation" means preservation of nonnegativity ($m_0 \ge 0 \implies m \ge 0$, Proposition 4.3 on printed p. 36).
- Unit normalization $\int_{\mathbb{T}^d} m_0 = 1$ from the chapter setup is omitted because it is unnecessary.
- The source outlines an adjoint-equation duality argument that assumes existence of smooth solutions to a backward linear PDE. The Lean proof establishes the exact conclusion directly for every $C^1$ spatially periodic solution by an exponential-shift minimum principle, without assuming solvability of any adjoint problem.
- Smoothness on $\mathbb{T}^d \times [0, T]$ is relaxed to $C^1$ on $\mathbb{R}^d \times [0, T]$ (`ContDiffOn ℝ 1`) with $\mathbb{Z}^d$-periodicity (`AnalysisBase.Domains.IsPeriodic`), and $d \in \mathbb{N}$ allows $d = 0$. Note that spatial periodicity of $b$ (`hb_per`) is kept as a hypothesis to match the torus setting of the source, although the minimum-principle proof does not use it (only $C^1$ regularity of $b$ on $[0, 1]^d \times [0, T]$ is needed).

Vacuity check:
- Because $0 < T$ and `ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T)`, `derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t` is a genuine derivative at every $t \in [0, T]$.
- For each $t \in [0, T]$, `y ↦ b (y, t) i * m (y, t)` is globally $C^1$ on $\mathbb{R}^d$, so `partialDeriv i` is a genuine classical partial derivative and never defaults to $0$ from non-differentiability.
- No integrals or divisions appear in the statement.
- The hypotheses are satisfiable, e.g. by $m(x, t) = c \ge 0$ with $b = 0$, or by $m(x, t) = 1 + \sin(2\pi(x_1 - t))$ with $b = e_1$ (for $d \ge 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.ClassicalBasics`

**Lean:** `PDEBase.FokkerPlanck.transport_nonneg`, in `PDEBase.FokkerPlanck.ClassicalBasics`

```lean
PDEBase.FokkerPlanck.transport_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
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
  (hm₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), m (x, 0) = m₀ x)
  (hm₀_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m₀ x) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
  t ∈ Set.Icc 0 T → 0 ≤ m (x, t)
```

**Proof record:** [[Transport-Positivity-Preservation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
