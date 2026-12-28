---
type: "theorem"
title: "Classical comparison principle for time-dependent viscous Hamilton–Jacobi equations"
summary: "A spatially periodic classical subsolution lies below a supersolution on [0, T] for an arbitrary time-dependent Hamiltonian."
tags: ["pde", "hamilton-jacobi", "comparison-principle"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscous_hj_classical_comparison_timeDependent"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ClassicalComparison"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, and $\varepsilon \ge 0$, and let $H : \mathbb{R}^d \times \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be any function. Let $u, v : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be continuous on $\mathbb{R}^d \times [0, T]$ and spatially $\mathbb{Z}^d$-periodic (in the sense of [[Smooth-Periodic-Function]]) for every $t \in [0, T]$. Assume that for every $t \in (0, T)$, the maps $x \mapsto u(x, t)$ and $x \mapsto v(x, t)$ are twice continuously differentiable on $\mathbb{R}^d$, and that for every $x \in \mathbb{R}^d$ and $t \in (0, T)$, the maps $s \mapsto u(x, s)$ and $s \mapsto v(x, s)$ are differentiable at $t$, with derivative denoted by $\partial_t u(x, t)$ and $\partial_t v(x, t)$. Using the Euclidean coordinate partial derivatives $\partial_i$ of [[Smooth-Periodic-Function]], write $Dw(x, t) = (\partial_1 w(x, t), \ldots, \partial_d w(x, t)) \in \mathbb{R}^d$ and $\Delta w(x, t) = \sum_{i=1}^d \partial_i(\partial_i w(\cdot, t))(x)$. Suppose that for all $x \in \mathbb{R}^d$ and all $t \in (0, T)$,
$$
-\partial_t v(x, t) + H(x, t, Dv(x, t)) - \varepsilon \Delta v(x, t) \le -\partial_t u(x, t) + H(x, t, Du(x, t)) - \varepsilon \Delta u(x, t),
$$
and that $v(x, T) \le u(x, T)$ for all $x \in \mathbb{R}^d$. Then $v(x, t) \le u(x, t)$ for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$.

## Why it matters

This is the core comparison engine behind [[Viscous-HJ-Classical-Comparison]] and [[Viscous-HJ-Classical-Uniqueness]]. Allowing explicit time dependence in $H(x, t, p)$ directly covers mean-field game Hamiltonians with time-dependent density couplings such as $H_0(x, p) - F(x, m(x, t))$.

## Proof idea

First prove $v(x, t) \le u(x, t)$ for $t \in (0, T]$. If $v(x, t) > u(x, t)$ at some $(x, t)$ with $t > 0$, set $\delta = (v(x, t) - u(x, t)) t / 2 > 0$ and consider the singular barrier $w(y, s) = u(y, s) - v(y, s) + \delta / s$. By continuity and $\mathbb{Z}^d$-periodicity, $u - v$ is bounded on $\mathbb{R}^d \times [0, T]$, so for a sufficiently small $\tau \in (0, t)$, the barrier $w$ attains a minimum over $[0, 1]^d \times [\tau, T]$ (and hence over $\mathbb{R}^d \times [\tau, T]$) at an interior time $t_0 \in (\tau, T)$ with $w(x_0, t_0) < 0$. At $(x_0, t_0)$, spatial optimality gives $Du(x_0, t_0) = Dv(x_0, t_0)$ and $\Delta(u - v)(x_0, t_0) \ge 0$, while temporal optimality gives $\partial_t(u - v)(x_0, t_0) = \delta / t_0^2 > 0$, contradicting the differential inequality since $\varepsilon \ge 0$. The remaining case $t = 0$ follows by continuity of $v(x, \cdot) - u(x, \cdot)$ on $[0, T]$.

## Fidelity

This formalizes the time-dependent form of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 3, §3.1, Proposition 3.1, printed p. 19 (applied with time-dependent Hamiltonians in Remark 5.3, p. 52; Proposition 6.2, p. 62; and Propositions 9.6–9.7, p. 86).

The Lean statement differs from the autonomous Proposition 3.1 on p. 19 in the following ways:

- The Hamiltonian $H(x, t, p)$ is allowed to depend on time $t$ as well as $(x, p)$, with no continuity, convexity, or Lipschitz assumptions.
- Instead of separate supersolution ($\ge 0$) and subsolution ($\le 0$) inequalities, the hypothesis is the single combined differential inequality between the operators applied to $v$ and $u$, which is strictly more general.
- Differentiability and the PDE inequality are required only on the open time interval $(0, T)$ (using ordinary two-sided `deriv`), because the singular barrier $\delta / t$ forces interior minima into $(0, T)$ and $t = 0$ follows by continuity on $[0, T]$.
- As in [[Viscous-HJ-Classical-Comparison]], functions on $\mathbb{T}^d \times [0, T]$ are modeled by spatially $\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d \times \mathbb{R}$ via `AnalysisBase.Domains.IsPeriodic` and `AnalysisBase.Domains.partialDeriv`; $\varepsilon \ge 0$ covers both viscous and first-order equations; $d \in \mathbb{N}$ includes $d = 0$; and the conclusion holds on $[0, T]$.

Vacuity check: the hypotheses are satisfiable for any $T > 0$, $\varepsilon \ge 0$, and arbitrary $H$ (for example, constant functions $u \equiv c_1$, $v \equiv c_2$ with $c_2 \le c_1$, where both sides of `hpde` equal $H(x, t, 0)$, or non-constant periodic solutions of the backward heat equation when $H \equiv 0$). Every evaluation of `deriv` occurs at $t \in (0, T)$ where `hut`, `hvt` give `DifferentiableAt`, and every evaluation of first and second `partialDeriv` occurs at $t \in (0, T)$ where `hux`, `hvx` give spatial `ContDiff ℝ 2`, so no derivative can evaluate to a junk `0`. No divisions or integrals appear in the statement. At $d = 0$, the theorem reduces to the valid one-dimensional ODE comparison principle $u'(t) \le v'(t)$ on $(0, T)$ with $v(T) \le u(T)$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ClassicalComparison`

**Lean:** `PDEBase.HamiltonJacobi.viscous_hj_classical_comparison_timeDependent`, in `PDEBase.HamiltonJacobi.ClassicalComparison`

```lean
PDEBase.HamiltonJacobi.viscous_hj_classical_comparison_timeDependent {d : ℕ} {T ε : ℝ} (hT : 0 < T)
  (hε : 0 ≤ ε) (H : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
  (hv_cont : ContinuousOn v (Set.univ ×ˢ Set.Icc 0 T))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (x, t))
  (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => v (x, t))
  (hux : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 fun x => u (x, t))
  (hvx : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 fun x => v (x, t))
  (hut :
    ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => u (x, s)) t)
  (hvt :
    ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => v (x, s)) t)
  (hpde :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Ioo 0 T,
        -deriv (fun s => v (x, s)) t +
              H x t
                (WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x) -
            ε *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i
                  (AnalysisBase.Domains.partialDeriv i fun y => v (y, t)) x ≤
          -deriv (fun s => u (x, s)) t +
              H x t
                (WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) -
            ε *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i
                  (AnalysisBase.Domains.partialDeriv i fun y => u (y, t)) x)
  (hT_le : ∀ (x : EuclideanSpace ℝ (Fin d)), v (x, T) ≤ u (x, T)) (x : EuclideanSpace ℝ (Fin d))
  (t : ℝ) : t ∈ Set.Icc 0 T → v (x, t) ≤ u (x, t)
```

**Proof record:** [[Viscous-HJ-Classical-Comparison-Time-Dependent.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
