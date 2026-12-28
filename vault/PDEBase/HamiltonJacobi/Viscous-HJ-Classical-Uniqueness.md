---
type: "theorem"
title: "Uniqueness of classical solutions to viscous Hamilton–Jacobi equations"
summary: "Two spatially periodic classical solutions of a time-dependent viscous Hamilton–Jacobi equation with the same terminal data coincide on [0, T]."
tags: ["pde", "hamilton-jacobi", "uniqueness"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscous_hj_classical_uniqueness"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ClassicalComparison"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, and $\varepsilon \ge 0$, and let $H : \mathbb{R}^d \times \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be any function. Let $u, v : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be continuous on $\mathbb{R}^d \times [0, T]$ and spatially $\mathbb{Z}^d$-periodic (in the sense of [[Smooth-Periodic-Function]]) for every $t \in [0, T]$. Assume that for every $t \in (0, T)$, the maps $x \mapsto u(x, t)$ and $x \mapsto v(x, t)$ are twice continuously differentiable on $\mathbb{R}^d$, and that for every $x \in \mathbb{R}^d$ and $t \in (0, T)$, the maps $s \mapsto u(x, s)$ and $s \mapsto v(x, s)$ are differentiable at $t$, with derivative denoted by $\partial_t u(x, t)$ and $\partial_t v(x, t)$. Using the Euclidean coordinate partial derivatives $\partial_i$ of [[Smooth-Periodic-Function]], write $Dw(x, t) = (\partial_1 w(x, t), \ldots, \partial_d w(x, t)) \in \mathbb{R}^d$ and $\Delta w(x, t) = \sum_{i=1}^d \partial_i(\partial_i w(\cdot, t))(x)$. Suppose that for all $x \in \mathbb{R}^d$ and all $t \in (0, T)$,
$$
-\partial_t u(x, t) + H(x, t, Du(x, t)) = \varepsilon \Delta u(x, t)
$$
and
$$
-\partial_t v(x, t) + H(x, t, Dv(x, t)) = \varepsilon \Delta v(x, t),
$$
and that $u(x, T) = v(x, T)$ for all $x \in \mathbb{R}^d$. Then $u(x, t) = v(x, t)$ for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$.

## Why it matters

Uniqueness of classical solutions ensures that the terminal-value viscous Hamilton–Jacobi equation on the torus is well-determined by its terminal datum, without needing any structural assumptions on the Hamiltonian $H$.

## Proof idea

Apply [[Viscous-HJ-Classical-Comparison-Time-Dependent]] twice, once with $(u, v)$ to obtain $v \le u$ on $\mathbb{R}^d \times [0, T]$ and once with $(v, u)$ to obtain $u \le v$ on $\mathbb{R}^d \times [0, T]$, and conclude by antisymmetry.

## Fidelity

This is the immediate uniqueness corollary of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 3, §3.1, Proposition 3.1, printed p. 19, for equation (3.1). It is not a separately numbered theorem in the book.

The Lean statement inherits the same adaptations as [[Viscous-HJ-Classical-Comparison-Time-Dependent]]:

- The Hamiltonian $H(x, t, p)$ is time-dependent and otherwise arbitrary, rather than autonomous $H(x, p)$.
- Functions on $\mathbb{T}^d \times [0, T]$ are represented as spatially $\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d \times \mathbb{R}$ via `AnalysisBase.Domains.IsPeriodic` and `AnalysisBase.Domains.partialDeriv`.
- Regularity is stated explicitly on $\mathbb{R}^d \times [0, T]$ (continuity) and $\mathbb{R}^d \times (0, T)$ (spatial $C^2$ and temporal differentiability).
- The viscosity parameter satisfies $\varepsilon \ge 0$ (covering both viscous and first-order classical solutions), and $d \in \mathbb{N}$ includes $d = 0$.
- The theorem asserts uniqueness only, not existence of classical solutions.

Vacuity check: the hypotheses are satisfiable (for instance, constant functions $u = v \equiv c$ whenever $H(x, t, 0) = 0$, or periodic backward heat-equation solutions $u(x, t) = v(x, t) = \sin(2\pi x_1) e^{-4\pi^2 \varepsilon (T - t)}$ when $H \equiv 0$). Every evaluation of `deriv` occurs at $t \in (0, T)$ where `hut`, `hvt` give `DifferentiableAt`, and every evaluation of first and second `partialDeriv` occurs at $t \in (0, T)$ where `hux`, `hvx` give spatial `ContDiff ℝ 2`, so no derivative can evaluate to a junk `0`. No divisions or integrals appear in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ClassicalComparison`

**Lean:** `PDEBase.HamiltonJacobi.viscous_hj_classical_uniqueness`, in `PDEBase.HamiltonJacobi.ClassicalComparison`

```lean
PDEBase.HamiltonJacobi.viscous_hj_classical_uniqueness {d : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
  (H : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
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
  (hu_eq :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Ioo 0 T,
        -deriv (fun s => u (x, s)) t +
            H x t
              (WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) =
          ε *
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (AnalysisBase.Domains.partialDeriv i fun y => u (y, t)) x)
  (hv_eq :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Ioo 0 T,
        -deriv (fun s => v (x, s)) t +
            H x t
              (WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x) =
          ε *
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (AnalysisBase.Domains.partialDeriv i fun y => v (y, t)) x)
  (hT_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), u (x, T) = v (x, T)) (x : EuclideanSpace ℝ (Fin d))
  (t : ℝ) : t ∈ Set.Icc 0 T → u (x, t) = v (x, t)
```

**Proof record:** [[Viscous-HJ-Classical-Uniqueness.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
