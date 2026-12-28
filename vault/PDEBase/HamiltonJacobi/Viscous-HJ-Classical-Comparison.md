---
type: "theorem"
title: "Classical comparison principle for viscous Hamilton–Jacobi equations"
summary: "A spatially periodic classical subsolution lies below a classical supersolution on [0, T] whenever it does so at terminal time T."
tags: ["pde", "hamilton-jacobi", "comparison-principle"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscous_hj_classical_comparison"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ClassicalComparison"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, and $\varepsilon \ge 0$, and let $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ be any function. Let $u, v : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be continuous on $\mathbb{R}^d \times [0, T]$ and spatially $\mathbb{Z}^d$-periodic (in the sense of [[Smooth-Periodic-Function]]) for every $t \in [0, T]$. Assume that for every $t \in [0, T)$, the maps $x \mapsto u(x, t)$ and $x \mapsto v(x, t)$ are twice continuously differentiable on $\mathbb{R}^d$, and that for every $x \in \mathbb{R}^d$ and $t \in [0, T)$, the maps $s \mapsto u(x, s)$ and $s \mapsto v(x, s)$ are differentiable within $[0, T)$ at $t$, with derivative denoted by $\partial_t u(x, t)$ and $\partial_t v(x, t)$. Using the Euclidean coordinate partial derivatives $\partial_i$ of [[Smooth-Periodic-Function]], write $Dw(x, t) = (\partial_1 w(x, t), \ldots, \partial_d w(x, t)) \in \mathbb{R}^d$ and $\Delta w(x, t) = \sum_{i=1}^d \partial_i(\partial_i w(\cdot, t))(x)$. Suppose that for all $x \in \mathbb{R}^d$ and all $t \in [0, T)$,
$$
-\partial_t u(x, t) + H(x, Du(x, t)) - \varepsilon \Delta u(x, t) \ge 0
$$
and
$$
-\partial_t v(x, t) + H(x, Dv(x, t)) - \varepsilon \Delta v(x, t) \le 0,
$$
and that $v(x, T) \le u(x, T)$ for all $x \in \mathbb{R}^d$. Then $v(x, t) \le u(x, t)$ for all $x \in \mathbb{R}^d$ and all $t \in [0, T]$.

## Why it matters

Comparison between classical sub- and supersolutions is the basic maximum-principle tool for terminal-value viscous Hamilton–Jacobi equations on the torus. It immediately yields uniqueness of classical solutions and supplies a priori $L^\infty$ bounds by comparing against explicit barrier functions.

## Proof idea

Restrict the hypotheses from $[0, T)$ to the open interval $(0, T)$, where the derivative within $[0, T)$ coincides with the two-sided time derivative, and apply [[Viscous-HJ-Classical-Comparison-Time-Dependent]] with the autonomous Hamiltonian $(x, t, p) \mapsto H(x, p)$.

## Fidelity

This formalizes Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 3, §3.1, Proposition 3.1, printed p. 19, for classical supersolutions (3.3) and subsolutions (3.4) of the autonomous equation (3.1).

The Lean statement differs from the printed text in the following ways:

- Functions on $\mathbb{T}^d \times [0, T]$ are represented in the library's periodic Euclidean model as functions on $\mathbb{R}^d \times \mathbb{R}$ that satisfy `AnalysisBase.Domains.IsPeriodic` in $x$ for every $t \in [0, T]$, with gradient and Laplacian built from `AnalysisBase.Domains.partialDeriv`.
- Regularity is stated explicitly (`ContinuousOn` on $\mathbb{R}^d \times [0, T]$, spatial `ContDiff ℝ 2` for $t \in [0, T)$, and `DifferentiableWithinAt` in $t$ within $[0, T)$), whereas the source writes informally for classical sub- and supersolutions on $\mathbb{T}^d \times [0, T)$.
- The viscosity parameter is $\varepsilon \ge 0$ rather than $\varepsilon > 0$, covering both the viscous case of (3.1) and the first-order case $\varepsilon = 0$ by the same barrier argument. No regularity, convexity, or growth hypothesis is placed on $H$.
- The dimension $d \in \mathbb{N}$ includes $d = 0$, where $\mathbb{R}^0$ is a singleton, the Laplacian sum is $0$, periodicity is trivial, and the statement reduces to a one-dimensional ODE comparison principle on $[0, T]$.
- The conclusion is stated on the full closed interval $[0, T]$, combining the interior comparison on $(0, T)$, continuity at $t = 0$, and the terminal hypothesis at $t = T$.

Vacuity check: the hypotheses are satisfiable (for instance, constant functions $u \equiv c_1$, $v \equiv c_2$ with $c_2 \le c_1$ whenever $H(x, 0) = 0$, or affine-in-time barriers $u(x, t) = C(T - t)$, $v(x, t) = -C(T - t)$ when $H(\cdot, 0)$ is bounded by $C$). Because $T > 0$, the interval $[0, T)$ has unique derivatives everywhere, and `hut`, `hvt` ensure that `derivWithin` is never evaluated at a non-differentiable point; similarly, `hux`, `hvx` ensure spatial $C^2$ regularity on $[0, T)$, so both first and second `partialDeriv` evaluations are genuine Fréchet derivatives rather than junk `0`. No divisions or integrals appear in the statement. Note that the proof reduces to $(0, T)$ and does not use the differentiability or PDE inequalities at $t = 0$, which are retained in the contract to match the source's $[0, T)$ formulation.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ClassicalComparison`

**Lean:** `PDEBase.HamiltonJacobi.viscous_hj_classical_comparison`, in `PDEBase.HamiltonJacobi.ClassicalComparison`

```lean
PDEBase.HamiltonJacobi.viscous_hj_classical_comparison {d : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
  (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
  (hv_cont : ContinuousOn v (Set.univ ×ˢ Set.Icc 0 T))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (x, t))
  (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => v (x, t))
  (hux : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 fun x => u (x, t))
  (hvx : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 fun x => v (x, t))
  (hut :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Ico 0 T, DifferentiableWithinAt ℝ (fun s => u (x, s)) (Set.Ico 0 T) t)
  (hvt :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Ico 0 T, DifferentiableWithinAt ℝ (fun s => v (x, s)) (Set.Ico 0 T) t)
  (hsup :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Ico 0 T,
        0 ≤
          -derivWithin (fun s => u (x, s)) (Set.Ico 0 T) t +
              H x
                (WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) -
            ε *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i
                  (AnalysisBase.Domains.partialDeriv i fun y => u (y, t)) x)
  (hsub :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Ico 0 T,
        -derivWithin (fun s => v (x, s)) (Set.Ico 0 T) t +
              H x
                (WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x) -
            ε *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i
                  (AnalysisBase.Domains.partialDeriv i fun y => v (y, t)) x ≤
          0)
  (hT_le : ∀ (x : EuclideanSpace ℝ (Fin d)), v (x, T) ≤ u (x, T)) (x : EuclideanSpace ℝ (Fin d))
  (t : ℝ) : t ∈ Set.Icc 0 T → v (x, t) ≤ u (x, t)
```

**Proof record:** [[Viscous-HJ-Classical-Comparison.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
