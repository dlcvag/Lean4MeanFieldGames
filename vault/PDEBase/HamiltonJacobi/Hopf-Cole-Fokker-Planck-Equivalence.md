---
type: "theorem"
title: "Time-reversed Hopf–Cole equivalence for the Fokker–Planck equation"
summary: "Under the time-reversed logarithmic transform w(x, t) = -log m(x, T - t), a backward quadratic Hamilton–Jacobi equation for w is pointwise equivalent to the forward Fokker–Planck equation for m."
tags: ["pde", "hamilton-jacobi", "fokker-planck", "hopf-cole"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopf_cole_fokker_planck_iff"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfCole"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $m : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, let $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$, let $x \in \mathbb{R}^d$, let $T, t, m_s \in \mathbb{R}$, and let $db : \mathbb{R}^d \to \mathbb{R}^d$ be a continuous linear map. Assume that $m(x, T - t) > 0$, that the spatial slice $y \mapsto m(y, T - t)$ is twice continuously differentiable at $x$, that the time slice $s \mapsto m(x, s)$ has derivative $m_s$ at $T - t$, and that the spatial slice $y \mapsto b(y, T - t)$ has Fréchet derivative $db$ at $x$. Set $w(y, \tau) := -\ln m(y, T - \tau)$ and write $e_1, \dots, e_d$ for the standard orthonormal basis of $\mathbb{R}^d$. Then the time slice $\tau \mapsto w(x, \tau)$ has derivative $w_t := m_s / m(x, T - t)$ at $t$, and the backward quadratic Hamilton–Jacobi equation at $(x, t)$,
$$
-w_t
+ \lVert \nabla_x w(x, t) \rVert^2
+ \langle b(x, T - t), \nabla_x w(x, t) \rangle
- \sum_{i=1}^d \langle db(e_i), e_i \rangle
= \Delta_x w(x, t),
$$
holds if and only if the forward Fokker–Planck equation at $(x, T - t)$,
$$
m_s
+ \sum_{i=1}^d \bigl\langle D_y\bigl(m(\cdot, T - t) \, b(\cdot, T - t)\bigr)(x)(e_i), e_i \bigr\rangle
= \Delta_x m(x, T - t),
$$
holds.

## Why it matters

In mean-field game regularity theory, transforming a positive Fokker–Planck density $m$ via $w(x, t) = -\ln m(x, T - t)$ converts the forward Fokker–Planck equation into a backward quadratic Hamilton–Jacobi equation, enabling Hamilton–Jacobi bounds (such as lower bounds on $m$ via upper bounds on $w$) to be proved directly from PDE estimates.

## Proof idea

Composing $s \mapsto m(x, s)$ with $\tau \mapsto T - \tau$ and $-\ln$ gives $\partial_\tau w(x, t) = m_s / m(x, T - t)$. By the product rule for Fréchet derivatives at $x$, the divergence of $y \mapsto m(y, T - t) b(y, T - t)$ expands as
$$
\operatorname{div}_x(mb)(x, T - t) = m(x, T - t) \operatorname{div}_x b(x, T - t) + \langle b(x, T - t), \nabla_x m(x, T - t) \rangle.
$$
Applying [[Hopf-Cole-Pointwise-Equivalence]] at $(x, T - t)$ with drift $b(x, T - t)$ and scalar term $c = -\operatorname{div}_x b(x, T - t)$ yields the equivalence directly.

## Fidelity

This formalizes the time-reversed Fokker–Planck-to-Hamilton–Jacobi transformation in the proof of Theorem 5.14 (applied to the Fokker–Planck equation of the theorem, which is unnumbered in the book) in Gomes, Pimentel, and Voskanyan (2016), Section 5.7, printed p. 58. The terminal datum of the transformed equation is misprinted in the proof (row 5 of `paper_registry/misprints/GomesPimentelVoskanyan2016.md`); the datum is not part of this statement. Whereas Theorem 5.14 in the source uses this transformation on $\mathbb{T}^d \times [0, T]$ to deduce global a priori estimates for $m$, this Lean theorem formalizes only the pointwise PDE equivalence on $\mathbb{R}^d \times \mathbb{R}$ for any $d \in \mathbb{N}$. Spatial divergences $\operatorname{div}_x b$ and $\operatorname{div}_x(mb)$ are written explicitly as coordinate traces $\sum_{i=1}^d \langle DF(x)(e_i), e_i \rangle$ in the standard orthonormal basis.

Vacuity check: `0 < m (x, T - t)` prevents division by zero in $m_s / m(x, T - t)$ and ensures positivity of $m$ near $x$ (at time $T - t$) and near $T - t$ (at $x$). `ContDiffAt ℝ 2 (fun y => m (y, T - t)) x` ensures $y \mapsto m(y, T - t)$ and $y \mapsto -\ln m(y, T - t)$ are $C^2$ at $x$, so all gradients and Laplacians are genuine. `HasFDerivAt (fun y => b (y, T - t)) db x` ensures $db$ is the genuine spatial Fréchet derivative of $b$ at $(x, T - t)$, and together with differentiability of $y \mapsto m(y, T - t)$ at $x$ guarantees that the product $y \mapsto m(y, T - t) \cdot b(y, T - t)$ is differentiable at $x$, so its `fderiv` in the Fokker–Planck divergence is genuine rather than a junk zero. The first conjunct proves `HasDerivAt` for the time derivative of $w$. The hypotheses are satisfiable (e.g., $m \equiv 1$, $b \equiv 0$, $m_s = 0$, $db = 0$). No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfCole`

**Lean:** `PDEBase.HamiltonJacobi.hopf_cole_fokker_planck_iff`, in `PDEBase.HamiltonJacobi.HopfCole`

```lean
PDEBase.HamiltonJacobi.hopf_cole_fokker_planck_iff {d : ℕ} {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
  {T t ms : ℝ} {db : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  (hpos : 0 < m (x, T - t)) (hm_x : ContDiffAt ℝ 2 (fun y => m (y, T - t)) x)
  (hm_t : HasDerivAt (fun s => m (x, s)) ms (T - t))
  (hb_x : HasFDerivAt (fun y => b (y, T - t)) db x) :
  HasDerivAt (fun τ => -Real.log (m (x, T - τ))) (ms / m (x, T - t)) t ∧
    (-(ms / m (x, T - t)) + ‖gradient (fun y => -Real.log (m (y, T - t))) x‖ ^ 2 +
            inner ℝ (b (x, T - t)) (gradient (fun y => -Real.log (m (y, T - t))) x) -
          ∑ i, inner ℝ (db (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) =
        Laplacian.laplacian (fun y => -Real.log (m (y, T - t))) x ↔
      ms +
          ∑ i,
            inner ℝ
              ((fderiv ℝ (fun y => m (y, T - t) • b (y, T - t)) x) (EuclideanSpace.single i 1))
              (EuclideanSpace.single i 1) =
        Laplacian.laplacian (fun y => m (y, T - t)) x)
```

**Proof record:** [[Hopf-Cole-Fokker-Planck-Equivalence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
