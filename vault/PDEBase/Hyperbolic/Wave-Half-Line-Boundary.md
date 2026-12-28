---
type: "theorem"
title: "Dirichlet boundary condition for the half-line wave formula"
summary: "Under g ∈ C²([0, ∞)), h ∈ C¹([0, ∞)), and g(0) = h(0) = g''(0⁺) = 0, the half-line reflection formula satisfies u(0, t₀) = 0 and lim_{(x, t) → (0, t₀), x > 0, t > 0} u(x, t) = 0 for all t₀ ≥ 0."
tags: ["pde", "hyperbolic", "wave-equation"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveHalfLine_boundary"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveHalfLine"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $g, h : \mathbb{R} \to \mathbb{R}$ satisfy $g \in C^2([0, \infty))$, $h \in C^1([0, \infty))$, $g(0) = 0$, $h(0) = 0$, and $g''(0^+) = 0$ (with derivatives within $[0, \infty)$). Then for every $t_0 \ge 0$, the function $u$ given by the [[Wave-Half-Line-Formula|half-line reflection formula]] for $(g, h)$ satisfies
$$
u(0, t_0) = 0
\qquad \text{and} \qquad
\lim_{\substack{(x, t) \to (0, t_0) \\ x > 0,\; t > 0}} u(x, t) = 0.
$$

## Why it matters

This verifies the homogeneous Dirichlet boundary condition $u = 0$ on $\{x = 0\} \times [0, \infty)$, both pointwise and as an interior limit from the open quadrant $(0, \infty) \times (0, \infty)$.

## Proof idea

By oddness of the reflected data $(\tilde{g}, \tilde{h})$, d'Alembert's formula vanishes identically at $x = 0$ for all $t_0 \ge 0$, giving $u(0, t_0) = 0$. Continuity of $u$ on $[0, \infty) \times [0, \infty)$ from [[Wave-Half-Line-Regularity]] then yields the interior limit as $(x, t) \to (0, t_0)$ with $x > 0$ and $t > 0$.

## Fidelity

This formalizes Evans (2010), §2.4.1 ("A reflection method"), equation (9)$_3$, printed p. 69, proving both pointwise attainment at $(0, t_0)$ and the interior limit from $(0, \infty) \times (0, \infty)$.

Vacuity check: the hypotheses are satisfiable (e.g., $g \equiv 0$, $h \equiv 0$, $t_0 = 0$). The filter $\mathcal{N}_{\{p : 0 < p.1 \land 0 < p.2\}}(0, t_0)$ is nontrivial because $(0, t_0)$ lies in the closure of $(0, \infty) \times (0, \infty)$ for $t_0 \ge 0$, so the `Tendsto` conclusion is non-vacuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveHalfLine`

**Lean:** `PDEBase.Hyperbolic.waveHalfLine_boundary`, in `PDEBase.Hyperbolic.WaveHalfLine`

```lean
PDEBase.Hyperbolic.waveHalfLine_boundary {g h : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
  (hh : ContDiffOn ℝ 1 h (Set.Ici 0)) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
  (hg''0 : derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 = 0) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
  PDEBase.Hyperbolic.waveHalfLine g h 0 t₀ = 0 ∧
    Filter.Tendsto (fun p => PDEBase.Hyperbolic.waveHalfLine g h p.1 p.2)
      (nhdsWithin (0, t₀) {p | 0 < p.1 ∧ 0 < p.2}) (nhds 0)
```

**Proof record:** [[Wave-Half-Line-Boundary.proof]]

## Lean dependencies

- [[Wave-Half-Line-Formula]]
<!-- generated:end -->
