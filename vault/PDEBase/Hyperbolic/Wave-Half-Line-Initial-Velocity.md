---
type: "theorem"
title: "Initial velocity for the half-line wave formula"
summary: "Under g ∈ C²([0, ∞)), h ∈ C¹([0, ∞)), and g(0) = h(0) = g''(0⁺) = 0, the half-line reflection formula has right-hand time derivative h(x₀) at t = 0 and lim_{(x, t) → (x₀, 0), x > 0, t > 0} u_t(x, t) = h(x₀) for all x₀ ≥ 0."
tags: ["pde", "hyperbolic", "wave-equation"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveHalfLine_tendsto_deriv"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveHalfLine"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $g, h : \mathbb{R} \to \mathbb{R}$ satisfy $g \in C^2([0, \infty))$, $h \in C^1([0, \infty))$, $g(0) = 0$, $h(0) = 0$, and $g''(0^+) = 0$ (with derivatives within $[0, \infty)$). Then for every $x_0 \ge 0$, the function $u$ given by the [[Wave-Half-Line-Formula|half-line reflection formula]] for $(g, h)$ has right-hand time derivative $h(x_0)$ at $t = 0$ (within $[0, \infty)$) and satisfies
$$
\lim_{\substack{(x, t) \to (x_0, 0) \\ x > 0,\; t > 0}} u_t(x, t) = h(x_0).
$$

## Why it matters

This verifies the initial velocity condition $u_t(x, 0) = h(x)$ on $[0, \infty) \times \{0\}$, completing the classical verification of the half-line initial-boundary value problem for the one-dimensional wave equation.

## Proof idea

On $[0, \infty) \times [0, \infty)$, `waveHalfLine g h` agrees with d'Alembert's formula for the odd extensions $(\tilde{g}, \tilde{h})$. Differentiating d'Alembert's formula in $t$ at $(x_0, 0)$ gives $\tilde{h}(x_0) = h(x_0)$, yielding the right-hand derivative within $[0, \infty)$ at $t = 0$, and continuity of the time derivative of d'Alembert's formula yields the interior limit as $(x, t) \to (x_0, 0)$ with $x > 0$ and $t > 0$.

## Fidelity

This formalizes the initial velocity condition in Evans (2010), §2.4.1 ("A reflection method"), equation (9)$_2$, printed p. 69, using `HasDerivWithinAt ... (Ici 0) 0` at $t = 0$ so no assumptions on $t < 0$ are needed, alongside the interior limit of `deriv`.

Vacuity check: the hypotheses are satisfiable (e.g., $g \equiv 0$, $h \equiv 0$, $x_0 = 0$). By [[Wave-Half-Line-Regularity]], $r \mapsto u(p.1, r)$ is differentiable at $p.2$ for every $p$ with $p.1 > 0$ and $p.2 > 0$, so `deriv (fun r => waveHalfLine g h p.1 r) p.2` is a genuine classical derivative on the filter domain, and the filter is nontrivial for $x_0 \ge 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveHalfLine`

**Lean:** `PDEBase.Hyperbolic.waveHalfLine_tendsto_deriv`, in `PDEBase.Hyperbolic.WaveHalfLine`

```lean
PDEBase.Hyperbolic.waveHalfLine_tendsto_deriv {g h : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
  (hh : ContDiffOn ℝ 1 h (Set.Ici 0)) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
  (hg''0 : derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 = 0) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
  HasDerivWithinAt (fun r => PDEBase.Hyperbolic.waveHalfLine g h x₀ r) (h x₀) (Set.Ici 0) 0 ∧
    Filter.Tendsto (fun p => deriv (fun r => PDEBase.Hyperbolic.waveHalfLine g h p.1 r) p.2)
      (nhdsWithin (x₀, 0) {p | 0 < p.1 ∧ 0 < p.2}) (nhds (h x₀))
```

**Proof record:** [[Wave-Half-Line-Initial-Velocity.proof]]

## Lean dependencies

- [[Wave-Half-Line-Formula]]
<!-- generated:end -->
