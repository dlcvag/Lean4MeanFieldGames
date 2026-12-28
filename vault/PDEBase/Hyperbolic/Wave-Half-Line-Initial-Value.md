---
type: "theorem"
title: "Initial displacement for the half-line wave formula"
summary: "Under g ∈ C²([0, ∞)), h ∈ C¹([0, ∞)), and g(0) = h(0) = g''(0⁺) = 0, the half-line reflection formula satisfies u(x₀, 0) = g(x₀) and lim_{(x, t) → (x₀, 0), x > 0, t > 0} u(x, t) = g(x₀) for all x₀ ≥ 0."
tags: ["pde", "hyperbolic", "wave-equation"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveHalfLine_tendsto"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveHalfLine"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $g, h : \mathbb{R} \to \mathbb{R}$ satisfy $g \in C^2([0, \infty))$, $h \in C^1([0, \infty))$, $g(0) = 0$, $h(0) = 0$, and $g''(0^+) = 0$ (with derivatives within $[0, \infty)$). Then for every $x_0 \ge 0$, the function $u$ given by the [[Wave-Half-Line-Formula|half-line reflection formula]] for $(g, h)$ satisfies
$$
u(x_0, 0) = g(x_0)
\qquad \text{and} \qquad
\lim_{\substack{(x, t) \to (x_0, 0) \\ x > 0,\; t > 0}} u(x, t) = g(x_0).
$$

## Why it matters

This verifies the initial displacement condition $u(x, 0) = g(x)$ on $[0, \infty) \times \{0\}$, both pointwise and as an interior limit from $(0, \infty) \times (0, \infty)$.

## Proof idea

At $t = 0$ and $x_0 \ge 0$, the branch $t \le x$ evaluates directly to $(g(x_0) + g(x_0)) / 2 + 0 = g(x_0)$. Continuity of $u$ on $[0, \infty) \times [0, \infty)$ from [[Wave-Half-Line-Regularity]] yields the interior limit as $(x, t) \to (x_0, 0)$ with $x > 0$ and $t > 0$.

## Fidelity

This formalizes the initial displacement condition in Evans (2010), §2.4.1 ("A reflection method"), equation (9)$_2$, printed p. 69.

Vacuity check: the hypotheses are satisfiable (e.g., $g \equiv 0$, $h \equiv 0$, $x_0 = 0$). Since $(x_0, 0)$ lies in the closure of $(0, \infty) \times (0, \infty)$ for $x_0 \ge 0$, the restricted neighborhood filter is nontrivial and the `Tendsto` statement is non-vacuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveHalfLine`

**Lean:** `PDEBase.Hyperbolic.waveHalfLine_tendsto`, in `PDEBase.Hyperbolic.WaveHalfLine`

```lean
PDEBase.Hyperbolic.waveHalfLine_tendsto {g h : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
  (hh : ContDiffOn ℝ 1 h (Set.Ici 0)) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
  (hg''0 : derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 = 0) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
  PDEBase.Hyperbolic.waveHalfLine g h x₀ 0 = g x₀ ∧
    Filter.Tendsto (fun p => PDEBase.Hyperbolic.waveHalfLine g h p.1 p.2)
      (nhdsWithin (x₀, 0) {p | 0 < p.1 ∧ 0 < p.2}) (nhds (g x₀))
```

**Proof record:** [[Wave-Half-Line-Initial-Value.proof]]

## Lean dependencies

- [[Wave-Half-Line-Formula]]
<!-- generated:end -->
