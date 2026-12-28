---
type: "theorem"
title: "Regularity of the half-line wave reflection formula"
summary: "If g ∈ C²([0, ∞)), h ∈ C¹([0, ∞)), and g(0) = h(0) = g''(0⁺) = 0, then the half-line reflection formula defines a C² function on [0, ∞) × [0, ∞)."
tags: ["pde", "hyperbolic", "wave-equation", "regularity"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveHalfLine_contDiffOn"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveHalfLine"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $g, h : \mathbb{R} \to \mathbb{R}$ satisfy $g \in C^2([0, \infty))$, $h \in C^1([0, \infty))$, $g(0) = 0$, $h(0) = 0$, and the right-hand second-derivative compatibility condition $g''(0^+) = 0$ (where derivatives are taken within $[0, \infty)$). Then $(x, t) \mapsto u(x, t)$, where $u$ is given by the [[Wave-Half-Line-Formula|half-line reflection formula]] for $(g, h)$, belongs to $C^2([0, \infty) \times [0, \infty))$.

## Why it matters

Without the compatibility condition $g''(0^+) = 0$, the reflected wave has a jump in its second derivatives across the characteristic line $x = t$. This result shows that $g(0) = h(0) = g''(0^+) = 0$ suffices for global $C^2$ regularity on the closed quadrant $[0, \infty) \times [0, \infty)$, enabling [[Wave-Half-Line-Equation]], [[Wave-Half-Line-Boundary]], [[Wave-Half-Line-Initial-Value]], and [[Wave-Half-Line-Initial-Velocity]].

## Proof idea

Extend $g$ and $h$ to $\mathbb{R}$ by odd reflection across $0$. Because $g(0) = 0$ and $g''(0^+) = 0$, the odd extension $\tilde{g}$ lies in $C^2(\mathbb{R})$; because $h(0) = 0$, the odd extension $\tilde{h}$ lies in $C^1(\mathbb{R})$. On $[0, \infty) \times [0, \infty)$, the half-line reflection formula coincides with d'Alembert's formula applied to $(\tilde{g}, \tilde{h})$, which is $C^2(\mathbb{R} \times \mathbb{R})$ and hence $C^2([0, \infty) \times [0, \infty))$.

## Fidelity

This formalizes Evans (2010), §2.4.1 ("A reflection method"), formulas (9)–(10) and the concluding remark on printed p. 69 noting that $u \in C^2$ requires $g''(0) = 0$. The compatibility condition $g''(0^+) = 0$ is expressed via `derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0`, which is well-defined because `Ici 0` has unique derivatives.

Vacuity check: the hypotheses are satisfiable (e.g., $g \equiv 0$, $h \equiv 0$). Since `ContDiffOn ℝ 2 g (Ici 0)` holds and `Ici 0` has unique derivatives, `derivWithin (derivWithin g (Ici 0)) (Ici 0) 0` is a genuine right-hand second derivative at $0$. No divisions appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveHalfLine`

**Lean:** `PDEBase.Hyperbolic.waveHalfLine_contDiffOn`, in `PDEBase.Hyperbolic.WaveHalfLine`

```lean
PDEBase.Hyperbolic.waveHalfLine_contDiffOn {g h : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
  (hh : ContDiffOn ℝ 1 h (Set.Ici 0)) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
  (hg''0 : derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 = 0) :
  ContDiffOn ℝ 2 (fun p => PDEBase.Hyperbolic.waveHalfLine g h p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)
```

**Proof record:** [[Wave-Half-Line-Regularity.proof]]

## Lean dependencies

- [[Wave-Half-Line-Formula]]
<!-- generated:end -->
