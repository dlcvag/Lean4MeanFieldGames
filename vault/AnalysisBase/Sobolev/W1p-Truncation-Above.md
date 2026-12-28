---
type: "definition"
title: "Truncation above a level in $W^{1,p}(\\Omega)$"
summary: "For 1 ≤ p < ∞, k ≥ 0 and u ∈ W^{1,p}(Ω), the element (u − k)⁺ of W^{1,p}(Ω), whose value is max(u − k, 0) and whose weak gradient is 1_{u > k} ∇u almost everywhere."
tags: ["analysis", "sobolev-spaces", "interface", "project-lemma"]
aliases: ["truncation above a level"]
lean: ["AnalysisBase.Sobolev.w1p_posPartAbove"]
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space with an additive Haar measure $\mu$, $\Omega \subseteq E$ open, $1 \le p < \infty$ and $k \ge 0$. For $u \in$ [[Sobolev-Spaces-Open-Sets|$W^{1,p}(\Omega)$]], the *truncation of $u$ above $k$* is the element $(u - k)^+$ of $W^{1,p}(\Omega)$ whose value is
$$
(u - k)^+(x) = \max\bigl(u(x) - k, 0\bigr)
$$
for $\mu$-a.e. $x \in \Omega$, and whose weak gradient is $\mathbf{1}_{\{u > k\}} \nabla u$ almost everywhere on $\Omega$. For $k = 0$ it is the positive part $u^+$.

## Why it matters

Truncations are the test functions of energy, comparison and De Giorgi estimates; [[Truncation-Gradient-Norm]] bounds their gradients by $\nabla u$.

## Behaviour

The value and gradient formulas are `AnalysisBase.Sobolev.w1p_value_posPartAbove_ae` and `AnalysisBase.Sobolev.w1p_gradient_posPartAbove_ae`, restating `TauCeti.W1p.value_posPartAbove_ae` and `TauCeti.W1p.gradient_posPartAbove_ae`. Since a.e. equal functions are the same element of $W^{1,p}(\Omega)$, the value formula determines the element, so the definition does not depend on a representative of $u$. The proofs `hp : p ≠ ⊤` and `hk : 0 ≤ k` are arguments of the Lean definition and do not change its value.

## Fidelity

A restatement through the interface layer: `AnalysisBase.Sobolev.w1p_posPartAbove`, in `AnalysisBase.Interface.Sobolev.Boundary`, is an abbreviation for `TauCeti.W1p.posPartAbove` (file `TauCeti/Analysis/Sobolev/W1p/ChainRule.lean`, TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`). Nothing is defined here beyond the abbreviation. The level is $k \ge 0$ because then $0 \le (u - k)^+ \le |u|$, so $(u - k)^+ \in L^p(\Omega)$ even when $\Omega$ has infinite measure: for $k < 0$ and $u = 0$ on $\Omega = E$, $(u - k)^+ = -k$ is not in $L^p$. The exponent is finite because TauCeti proves the weak chain rule behind the gradient formula (`TauCeti.W1p.hasWeakFDerivOn_posPartAbove`) only for $p < \infty$; truncation of $W^{1,\infty}(\Omega)$ functions is also true, but needs a separate construction, which this definition does not provide. No printed source defines the truncation in exactly this form, so the note is marked as a project definition; it is the standard truncation of Sobolev functions.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.w1p_posPartAbove`, in `AnalysisBase.Interface.Sobolev.Boundary`

```lean
AnalysisBase.Sobolev.w1p_posPartAbove.{u_1} {E : Type u_1} [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure] {Omega : TopologicalSpace.Opens E}
  {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k)
  (u : ↥(AnalysisBase.Sobolev.W1p mu Omega p)) : ↥(AnalysisBase.Sobolev.W1p mu Omega p)
```

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
