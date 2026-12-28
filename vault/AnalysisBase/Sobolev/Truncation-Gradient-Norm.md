---
type: "theorem"
title: "The gradient of a truncation has no larger norm"
summary: "For u ∈ W^{1,p}(Ω), p < ∞ and k ≥ 0, |∇(u − k)⁺| ≤ |∇u| a.e., so ‖∇(u − k)⁺‖_{L^p} ≤ ‖∇u‖_{L^p}."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.norm_gradient_posPartAbove_le_ae", "AnalysisBase.Sobolev.norm_gradient_posPartAbove_le"]
challenge: "Challenges.AnalysisBase.Sobolev.PosPartGradient"
task: "W1P-GRADIENT-POSPART-NORM"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space with an additive Haar measure $\mu$, $\Omega \subseteq E$ open, $1 \le p < \infty$ and $k \ge 0$. For $u \in$ [[Sobolev-Spaces-Open-Sets|$W^{1,p}(\Omega)$]], the weak gradient of the [[W1p-Truncation-Above|truncation]] $(u - k)^+$ satisfies $|\nabla (u-k)^+(x)| \le |\nabla u(x)|$ for $\mu$-a.e. $x \in \Omega$, and hence $\|\nabla (u-k)^+\|_{L^p(\Omega)} \le \|\nabla u\|_{L^p(\Omega)}$.

## Why it matters

Energy and De Giorgi-type estimates test with truncations and need their gradients controlled by $\nabla u$; $k = 0$ is the positive part.

## Proof idea

The interface gives $\nabla (u-k)^+ = \mathbf{1}_{\{u > k\}} \nabla u$ a.e. (`w1p_gradient_posPartAbove_ae`, from TauCeti); compare pointwise and use monotonicity of the $L^p$ norm.

## Fidelity

The truncation level must be $k \ge 0$ because the interface's truncation is TauCeti's, which keeps $(u-k)^+$ in $W^{1,p}$ on sets of infinite measure. The second inequality is between the $L^p(\Omega)$ norms of the gradients as elements of $L^p$, not the full Sobolev norms.

**The endpoint $p = \infty$.** The result also holds for $p = \infty$, and it is left out here only because the truncation $(u-k)^+$ is not yet constructed in $W^{1,\infty}(\Omega)$: the interface's truncation is TauCeti's `W1p.posPartAbove`, whose weak chain rule (`TauCeti.W1p.hasWeakFDerivOn_posPartAbove`) TauCeti proves only for $p < \infty$. The endpoint needs a different construction, for instance localizing to $W^{1,1}$ on relatively compact subdomains, or the project's `AnalysisBase.Sobolev.OpenWeak.MemW1pOn.posPart`, which allows $p = \infty$, joined to TauCeti's $W^{1,p}$ by a bridge the library does not have yet. By section 14 of `plan.md` it is then a separate result, not stated here, and this note does not cover it. Once the truncation exists at $p = \infty$, the same pointwise comparison proves the bound there.

No printed source states this result in this form: it is a project lemma (section 7 of `plan.md`), and the panel's agreement is the evidence that it is the statement wanted. Its Lean proof was adapted from an unpublished formalization, which is not cited as a source for the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.PosPartGradient`

**Lean:** `AnalysisBase.Sobolev.norm_gradient_posPartAbove_le_ae`, in `AnalysisBase.Sobolev.PosPartGradient`

```lean
AnalysisBase.Sobolev.norm_gradient_posPartAbove_le_ae.{u_1} {E : Type u_1} [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure] {Omega : TopologicalSpace.Opens E}
  {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k)
  (u : ↥(AnalysisBase.Sobolev.W1p mu Omega p)) :
  ∀ᵐ (x : E) ∂mu.restrict ↑Omega,
    ‖↑↑(TauCeti.W1p.gradient (AnalysisBase.Sobolev.w1p_posPartAbove hp hk u)) x‖ ≤
      ‖↑↑(TauCeti.W1p.gradient u) x‖
```

**Proof record:** [[Truncation-Gradient-Norm.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
- [[W1p-Truncation-Above]]
<!-- generated:end -->
