---
type: "theorem"
title: "Chain rule in $W^{1,p}(\\Omega)$"
summary: "If G is C¹ with G(0) = 0 and bounded derivative and u is in W^{1,p}(Ω), 1 ≤ p ≤ ∞, then G∘u is in W^{1,p}(Ω) with weak gradient G'(u)∇u."
tags: ["analysis", "sobolev-spaces", "chain-rule"]
aliases: ["Proposition 9.5 of Brezis"]
lean: ["AnalysisBase.Sobolev.w1p_exists_comp_contDiff"]
challenge: "Challenges.AnalysisBase.Sobolev.BrezisSobolevCalculus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega$ be an open subset of a finite-dimensional real inner product space $E$ with an additive
Haar measure $\mu$ (Brezis: $\Omega\subseteq\mathbb R^N$ with Lebesgue measure), let
$1\le p\le\infty$, and let $G\in C^1(\mathbb R)$ satisfy $G(0)=0$ and $|G'(s)|\le M$ for all $s$.
For every $u\in W^{1,p}(\Omega)$ ([[Sobolev-Spaces-Open-Sets]]) there is $v\in W^{1,p}(\Omega)$ with
$$v=G\circ u,\qquad \nabla v=G'(u)\,\nabla u\qquad\text{almost everywhere in }\Omega,$$
that is, $G\circ u\in W^{1,p}(\Omega)$ and $\partial_i(G\circ u)=G'(u)\,\partial_iu$.

## Why it matters

It is the tool that makes truncations, positive parts and smooth nonlinear functions of Sobolev
functions Sobolev functions, in particular in Brezis's proofs of the characterization of $W^{1,p}_0$
(Theorem 9.17, [[Zero-Trace-Continuous-Functions]]) and of the maximum principles.

## Proof idea

Brezis: $|G(s)|\le M|s|$ puts $G\circ u$ and $G'(u)\partial_iu$ in $L^p$. For $p<\infty$ one takes
$u_n\in C_c^\infty(\mathbb R^N)$ with $u_n\to u$ in $L^p(\Omega)$ and almost everywhere and
$\nabla u_n\to\nabla u$ in $L^p(\omega)$ for every $\omega\Subset\Omega$, writes the formula for $u_n$,
and passes to the limit by dominated convergence; for $p=\infty$ one applies the case $p<\infty$ on a
neighbourhood of the support of the test function. The library proves the weak-derivative statement
(`HasWeakDerivOn.comp_contDiff`) by local mollification for every $p$, with the weak-derivative
predicate of the library; the Lean theorem is that statement carried to $W^{1,p}$ through the bridge
between the library's `MemW1pOn` and TauCeti's `W1p`
(`AnalysisBase.Sobolev.OpenWeak.exists_w1p_of_memW1pOn`). For $p<\infty$ TauCeti has the same
theorem (`W1p.contDiffComp`), restated in `Interface/Sobolev/Boundary.lean`; the Lean theorem here
covers $p=\infty$ too.

## Fidelity

Source: Brezis (2011), Section 9.1, Proposition 9.5, printed p. 270. Differences:

- **Setting.** $\Omega$ is an open subset of $E$, any finite-dimensional real inner product space
  with any Haar measure, rather than of $\mathbb R^N$ with Lebesgue measure.
- **Form.** Brezis writes $G\circ u\in W^{1,p}(\Omega)$ and the formula for the derivative. Elements
  of `W1p` are classes, so Lean says that some $v\in W^{1,p}(\Omega)$ has value $G\circ u$ and
  gradient $G'(u)\nabla u$ almost everywhere; the gradient is the vector $\nabla$, equivalent to
  the list of partial derivatives.
- **Hypotheses.** $G\in C^1(\mathbb R)$ is `ContDiff ℝ 1 F` and $|G'|\le M$ is `∀ t, |deriv F t| ≤ M`,
  as in Brezis, with $G(0)=0$. $M$ is a real number (nonnegative automatically).

**Junk values and vacuity.** `deriv F` is the true derivative since $F$ is $C^1$. The conclusion
asserts membership in $W^{1,p}$ and equalities of classes. Both are not trivial: for $F=\mathrm{id}$
it says $u$ is a representative of itself.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BrezisSobolevCalculus`

**Lean:** `AnalysisBase.Sobolev.w1p_exists_comp_contDiff`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

```lean
AnalysisBase.Sobolev.w1p_exists_comp_contDiff.{u_1} {E : Type u_1} [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure] {Omega : TopologicalSpace.Opens E}
  {p : ENNReal} [Fact (1 ≤ p)] {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0) {M : ℝ}
  (hM : ∀ (t : ℝ), |deriv F t| ≤ M) (u : ↥(AnalysisBase.Sobolev.W1p mu Omega p)) :
  ∃ v,
    (↑↑(TauCeti.W1p.value v) =ᵐ[mu.restrict ↑Omega] fun x => F (↑↑(TauCeti.W1p.value u) x)) ∧
      ↑↑(TauCeti.W1p.gradient v) =ᵐ[mu.restrict ↑Omega] fun x =>
        deriv F (↑↑(TauCeti.W1p.value u) x) • ↑↑(TauCeti.W1p.gradient u) x
```

**Proof record:** [[Chain-Rule-W1p.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
