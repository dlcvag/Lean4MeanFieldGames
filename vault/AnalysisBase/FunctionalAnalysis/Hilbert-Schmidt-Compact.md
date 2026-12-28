---
type: "theorem"
title: "Compactness of Hilbert-Schmidt Integral Operators"
summary: "A square-integrable kernel K on a sigma-finite product measure space defines a bounded compact Hilbert-Schmidt integral operator on L^2 with operator norm at most ||K||_2."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "compact-operators", "integral-operators"]
aliases: ["Brezis Theorem 6.12", "Hilbert-Schmidt Operator"]
lean: ["AnalysisBase.FunctionalAnalysis.hilbertSchmidt_integralOperator_isCompactOperator"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(\Omega, \mu)$ be a $\sigma$-finite measure space and let $K : \Omega \times \Omega \to \mathbb{R}$ satisfy $K \in L^2(\Omega \times \Omega, \mu \times \mu)$. Then there exists a bounded linear operator $T \in \mathcal{L}(L^2(\Omega, \mu))$ such that:
- for every $u \in L^2(\Omega, \mu)$, $(T u)(x) = \int_\Omega K(x, y) u(y) \, d\mu(y)$ for $\mu$-almost every $x \in \Omega$;
- $\|T\|_{\mathcal{L}(L^2)} \le \|K\|_{L^2(\Omega \times \Omega)}$;
- $T$ is a compact operator;
- for every Hilbert basis $b = (b_i)_{i \in w}$ of $L^2(\Omega, \mu)$, the series $\sum_{i \in w} \|T(b_i)\|^2$ converges.

## Why it matters

Hilbert–Schmidt integral operators are the primary concrete source of compact operators on $L^2$, arising as Green's function inverses of elliptic operators and convolution kernels on bounded domains.

## Proof idea

By Cauchy–Schwarz and Tonelli/Fubini on the $\sigma$-finite product space, $y \mapsto K(x, y) u(y)$ is integrable for $\mu$-a.e. $x$ and $\int_\Omega \lvert \int_\Omega K(x, y) u(y)\,d\mu(y) \rvert^2 d\mu(x) \le \|K\|_{L^2}^2 \|u\|_{L^2}^2$, defining $T$ with $\|T\| \le \|K\|_{L^2}$. By Parseval's identity in $L^2(\Omega, \mu)$ applied to the slices $K(x, \cdot)$ and Tonelli's theorem, $\sum_i \|T(b_i)\|^2 = \|K\|_{L^2}^2 < \infty$ for every Hilbert basis $b$. Truncating the basis expansion produces finite-rank operators converging to $T$ in operator norm, proving that $T$ is compact.

## Fidelity

The source is Brezis (2011), Theorem 6.12 and Comment 2 on Chapter 6, printed p. 169. The setting is the $L^2$ space of a $\sigma$-finite measure space $(\Omega,\mu)$ with real scalars, which is the standing convention of Brezis's Chapter 4 (printed p. 89), not only an open subset of $\mathbb{R}^N$; so the measure-space setting here is the source's own. What differs is that Comment 2 defines a Hilbert–Schmidt operator on a separable Hilbert space through one Hilbert basis, while the fourth conclusion here is for every Hilbert basis of $L^2(\Omega,\mu)$, with no separability assumed. Vacuity check: for $K \in L^2(\mu \times \mu)$ and $u \in L^2(\mu)$, Fubini gives $K(x, \cdot) \in L^2(\mu)$ for $\mu$-a.e. $x$, so $y \mapsto K(x, y) u(y)$ is $\mu$-integrable for $\mu$-a.e. $x$ and the Bochner integral never vacuously defaults to $0$.

**Scope: only the forward direction of Theorem 6.12.** Brezis's Theorem 6.12 has two parts: every kernel $K\in L^2(\Omega\times\Omega)$ defines a Hilbert–Schmidt operator, and conversely every Hilbert–Schmidt operator on $L^2(\Omega)$ is given in this way by a kernel $K\in L^2(\Omega\times\Omega)$, which is unique almost everywhere. This note proves only the first part, together with the norm bound, compactness and the sum over a Hilbert basis (the compactness of Hilbert–Schmidt operators is in Comment 2). It does not state the converse or the uniqueness of the representing kernel, for instance that on $\Omega=\mathbb{N}$ with counting measure the operator $e_n\mapsto (n+1)^{-1}e_n$ has the kernel $K(n,n)=(n+1)^{-1}$ and $K(m,n)=0$ for $m\ne n$. It is a restricted case in the sense of section 7 of `plan.md`, does not count as the source's Theorem 6.12, and the inventory row of that theorem stays open until the converse has a note.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact`

**Lean:** `AnalysisBase.FunctionalAnalysis.hilbertSchmidt_integralOperator_isCompactOperator`, in `AnalysisBase.FunctionalAnalysis.SpectralCompact`

```lean
AnalysisBase.FunctionalAnalysis.hilbertSchmidt_integralOperator_isCompactOperator.{u_1}
  {Ω : Type u_1} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.SigmaFinite μ]
  (K : Ω × Ω → ℝ) (hK : MeasureTheory.MemLp K 2 (μ.prod μ)) :
  ∃ T,
    (∀ (u : ↥(MeasureTheory.Lp ℝ 2 μ)), ↑↑(T u) =ᵐ[μ] fun x => ∫ (y : Ω), K (x, y) * ↑↑u y ∂μ) ∧
      ‖T‖ ≤ ‖MeasureTheory.MemLp.toLp K hK‖ ∧
        IsCompactOperator ⇑T ∧
          ∀ (w : Set ↥(MeasureTheory.Lp ℝ 2 μ)) (b : HilbertBasis ↑w ℝ ↥(MeasureTheory.Lp ℝ 2 μ)),
            Summable fun i => ‖T (b i)‖ ^ 2
```

**Proof record:** [[Hilbert-Schmidt-Compact.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
