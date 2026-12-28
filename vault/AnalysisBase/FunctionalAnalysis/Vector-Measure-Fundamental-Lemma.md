---
type: "theorem"
title: "Fundamental lemma for vector measures"
summary: "A finite vector measure without mass outside an open set that integrates every smooth compactly supported test function of the set to zero is the zero measure."
tags: ["analysis", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.measure_eq_zero_of_test"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.VectorRiesz"
task: ""
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^d$ be open and let $\mu$ be an $\mathbb R^d$-valued Borel measure with finite total variation $\lvert\mu\rvert$ and $\lvert\mu\rvert(\mathbb R^d\setminus\Omega)=0$. If $\int\varphi\,d\mu=0$ for every $C^\infty$ function $\varphi:\mathbb R^d\to\mathbb R$ with compact support contained in $\Omega$, then $\mu=0$.

## Why it matters

It gives the uniqueness of the representing measure in [[Vector-Riesz-Test-Fields]], and of the derivative measure in [[BV-Derivative-Uniqueness]], which is its $C^1$-test special case.

## Proof idea

For a compact $K\subseteq\Omega$ choose an open $U\supseteq K$ with $\lvert\mu\rvert(U\setminus K)$ smaller than $\lvert\mu(K)\rvert$ if $\mu(K)\ne0$. A smooth cutoff, equal to $1$ on $K$ with compact support in $\Omega\cap U$, differs from $\mathbf 1_K$ only on $U\setminus K$, so $\lvert\mu(K)\rvert=\lvert\int(\mathbf 1_K-\varphi)\,d\mu\rvert\le\lvert\mu\rvert(U\setminus K)$, a contradiction. Inner regularity of $\lvert\mu\rvert$ then gives $\mu(A)=0$ for every Borel $A\subseteq\Omega$, and the part outside $\Omega$ carries no mass.

## Fidelity

A project lemma, not printed in the cited source: the fundamental lemma of the calculus of variations for finite vector measures, a consequence of the density of smooth compactly supported functions in $C_c$ in the supremum norm and of the regularity of finite Borel measures on $\mathbb R^d$. It is what makes the measure in [[Vector-Riesz-Representation]] unique, and so the derivative measure of a function of bounded variation. Evans–Gariepy, revised edition, Theorem 5.1 (printed pp. 194–195) is cited as background only: it constructs that derivative measure from the Riesz theorem and states no uniqueness lemma of this kind. The proof here is independent.

The Lean statement uses $C^\infty$ tests, which is the weaker hypothesis, so it implies the version for $C^1$ or continuous tests. The integral of $\varphi$ against $\mu$ is not a junk value, since $\varphi$ is continuous with compact support and $\lvert\mu\rvert$ is finite.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.VectorRiesz`

**Lean:** `AnalysisBase.FunctionalAnalysis.measure_eq_zero_of_test`, in `AnalysisBase.FunctionalAnalysis.VectorRieszOpen`

```lean
AnalysisBase.FunctionalAnalysis.measure_eq_zero_of_test {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsOpen Ω)
  (μ : MeasureTheory.VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
  [MeasureTheory.IsFiniteMeasure μ.variation] (hsupp : μ.variation Ωᶜ = 0)
  (htest :
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (↑⊤) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ᵛ (x : EuclideanSpace ℝ (Fin d)), φ x ∂•μ = 0) :
  μ = 0
```

**Proof record:** [[Vector-Measure-Fundamental-Lemma.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
