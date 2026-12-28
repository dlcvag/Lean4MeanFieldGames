---
type: "theorem"
title: "The X-harmonic extension of a boundary function"
summary: "For an Itô diffusion X, an open set D that X leaves almost surely and a bounded measurable function φ on ∂D, the X-harmonic extension φ̃(x) = E^x[φ(X_{τ_D})] satisfies E^x[φ̃(X_{τ_U})] = φ̃(x) for every open U with x ∈ U and closure U ⊆ D. So its characteristic operator is defined and 𝒜 φ̃ = 0 in D, with no continuity of φ̃ (Øksendal, Example 7.5.6)."
tags: ["analysis", "stochastic", "diffusion", "characteristic-operator", "harmonic-function", "first-exit-time", "oksendal"]
aliases: ["Oksendal Example 7.5.6", "X-harmonic extension", "harmonic extension for a diffusion"]
lean: ["AnalysisBase.Stochastic.integral_harmonicExtension_comp_firstExitTime", "AnalysisBase.Stochastic.hasCharacteristicOperatorAt_harmonicExtension"]
challenge: "Challenges.AnalysisBase.Stochastic.HarmonicExtension"
task: "OKSENDAL-ITO-DIFFUSION-HARMONIC-EXTENSION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X^y$, $y\in\mathbb R^n$, be the Itô diffusions $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ started at $y$ ([[Ito-Diffusion]]), and let $E^y$ be the expectation for $X^y$. Let $D\subseteq\mathbb R^n$ be open, and let $\tau_D$ be the first exit time from $D$ ([[First-Exit-Time]]). Let $\phi:\mathbb R^n\to\mathbb R$ be bounded and measurable, and let
$$\widetilde\phi(y)=E^y[\phi(X_{\tau_D})],\qquad y\in D.$$
Suppose that $\tau_D\lt\infty$ almost surely for $X^y$, for every $y\in D$, and let $x\in D$.

1. Let $U$ be open with $x\in U$ and $\overline U\subseteq D$. Then $E^x[\widetilde\phi(X_{\tau_U})]$ exists, and $E^x[\widetilde\phi(X_{\tau_U})]=\widetilde\phi(x)$.
2. The characteristic operator ([[Ito-Diffusion-Characteristic-Operator]]) is defined for $\widetilde\phi$ at $x$, and $\mathcal A\widetilde\phi(x)=0$.

## Why it matters

It is the probabilistic solution of the Dirichlet problem $\mathcal Au=0$ in $D$, $u=\phi$ on $\partial D$, in the generality in which it is studied in Chapter 9: no regularity of $\widetilde\phi$, of $\phi$ or of $D$ is used. The differential operator $L$ could not be applied to $\widetilde\phi$, which need not be continuous.

## Proof idea

1. The mean value property ([[Ito-Diffusion-Hitting-Distribution]]) says that $\widetilde\phi(x)$ is the integral of $\widetilde\phi$ over $\partial U$ for the law $\mu$ of $X^x_{\tau_U}$. This is $E^x[\widetilde\phi(X_{\tau_U})]$ if $\widetilde\phi$ is measurable up to a $\mu$-null set. That holds for every finite measure $\mu$ on $\mathbb R^n$. The place of exit from $D$ is a function on the space of all paths. For the mixture of the laws of the $X^y$, with $y$ distributed by $\mu$, it agrees with a measurable function $Z$ at almost every path. So $\widetilde\phi(y)=\int\phi(Z(w))\,Q^y(dw)$ for $\mu$-almost every $y$, which is measurable in $y$ because the laws $Q^y$ are.
2. If $U$ is small enough then $\overline U\subseteq D$, and the numerator $E^x[\widetilde\phi(X_{\tau_U})]-\widetilde\phi(x)$ in (7.5.1) is $0$. If $E^x[\tau_U]=\infty$ for every open $U\ni x$, then $\mathcal A\widetilde\phi(x)=0$ by definition.

## Fidelity

Øksendal (6th edition), Example 7.5.6, printed p. 131. Here $D\subset\mathbb R^n$ is open with $\tau_D\lt\infty$ a.s. $Q^x$ for all $x$, $\phi$ is bounded and measurable on $\partial D$, and the $X$-harmonic extension of $\phi$ is $\widetilde\phi(x)=E^x[\phi(X_{\tau_D})]$. For an open $U$ with $x\in U\subset\subset D$, (7.2.8) gives $E^x[\widetilde\phi(X_{\tau_U})]=E^x[E^{X_{\tau_U}}[\phi(X_{\tau_D})]]=E^x[\phi(X_{\tau_D})]=\widetilde\phi(x)$. The book concludes that $\widetilde\phi\in\mathcal D_{\mathcal A}$ and $\mathcal A\widetilde\phi=0$ in $D$, and points out that $\widetilde\phi$ can be discontinuous in $D$ (Example 9.2.1). Differences, all deliberate and to be confirmed by the owner:

- *$\phi$* is a bounded Borel function on $\mathbb R^n$. A bounded Borel function on $\partial D$ has the extension by $0$, and the values off $\partial D$ do not matter, since a diffusion started in $D$ leaves $D$ through $\partial D$.
- *$\widetilde\phi$* is any function that is given by the formula on $D$. Its values off $D$ are not used.
- *$\tau_D\lt\infty$ almost surely* is asked for every start $y\in D$, as in the book, which asks it for all $x$; starts outside $D$ are not used. Until 20 December 2026 it was asked only at the point $x$ of the conclusion. Codex's comparison of that day objected that $\widetilde\phi(y)$ then depends, at a start $y$ that never leaves $D$, on the arbitrary time that Lean's `untopA` gives at $\infty$: for $D=(-1,1)\times\mathbb R$, $b(z)=(z_1,1)$, $\sigma=0$, the path from $0$ stays in $D$ forever, and $\phi(z)=\max(0,1-|z_1|)(2+\arctan z_2)$ and $\phi=0$ have the same boundary values but different $\widetilde\phi(0)$. The owner accepted the objection and restored the book's hypothesis (ruling ST10 of `docs/STOCHASTIC_PLAN.md`). With it, $\widetilde\phi$ on $D$ depends only on the laws and on $\phi$ on $\partial D$.
- *$U\subset\subset D$* is $\overline U\subseteq D$. That $\overline U$ is compact is not needed.
- *$\widetilde\phi\in\mathcal D_{\mathcal A}$* is read as: $\mathcal A\widetilde\phi(x)$ is defined at every $x\in D$. In Definition 7.5.1 the domain asks this at every $x\in\mathbb R^n$.
- *The measurability of $\widetilde\phi$*, without which $E^x[\widetilde\phi(X_{\tau_U})]$ has no meaning, is not mentioned in the book. It is proved here.
- *The family* $X^y$ is on one probability space, with one Brownian motion, as Theorem 5.2.1 gives it ([[Ito-Diffusion-Homogeneity]]). $E^y$ depends only on the law of $X^y$.
- That $\widetilde\phi$ need not be continuous is Example 9.2.1, and is not part of this note.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.HarmonicExtension`

**Lean:** `AnalysisBase.Stochastic.integral_harmonicExtension_comp_firstExitTime`, in `AnalysisBase.Stochastic.HarmonicExtension`

```lean
AnalysisBase.Stochastic.integral_harmonicExtension_comp_firstExitTime.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  {X : EuclideanSpace ℝ (Fin n) → NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX :
    ∀ (y : EuclideanSpace ℝ (Fin n)), AnalysisBase.Stochastic.IsItoDiffusion (X y) b σ 0 y B ℱ P)
  {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hφ : Measurable φ) (hφb : ∃ M, ∀ (y : EuclideanSpace ℝ (Fin n)), |φ y| ≤ M)
  {φ' : EuclideanSpace ℝ (Fin n) → ℝ}
  (hφ' :
    ∀ y ∈ D,
      φ' y =
        ∫ (ω : Ω), φ (X y (AnalysisBase.Stochastic.firstExitTime D 0 fun t => X y t ω).untopA ω) ∂P)
  (hτ : ∀ y ∈ D, ∀ᵐ (ω : Ω) ∂P, (AnalysisBase.Stochastic.firstExitTime D 0 fun t => X y t ω) ≠ ⊤)
  {x : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
  (hUD : closure U ⊆ D) (hx : x ∈ U) :
  MeasureTheory.Integrable
      (fun ω => φ' (X x (AnalysisBase.Stochastic.firstExitTime U 0 fun t => X x t ω).untopA ω)) P ∧
    ∫ (ω : Ω), φ' (X x (AnalysisBase.Stochastic.firstExitTime U 0 fun t => X x t ω).untopA ω) ∂P =
      φ' x
```

**Proof record:** [[Ito-Diffusion-Harmonic-Extension.proof]]

## Lean dependencies

- [[First-Exit-Time]]
- [[Ito-Diffusion]]
- [[Ito-Diffusion-Characteristic-Operator]]
<!-- generated:end -->
