---
type: "theorem"
title: "Green's Laplacian flux identity on a box"
summary: "A function's Laplacian integrates to the signed sum of its first derivatives over the box faces."
tags: ["analysis", "domains", "green-formulas"]
aliases: []
lean: ["AnalysisBase.Domains.box_green_laplacian_flux"]
challenge: "Challenges.AnalysisBase.Domains.BoxGreen"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a nonnegative integer, set $d=n+1$, and let $a,b\in\mathbb{R}^d$ satisfy
$a_i\le b_i$ for every $i$. Write $Q=\prod_{i=1}^d[a_i,b_i]$. Let
$u:\mathbb{R}^d\to\mathbb{R}$ be of class $C^2$ on an open neighbourhood of $Q$.
For $i=1,\ldots,d$, let $Q_i=\prod_{j\ne i}[a_j,b_j]$, and let
$\iota_i^c:Q_i\to\mathbb{R}^d$ insert $c$ as coordinate $i$, keeping the remaining
coordinates in their usual order. With $e_i$ the $i$th coordinate vector, write
$\partial_i u(x)=Du(x)[e_i]$ and $\Delta u=\sum_{i=1}^d\partial_i(\partial_i u)$,
using ambient derivatives. Then
$$
\int_Q \Delta u(x)\,dx
=\sum_{i=1}^d\left(
  \int_{Q_i}\partial_i u(\iota_i^{b_i}(z))\,dz
  -\int_{Q_i}\partial_i u(\iota_i^{a_i}(z))\,dz
\right).
$$
The integrals use product Lebesgue measure in their respective dimensions. Zero side
lengths are allowed. When $d=1$, each $Q_i$ is the zero-dimensional singleton with
measure one, so the face integrals are endpoint values.

## Why it matters

This identifies the volume integral of the Laplacian with the signed flux through the
coordinate faces. It supplies the boundary calculation behind conservation and
compatibility conditions for classical elliptic equations on boxes.

## Proof idea

Apply the box divergence theorem to the coordinate field $F_i=\partial_i u$.
The $C^2$ hypothesis makes each component $C^1$ near the box. The implementation
derives its private divergence theorem from Mathlib's
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`.

## Fidelity

Evans, *Partial Differential Equations*, second edition (2010), Appendix C.2,
Theorem 3(i), printed p. 712. The source's standing assumption on printed p. 711 is a
bounded open set with $C^1$ boundary. This is a coordinate-box analogue: boxes in
dimension at least two have corners, so they are not literal instances of that
smooth-boundary setting. Lean integrates over the closed box and uses upper-minus-lower
face integrals instead of a surface integral and a normal field. For positive side
lengths these have the outward-normal signs; the formula also allows degenerate boxes.

Evans's $C^k(\overline U)$ convention on printed p. 702 uses uniform continuity of
derivatives on bounded subsets of $U$, giving continuous extensions to the boundary.
Lean instead takes a globally defined function and assumes `ContDiffAt` of order two
at every point of `Icc a b`, namely ambient $C^2$ regularity near the box. It does not
formalize an extension theorem identifying these formulations. The unused $v$ in the
source's shared Theorem 3 header is omitted.

The ambient type is `Fin (n + 1) → ℝ`, not `EuclideanSpace`; coordinate derivatives
are `fderiv` applied to `Pi.single i 1`. Face coordinates use `Fin.succAbove` and
`Fin.insertNth`, and the Laplacian is expanded as a finite sum. No project definition
occurs in the signature. The regularity hypotheses give actual first and second
derivatives and continuous integrands on compact boxes, hence integrability. Thus
neither derivatives nor integrals rely on fallback zero values. Vanishing volume for
a degenerate box is a legitimate endpoint case.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.BoxGreen`

**Lean:** `AnalysisBase.Domains.box_green_laplacian_flux`, in `AnalysisBase.Domains.BoxGreen`

```lean
AnalysisBase.Domains.box_green_laplacian_flux {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
  {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) :
  ∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b,
      ∑ i, (fderiv ℝ (fun y => (fderiv ℝ u y) (Pi.single i 1)) x) (Pi.single i 1) =
    ∑ i,
      ((∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          (fderiv ℝ u (i.insertNth (b i) x)) (Pi.single i 1)) -
        ∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          (fderiv ℝ u (i.insertNth (a i) x)) (Pi.single i 1))
```

**Proof record:** [[Box-Green-Laplacian-Flux.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
