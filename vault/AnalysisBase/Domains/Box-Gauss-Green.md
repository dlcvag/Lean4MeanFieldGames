---
type: "theorem"
title: "Gauss–Green theorem on a box"
summary: "The integral of a vector field's divergence over a closed box equals its outward flux through the coordinate faces."
tags: ["analysis", "domains", "integration-by-parts"]
aliases: []
lean: ["AnalysisBase.Domains.box_gauss_green"]
challenge: "Challenges.AnalysisBase.Domains.BoxIntegrationByParts"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a nonnegative integer and let $a,b\in\mathbb R^{n+1}$ satisfy $a_j\le b_j$ for
every coordinate $j$. Set
$$
B=\prod_{j=1}^{n+1}[a_j,b_j].
$$
Let $F:\mathbb R^{n+1}\to\mathbb R^{n+1}$ be of class $C^1$ on an open neighborhood of $B$.
For each $i\in\{1,\ldots,n+1\}$, write
$\widehat B_i=\prod_{j\ne i}[a_j,b_j]\subseteq\mathbb R^n$, with coordinates in their original
order, and let $\iota_i^c:\mathbb R^n\to\mathbb R^{n+1}$ insert $c$ in the $i$-th coordinate.
Writing $e_i$ for the $i$-th coordinate vector and
$\partial_iF_i(x)=(DF(x)e_i)_i$, we have
$$
\begin{aligned}
\int_B\sum_{i=1}^{n+1}\partial_iF_i(x)\,dx
={}&\sum_{i=1}^{n+1}\left(
\int_{\widehat B_i}F_i(\iota_i^{b_i}(x'))\,dx'
-\int_{\widehat B_i}F_i(\iota_i^{a_i}(x'))\,dx'
\right).
\end{aligned}
$$
All integrals use Lebesgue measure in the indicated coordinate spaces. Equal endpoints are
allowed. When $n=0$, the face domain is the singleton $\mathbb R^0$ with mass $1$, so the two
face integrals are endpoint evaluations.

## Why it matters

This supplies the divergence theorem for rectangular domains and the coordinate identity used
in [[Box-Integration-By-Parts]]. The explicit faces make boundary terms available without
introducing a surface-measure or normal-vector interface.

## Proof idea

Apply Mathlib's `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` with derivative
`fderiv ℝ F` and an empty exceptional set. The neighborhood regularity gives differentiability
at every box point and continuity of the divergence on the compact box, hence its integrability.
Mathlib's conclusion is exactly the sum of upper-face integrals minus lower-face integrals.

## Fidelity

The source is Evans, *Partial Differential Equations*, second edition (2010), Appendix C.2,
Theorem 1(ii), equation (2), printed p. 712. The section's standing assumption on printed p. 711
is that $U$ is bounded and open with $C^1$ boundary. This is a box analogue of that theorem,
not a literal specialization to a smooth domain: a nondegenerate box in dimension at least two
has corners. Lean replaces the boundary integral of $F\cdot\nu$ against surface measure by
explicit coordinate-face integrals with upper-minus-lower orientation. It makes no assertion
about arbitrary smooth domains or a surface measure on their boundaries.

Evans defines $C^1(\overline U)$ through continuous extension of the function and its interior
first derivatives to the closure (Appendix A, printed p. 702). Lean instead takes a function
defined on the whole ambient space and assumes `ContDiffAt ℝ 1 F x` at every $x\in B$,
equivalently $C^1$ regularity on an ambient open neighborhood of $B$. This explicitly assumes
ambient regularity rather than proving an extension from Evans's data; no regularity away from
that neighborhood is required.

The ambient space is `Fin (n + 1) → ℝ`, with its coordinate norm and product Lebesgue measure,
rather than `EuclideanSpace`. No norm appears in the identity. Lean's coordinates are numbered
from $0$ to $n$; the statement relabels them from $1$ to $n+1$. The partial derivative is the
Fréchet derivative applied to the coordinate vector, and the faces use `Fin.succAbove` and
`Fin.insertNth`. There are no project-specific definitions in the signature.

The volume integral is over the closed box. For a nondegenerate box it agrees with the integral
over its interior because its boundary has Lebesgue measure zero. The hypothesis $a\le b$
allows collapsed sides, beyond the source's domain setting, and also allows the one-dimensional
case $n=0$. With a collapsed side the volume integral is zero; coincident opposite faces cancel
and the other face integrals vanish. All volume and face integrands are continuous on compact
domains and thus integrable. The regularity hypothesis makes the derivatives genuine, so
neither derivative nor integral fallback values supply the identity.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.BoxIntegrationByParts`

**Lean:** `AnalysisBase.Domains.box_gauss_green`, in `AnalysisBase.Domains.BoxIntegrationByParts`

```lean
AnalysisBase.Domains.box_gauss_green {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
  {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hF : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 F x) :
  ∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b, ∑ i, (fderiv ℝ F x) (Pi.single i 1) i =
    ∑ i,
      ((∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          F (i.insertNth (b i) x) i) -
        ∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) x) i)
```

**Proof record:** [[Box-Gauss-Green.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
