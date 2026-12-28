---
type: "theorem"
title: "Green's first identity on a box"
summary: "The integral of a product of coordinate gradients equals a Laplacian term plus signed boundary face terms."
tags: ["analysis", "domains", "green-formulas"]
aliases: []
lean: ["AnalysisBase.Domains.box_green_first_identity"]
challenge: "Challenges.AnalysisBase.Domains.BoxGreen"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a nonnegative integer, set $d=n+1$, and let $a,b\in\mathbb{R}^d$ satisfy
$a_i\le b_i$ for every $i$. Write $Q=\prod_{i=1}^d[a_i,b_i]$. Let
$u,v:\mathbb{R}^d\to\mathbb{R}$ be respectively of class $C^1$ and $C^2$ on an open
neighbourhood of $Q$. For $i=1,\ldots,d$, let $Q_i=\prod_{j\ne i}[a_j,b_j]$, and let
$\iota_i^c:Q_i\to\mathbb{R}^d$ insert $c$ as coordinate $i$, keeping the remaining
coordinates in their usual order. For a function $w$, write
$\partial_i w(x)=Dw(x)[e_i]$, where $e_i$ is the $i$th coordinate vector, and
$\Delta w=\sum_{i=1}^d\partial_i(\partial_i w)$ when these derivatives exist.
All derivatives are ambient derivatives. Then
$$
\begin{aligned}
&\int_Q\sum_{i=1}^d\partial_i v(x)\,\partial_i u(x)\,dx\\
&\quad=-\int_Q u(x)\Delta v(x)\,dx\\
&\qquad+\sum_{i=1}^d\left(
  \int_{Q_i}u(\iota_i^{b_i}(z))\,\partial_i v(\iota_i^{b_i}(z))\,dz
  -\int_{Q_i}u(\iota_i^{a_i}(z))\,\partial_i v(\iota_i^{a_i}(z))\,dz
\right).
\end{aligned}
$$
The integrals use product Lebesgue measure in their respective dimensions. Zero side
lengths are allowed. When $d=1$, each $Q_i$ is the zero-dimensional singleton with
measure one, so the face integrals are endpoint values.

## Why it matters

This is the energy integration by parts identity for the Laplacian on a box.
Taking the first factor as a boundary-zero test function gives
[[Box-Poisson-Weak-Formulation]].

## Proof idea

For each coordinate, apply the private box integration by parts lemma to $u$ and
$\partial_i v$, then sum over $i$. Continuity on compact boxes supplies the
integrability needed to exchange finite sums and integrals. The private lemma
ultimately follows from Mathlib's box divergence theorem.

## Fidelity

Evans, *Partial Differential Equations*, second edition (2010), Appendix C.2,
Theorem 3(ii), printed p. 712. The source assumes a bounded open set with $C^1$
boundary (printed p. 711); the present result is the coordinate-box analogue, proved
directly despite corners. It uses the closed box and signed face integrals instead
of the source's open domain and surface integral. Non-strict $a\le b$ permits
degenerate boxes. The shared source header requires both functions to be $C^2$;
Lean needs only $C^1$ for $u$ and $C^2$ for $v$.

Evans's $C^k(\overline U)$ convention (printed p. 702) concerns derivatives extending
continuously to the boundary. Lean takes globally defined functions with ambient
`ContDiffAt` of orders one and two at every point of `Icc a b`, respectively. Thus
the Statement explicitly requires regularity on a neighbourhood of the box;
equivalence with the source's boundary regularity is not proved here.

The Lean ambient type is `Fin (n + 1) → ℝ`. The gradient product and Laplacian are
coordinate sums of `fderiv` values on `Pi.single i 1`, and the face parameterizations
use `Fin.succAbove` and `Fin.insertNth`. No project definition occurs in the
signature. Regularity ensures genuine derivatives, and all displayed integrands
are continuous on their compact integration domains, hence integrable. Degenerate
boxes can have zero volume without invoking the integral's nonintegrability fallback.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.BoxGreen`

**Lean:** `AnalysisBase.Domains.box_green_first_identity`, in `AnalysisBase.Domains.BoxGreen`

```lean
AnalysisBase.Domains.box_green_first_identity {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
  {u v : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
  (hv : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 v x) :
  ∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b,
      ∑ i, (fderiv ℝ v x) (Pi.single i 1) * (fderiv ℝ u x) (Pi.single i 1) =
    (-∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b,
          u x * ∑ i, (fderiv ℝ (fun y => (fderiv ℝ v y) (Pi.single i 1)) x) (Pi.single i 1)) +
      ∑ i,
        ((∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            u (i.insertNth (b i) x) * (fderiv ℝ v (i.insertNth (b i) x)) (Pi.single i 1)) -
          ∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            u (i.insertNth (a i) x) * (fderiv ℝ v (i.insertNth (a i) x)) (Pi.single i 1))
```

**Proof record:** [[Box-Green-First-Identity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
