---
type: "theorem"
title: "Green's second identity on a box"
summary: "The antisymmetric pairing with the Laplacian equals a signed sum of antisymmetric face fluxes."
tags: ["analysis", "domains", "green-formulas"]
aliases: []
lean: ["AnalysisBase.Domains.box_green_second_identity"]
challenge: "Challenges.AnalysisBase.Domains.BoxGreen"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a nonnegative integer, set $d=n+1$, and let $a,b\in\mathbb{R}^d$ satisfy
$a_i\le b_i$ for every $i$. Write $Q=\prod_{i=1}^d[a_i,b_i]$. Let
$u,v:\mathbb{R}^d\to\mathbb{R}$ both be of class $C^2$ on an open neighbourhood of
$Q$. For $i=1,\ldots,d$, let $Q_i=\prod_{j\ne i}[a_j,b_j]$, and let
$\iota_i^c:Q_i\to\mathbb{R}^d$ insert $c$ as coordinate $i$, keeping the remaining
coordinates in their usual order. For $w=u,v$, write $\partial_i w(x)=Dw(x)[e_i]$,
where $e_i$ is the $i$th coordinate vector, and
$\Delta w=\sum_{i=1}^d\partial_i(\partial_i w)$, using ambient derivatives. Then
$$
\begin{aligned}
&\int_Q\bigl(u(x)\Delta v(x)-v(x)\Delta u(x)\bigr)\,dx\\
&\quad=\sum_{i=1}^d\left(
  \int_{Q_i}(u\,\partial_i v-v\,\partial_i u)(\iota_i^{b_i}(z))\,dz
  -\int_{Q_i}(u\,\partial_i v-v\,\partial_i u)(\iota_i^{a_i}(z))\,dz
\right).
\end{aligned}
$$
The integrals use product Lebesgue measure in their respective dimensions. Zero side
lengths are allowed. When $d=1$, each $Q_i$ is the zero-dimensional singleton with
measure one, so the face integrals are endpoint values.

## Why it matters

This exposes the boundary terms controlling symmetry of the Laplacian. It is the
classical calculation used in reciprocity identities and Green function arguments
on a box.

## Proof idea

Use [[Box-Green-First-Identity]] once for $(u,v)$ and once for $(v,u)$, then subtract.
The gradient products agree by commutativity of multiplication. Continuity and
compactness justify splitting the volume and face integrals of differences.

## Fidelity

Evans, *Partial Differential Equations*, second edition (2010), Appendix C.2,
Theorem 3(iii), printed p. 712. The source has a bounded open set with $C^1$ boundary
(printed p. 711); this is a coordinate-box analogue with signed face integrals.
Boxes have corners in dimensions at least two, so the result is not a literal
specialization of the source's smooth-boundary theorem. Lean integrates over the
closed box, and $a\le b$ allows zero side lengths. The upper and lower face signs
match the outward-normal convention for nondegenerate boxes.

Both functions have order-two regularity, as in the source, but the boundary
formulation differs. Evans's $C^2(\overline U)$ convention on printed p. 702 uses
continuous extensions of interior derivatives. Lean takes globally defined functions
and assumes ambient `ContDiffAt` of order two at each point of `Icc a b`.
The Statement therefore says $C^2$ on a neighbourhood of the box; no extension
theorem relating this assumption to the source's convention is included.

The ambient type is `Fin (n + 1) → ℝ`; derivatives and Laplacians are explicit
coordinate `fderiv` expressions, and faces use `Fin.succAbove` and `Fin.insertNth`.
The signature uses no project definitions. The hypotheses ensure genuine derivatives
and continuity of the integrands on compact boxes, so the integrals are integrable
Bochner integrals, not fallback zeros. Degenerate boxes remain meaningful endpoint
cases of the coordinate formula.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.BoxGreen`

**Lean:** `AnalysisBase.Domains.box_green_second_identity`, in `AnalysisBase.Domains.BoxGreen`

```lean
AnalysisBase.Domains.box_green_second_identity {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
  {u v : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x)
  (hv : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 v x) :
  ∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b,
      u x * ∑ i, (fderiv ℝ (fun y => (fderiv ℝ v y) (Pi.single i 1)) x) (Pi.single i 1) -
        v x * ∑ i, (fderiv ℝ (fun y => (fderiv ℝ u y) (Pi.single i 1)) x) (Pi.single i 1) =
    ∑ i,
      ((∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          u (i.insertNth (b i) x) * (fderiv ℝ v (i.insertNth (b i) x)) (Pi.single i 1) -
            v (i.insertNth (b i) x) * (fderiv ℝ u (i.insertNth (b i) x)) (Pi.single i 1)) -
        ∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          u (i.insertNth (a i) x) * (fderiv ℝ v (i.insertNth (a i) x)) (Pi.single i 1) -
            v (i.insertNth (a i) x) * (fderiv ℝ u (i.insertNth (a i) x)) (Pi.single i 1))
```

**Proof record:** [[Box-Green-Second-Identity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
