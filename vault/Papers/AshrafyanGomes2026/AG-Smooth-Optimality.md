---
type: "theorem"
title: "Smooth sufficient condition for optimality (Proposition 5.8)"
summary: "A $C^2$ field $Z$ with $|Z|\\le1$ that satisfies the interior equation and the natural boundary condition annihilates $TD^2h$ for admissible $h$, and certifies that a $\\psi_*$ with $\\int Z\\cdot d(TD^2\\psi_*)=|TD^2\\psi_*|(\\Omega)$ minimizes $\\mathcal J$ on $\\mathcal B$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.smooth_optimality"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ and $\psi_b$ satisfy [[AG-Dense-Assumptions|Assumptions A2 and A3]], so $\Omega$ has a [[AG-Lipschitz-Boundary|Lipschitz boundary]] $\Gamma$. Let $U\supseteq\overline\Omega$ be open and $Z=(Z_1,Z_2)$ of class $C^2$ on $U$ with $|Z|\le1$ on $\overline\Omega$. Write $\partial_x,\partial_y$ for the [[AG-Partial-Derivatives|partial derivatives]]. Suppose
$$2\partial_{xy}Z_1+(\partial_{xx}-\partial_{yy})Z_2=0\ \text{ in }\Omega,$$
and, for an [[AG-Outward-Normal|outward unit normal]] $\nu=(\nu_1,\nu_2)$ of $\Omega$,
$$2Z_1\nu_1\nu_2+Z_2(\nu_1^2-\nu_2^2)=0$$
at almost every point of $\Gamma$ for [[AG-Arclength|arclength]]. Then:
1. For every $h\in$ [[AG-W110|$W^{1,1}_0(\Omega)$]] and every vector measure $\mu$ [[AG-TD2-Measure|representing $TD^2h$]], $\int_\Omega Z\cdot d\mu=0$.
2. If $\psi_*\in$ [[AG-Class-B|$\mathcal B$]] and $\mu$ represents $TD^2\psi_*$ with $\int_\Omega Z\cdot d\mu=|TD^2\psi_*|(\Omega)$ (the [[AG-TD2-Variation|total variation]]), then $\psi_*$ minimizes $\mathcal J$ on $\mathcal B$, that is $\mathcal J[\psi_*]\le\mathcal J[\chi]$ for all $\chi\in\mathcal B$.
3. If moreover $\psi_*\in$ [[AG-Class-A|$\mathcal A$]], then $\psi_*$ minimizes $J$ on $\mathcal A$.

Points of $\Gamma$ are taken in the Euclidean [[AG-Plane|plane]].

## Why it matters

It is the sufficient condition used to verify the minimality of the explicit examples of Section 6, as a companion of the certificate of [[AG-Dense-Duality]], with $Z$ smooth instead of a general dual field.

## Proof idea

For $h\in W^{1,1}_0(\Omega)$ with $TD^2h$ a measure, $w=D^\perp h$ is in $BD(\Omega)$ with zero divergence. The Gauss–Green formula for $BD$ functions on a Lipschitz domain gives $w\cdot\nu=0$ on $\Gamma$ by the zero trace of $h$. With $S=\begin{pmatrix}Z_1&-Z_2\\-Z_2&-Z_1\end{pmatrix}$, the same formula and one integration by parts in $h$ give $\int Z\cdot d(TD^2h)=\int_\Gamma(S\nu)\cdot w\,ds+\int_\Omega h\,(2\partial_{xy}Z_1+(\partial_{xx}-\partial_{yy})Z_2)$. The interior equation kills the second term, and the boundary condition makes $S\nu$ normal to $\Gamma$, so the first vanishes with $w\cdot\nu=0$. For $\psi\in\mathcal B$ apply item 1 to $h=\psi-\psi_*$ and use $|Z|\le1$.

## Fidelity

Proposition 5.8, `prop:dense_smooth_optimality`, lines 1942–2047; equation `eq:classical_EL_boundary`.

- **Integral against the measure.** The paper's $\int_\Omega Z\cdot d(TD^2h)$ is the `measurePairing` of $Z$ with a vector measure $\mu$ representing $TD^2h$ ([[AG-TD2-Measure]]). Item 1 quantifies over every representing measure, which is unique when it exists, so the quantification is the same as over one.
- **Almost everywhere on $\Gamma$.** The paper's "a.e. on $\Gamma$" is arclength on the frontier of the image of $\Omega$ in the Euclidean plane ([[AG-Arclength]], [[AG-Plane]]). The normal is any measurable $\nu$ that agrees with the chart normals ([[AG-Outward-Normal]]), so the condition is independent of the choice up to a null set.
- **Where $\nu$ is defined.** The chart normal uses the Lean derivative, which is $0$ off a null set where the Lipschitz graph is not differentiable; see [[AG-Outward-Normal]].
- **The field.** The paper takes $Z$ on a neighborhood of $\overline\Omega$ with values in $\mathbb{R}^2$; the Lean has $Z_1,Z_2$ of class $C^2$ on an open $U\supseteq\overline\Omega$, and the bound $Z_1^2+Z_2^2\le1$ on $\overline\Omega$ (the Euclidean norm).
- **Item 2.** The condition is $\int Z\cdot d\mu=|TD^2\psi_*|(\Omega)$ with the real part of the variation of [[AG-TD2-Variation]]; minimality is for the energy $\mathcal J=\pi^{-1}|TD^2\psi|(\Omega)$ of [[AG-Class-B]].
- **Proof.** The proof uses the $BD$ trace and the Gauss–Green formula on Lipschitz domains (Barroso et al., Theorem 2.3), as the library's `bd_trace_theorem`. It follows the paper's steps; the departures are in the entry for Proposition 5.8 of `FINDINGS.md` of the package.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.smooth_optimality`, in `Papers.AshrafyanGomes2026.SmoothOptimality`

```lean
CrowdCollision.smooth_optimality {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ}
  (hA : CrowdCollision.DenseAssumptions Ω ψb) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
  (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ} (hZ₁ : ContDiffOn ℝ 2 Z₁ U) (hZ₂ : ContDiffOn ℝ 2 Z₂ U)
  (hZ : ∀ p ∈ closure Ω, Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1)
  (hint :
    ∀ p ∈ Ω,
      2 * CrowdCollision.dx (CrowdCollision.dy Z₁) p +
          (CrowdCollision.dx (CrowdCollision.dx Z₂) p -
            CrowdCollision.dy (CrowdCollision.dy Z₂) p) =
        0)
  {ν : CrowdCollision.Plane → CrowdCollision.Plane} (hν : CrowdCollision.IsOutwardNormal Ω ν)
  (hbdry :
    ∀ᵐ (y :
      CrowdCollision.Plane) ∂CrowdCollision.arclength.restrict
        (frontier (CrowdCollision.toPlane '' Ω)),
      2 * Z₁ (y.ofLp 0, y.ofLp 1) * (ν y).ofLp 0 * (ν y).ofLp 1 +
          Z₂ (y.ofLp 0, y.ofLp 1) * ((ν y).ofLp 0 ^ 2 - (ν y).ofLp 1 ^ 2) =
        0) :
  (∀ (h : ℝ × ℝ → ℝ),
      CrowdCollision.MemW110 Ω h →
        ∀ (μ : MeasureTheory.VectorMeasure (ℝ × ℝ) CrowdCollision.Plane),
          CrowdCollision.RepresentsTD2 Ω h μ → CrowdCollision.measurePairing μ Z₁ Z₂ = 0) ∧
    ∀ ψ ∈ CrowdCollision.classB Ω ψb,
      ∀ (μ : MeasureTheory.VectorMeasure (ℝ × ℝ) CrowdCollision.Plane),
        CrowdCollision.RepresentsTD2 Ω ψ μ →
          CrowdCollision.measurePairing μ Z₁ Z₂ = (CrowdCollision.TD2Variation Ω ψ).toReal →
            (∀ χ ∈ CrowdCollision.classB Ω ψb,
                CrowdCollision.energyB Ω ψ ≤ CrowdCollision.energyB Ω χ) ∧
              (ψ ∈ CrowdCollision.classA Ω ψb →
                ∀ χ ∈ CrowdCollision.classA Ω ψb,
                  CrowdCollision.energyA Ω ψ ≤ CrowdCollision.energyA Ω χ)
```

**Proof record:** [[AG-Smooth-Optimality.proof]]

## Lean dependencies

- [[AG-Arclength]]
- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Dense-Assumptions]]
- [[AG-Outward-Normal]]
- [[AG-Partial-Derivatives]]
- [[AG-Plane]]
- [[AG-TD2-Measure]]
- [[AG-TD2-Variation]]
- [[AG-W110]]
<!-- generated:end -->
