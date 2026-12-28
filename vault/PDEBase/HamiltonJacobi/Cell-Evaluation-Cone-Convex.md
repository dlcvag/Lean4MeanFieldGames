---
type: "theorem"
title: "The subsolution set and the evaluation cone of the cell problem"
summary: "For h > 0, the set F_0 of pairs (phi, u) with u a continuous periodic viscosity subsolution of H_phi(y, Du) = 0 is convex, and G_0 = {phi : (phi, u) in F_0 for some u} is a convex cone with vertex at the origin."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "duality"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.evalSetZero_convex_and_evalConeZero_isConvexCone"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EvaluationCones"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $h > 0$, and let $\mathcal{F}_0$ and $\mathcal{G}_0$ be as in [[Evaluation-Cones]]. Then

1. $\mathcal{F}_0$ is convex;
2. $\mathcal{G}_0$ is convex;
3. the zero function belongs to $\mathcal{G}_0$; and
4. for every $s \ge 0$ and $f \in \mathcal{G}_0$, $s f \in \mathcal{G}_0$.

## Why it matters

This is the $\lambda = 0$ version of [[Evaluation-Set-Convex]] and [[Evaluation-Cone-Convex-Cone]], used for the representation $-\overline{H}(0) = \min \int L \, d\mu$ over probability measures in the dual cone of $\mathcal{G}_0$ (Theorem 6.6 of the book), and for the holonomy of those measures ([[Cell-Evaluation-Cone-Holonomy]]).

## Proof idea

The book omits the proof as "quite straightforward". The Lean proves the convexity of $\mathcal{F}_\lambda$ and the cone properties of $\mathcal{G}_{z, \lambda}$ for every real $\lambda$, by the arguments of [[Evaluation-Set-Convex]] and [[Evaluation-Cone-Convex-Cone]], which never use $\lambda > 0$. Then $\mathcal{F}_0$ is the case $\lambda = 0$, and $\mathcal{G}_0 = \mathcal{G}_{0, 0}$, since with $\lambda = 0$ the evaluation term $\lambda u(z)$ vanishes.

## Fidelity

Tran (2021), Lemma 6.5 (`lem: F0 G0`), `chapter-convextorus.tex`, lines 318–328; the book omits the proof. Differences:

- The setting is that of [[Evaluation-Cones]] (periodic lifts, costs free off the strip $\mathbb{R}^n \times \overline{B}_h$). "Convex cone with vertex at the origin" is stated as parts 2–4.

Vacuity check: the hypothesis $h > 0$ is satisfiable, the sets are nonempty (part 3), and $\mathcal{F}_0$ and $\mathcal{G}_0$ are not the whole space (functions discontinuous on the strip are excluded), so no part is trivial. No junk value enters beyond that of $H_\varphi$, excluded by $h > 0$ and membership.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EvaluationCones`

**Lean:** `PDEBase.HamiltonJacobi.evalSetZero_convex_and_evalConeZero_isConvexCone`, in `PDEBase.HamiltonJacobi.EvaluationCones`

```lean
PDEBase.HamiltonJacobi.evalSetZero_convex_and_evalConeZero_isConvexCone {n : ℕ} {h : ℝ}
  (hh : 0 < h) :
  Convex ℝ (PDEBase.HamiltonJacobi.evalSetZero h) ∧
    Convex ℝ (PDEBase.HamiltonJacobi.evalConeZero h) ∧
      0 ∈ PDEBase.HamiltonJacobi.evalConeZero h ∧
        ∀ (s : ℝ),
          0 ≤ s →
            ∀ f ∈ PDEBase.HamiltonJacobi.evalConeZero h,
              s • f ∈ PDEBase.HamiltonJacobi.evalConeZero h
```

**Proof record:** [[Cell-Evaluation-Cone-Convex.proof]]

## Lean dependencies

- [[Evaluation-Cones]]
<!-- generated:end -->
