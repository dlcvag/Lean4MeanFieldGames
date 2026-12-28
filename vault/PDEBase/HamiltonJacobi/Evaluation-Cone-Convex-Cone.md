---
type: "theorem"
title: "The evaluation cone of the discounted problem is a convex cone"
summary: "For h > 0, lambda > 0 and z in R^n, the evaluation cone G_{z,lambda} = {phi - lambda u(z) : (phi, u) in F_lambda} is convex, contains 0, and is closed under multiplication by nonnegative scalars."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "duality"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.evalCone_isConvexCone"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EvaluationCones"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, $h > 0$, $\lambda > 0$ and $z \in \mathbb{R}^n$, and let $\mathcal{G}_{z, \lambda}$ be the evaluation cone of [[Evaluation-Cones]]. Then

1. $\mathcal{G}_{z, \lambda}$ is convex;
2. the zero function belongs to $\mathcal{G}_{z, \lambda}$; and
3. for every $s \ge 0$ and $f \in \mathcal{G}_{z, \lambda}$, $s f \in \mathcal{G}_{z, \lambda}$.

That is, $\mathcal{G}_{z, \lambda}$ is a convex cone with vertex at the origin.

## Why it matters

In the proof of the representation formula of Theorem 6.3 of the book, the cone structure gives $\inf_{f \in \mathcal{G}_{z, \lambda}} \langle \mu, f \rangle \in \{0, -\infty\}$ according as $\mu$ is in the dual cone or not, which turns the constrained minimum over the dual cone into an inf–sup to which Sion's minimax theorem applies.

## Proof idea

As in the book. $\mathcal{G}_{z, \lambda}$ is the image of $\mathcal{F}_\lambda$ under the linear map $(\varphi, u) \mapsto \varphi - \lambda u(z)$, so it is convex by [[Evaluation-Set-Convex]]. Since $(0, 0) \in \mathcal{F}_\lambda$, $0 \in \mathcal{G}_{z, \lambda}$. For $s > 0$, $(s\varphi, s u) \in \mathcal{F}_\lambda$ whenever $(\varphi, u) \in \mathcal{F}_\lambda$: the superdifferential of $s u$ at $x$ is $s$ times that of $u$, and $H_{s\varphi}(y, s q) = s H_\varphi(y, q)$; the case $s = 0$ is the origin.

## Fidelity

Tran (2021), Lemma 6.2 (`lem: G z lam cone`), `chapter-convextorus.tex`, lines 126–128, proof lines 183–192. Differences:

- The setting is that of [[Evaluation-Cones]] (periodic lifts, $z \in \mathbb{R}^n$ in place of $z \in \mathbb{T}^n$, costs free off the strip). "Convex cone with vertex at the origin" is stated as its three properties, not with Mathlib's `ConvexCone` structure.
- The hypothesis $\lambda > 0$ is the book's; the Lean proof does not use it.
- The book's space $C(\mathbb{T}^n \times \overline{B}_h)$ is replaced by all functions $\mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, in which $\mathcal{G}_{z, \lambda}$ lies inside the subspace of periodic costs. The three properties do not depend on the ambient space.

Vacuity check: the hypotheses are satisfiable ($h = \lambda = 1$, $z = 0$). Part 2 shows the cone is nonempty, and it is not the whole space (it contains no function that is discontinuous on the strip $\mathbb{R}^n \times \overline{B}_h$), so none of the three parts is trivial. No junk value enters beyond that of $H_\varphi$, excluded as in [[Evaluation-Set-Convex]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EvaluationCones`

**Lean:** `PDEBase.HamiltonJacobi.evalCone_isConvexCone`, in `PDEBase.HamiltonJacobi.EvaluationCones`

```lean
PDEBase.HamiltonJacobi.evalCone_isConvexCone {n : ℕ} {h lam : ℝ} (hh : 0 < h) (_hlam : 0 < lam)
  (z : EuclideanSpace ℝ (Fin n)) :
  Convex ℝ (PDEBase.HamiltonJacobi.evalCone h z lam) ∧
    0 ∈ PDEBase.HamiltonJacobi.evalCone h z lam ∧
      ∀ (s : ℝ),
        0 ≤ s →
          ∀ f ∈ PDEBase.HamiltonJacobi.evalCone h z lam,
            s • f ∈ PDEBase.HamiltonJacobi.evalCone h z lam
```

**Proof record:** [[Evaluation-Cone-Convex-Cone.proof]]

## Lean dependencies

- [[Evaluation-Cones]]
<!-- generated:end -->
