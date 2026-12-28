---
type: "theorem"
title: "Reflection of static viscosity sub- and supersolutions under $u \\mapsto -u$"
summary: "A function -u is a subsolution of -F(x, -r, -p) = 0 exactly when u is a supersolution of F(x, r, p) = 0, and likewise with the roles exchanged, so the same holds for solutions."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySubsolution_neg_iff", "PDEBase.HamiltonJacobi.isStaticViscositySupersolution_neg_iff", "PDEBase.HamiltonJacobi.isStaticViscositySolution_neg_iff"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EikonalExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $\Omega \subseteq \mathbb{R}^n$ be any set, let $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ and let $u : \mathbb{R}^n \to \mathbb{R}$. Define $\tilde F(x, r, p) = -F(x, -r, -p)$. In each part the equation is considered on $\Omega$.

1. $-u$ is a [[Static-Viscosity-Subsolution]] of $\tilde F(x, v, Dv) = 0$ if and only if $u$ is a [[Static-Viscosity-Supersolution]] of $F(x, u, Du) = 0$.
2. $-u$ is a [[Static-Viscosity-Supersolution]] of $\tilde F(x, v, Dv) = 0$ if and only if $u$ is a [[Static-Viscosity-Subsolution]] of $F(x, u, Du) = 0$.
3. $-u$ is a [[Static-Viscosity-Solution]] of $\tilde F(x, v, Dv) = 0$ if and only if $u$ is a [[Static-Viscosity-Solution]] of $F(x, u, Du) = 0$.

No continuity of $F$ or $u$ and no boundedness or openness of $\Omega$ is assumed.

## Why it matters

Reflection lets one prove a statement for subsolutions and obtain the mirrored one for supersolutions. It is used to derive the second comparison in [[Static-Viscosity-Comparison-Lipschitz]] from the first, and to show that $-\|x\|$ solves the eikonal equation once $\|x\|$ is understood ([[Norm-Eikonal-Viscosity]]).

## Proof idea

The Fréchet superdifferential of $-u$ at $x$ is the set of $-p$ with $p$ in the Fréchet subdifferential of $u$ at $x$, and the same with the roles exchanged ([[Frechet-Superdifferential-Negation]]). Substituting $q = -p$ and $r = -u(x)$ in the defining inequality turns $\tilde F(x, -u(x), q) \le 0$ into $F(x, u(x), p) \ge 0$. Part 3 is the conjunction of parts 1 and 2.

## Fidelity

1. Tran (2021), Exercise 7 of Chapter 1 (the seventh `\begin{exe}`, which has no label), `chapter1-HJ.tex`, lines 587–599.
2. Differences from the book:
   - The book states it for a viscosity solution only, with $\Omega$ a bounded domain, $F$ continuous and independent of $r$, $F(y, p)$, and $u \in C(\Omega)$. The Lean treats the general equation $F(x, r, p)$ with the reflection $-F(x, -r, -p)$, which reduces to the book's $\tilde F(y, p) = -F(y, -p)$ when $F$ does not depend on $r$.
   - The Lean has all three parts (subsolution, supersolution and solution) as equivalences, and drops every assumption: $\Omega$ is any set, and neither $F$ nor $u$ is assumed continuous.
   - The book asks only for the implication from $u$ to $-u$; the Lean proves the equivalence, whose converse follows by applying the statement to $-u$.
3. Vacuity check: the statement is an equivalence between two predicates for all data, so it is not vacuous in itself, and each side is satisfiable (for example $F(x, r, p) = r$ and $u = 0$ on $\Omega$, where both predicates hold). No derivative, integral, infimum, supremum or division with a junk value occurs; the differentials are inequality-defined sets, possibly empty, and the equivalence holds at points where they are empty as well.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Exercise 7.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalExamples`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_neg_iff`, in `PDEBase.HamiltonJacobi.EikonalExamples`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySubsolution_neg_iff {n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} :
  PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Ω (fun x r p => -F x (-r) (-p)) (-u) ↔
    PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Ω F u
```

**Proof record:** [[Static-Viscosity-Reflection.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
