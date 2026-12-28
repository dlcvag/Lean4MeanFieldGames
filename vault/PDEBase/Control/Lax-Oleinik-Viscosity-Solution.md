---
type: "theorem"
title: "The Lax–Oleinik semigroup is a viscosity solution of the Cauchy problem"
summary: "For a periodic Tonelli Lagrangian and continuous periodic u0, (t, x) -> T_t u0(x) is a viscosity solution of u_t + H(x, Du) = 0 on (0, infinity) x R^n, equals u0 at t = 0, and is continuous and bounded on each strip [0, T] x R^n (Tran, Theorem 2.25 as used in Definition 7.3)."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "optimal-control"]
aliases: ["Theorem 2.25 for the Lax–Oleinik semigroup"]
lean: ["PDEBase.Control.laxOleinikSemigroup_isViscositySolution"]
challenge: "Challenges.PDEBase.Control.LaxOleinikViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). Let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be continuous and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]], and let $T_t^- u_0$ be the [[Lax-Oleinik-Semigroup]]. Then $u(x, t) = T_t^- u_0(x)$ satisfies:

1. $u$ is a [[Viscosity-Solution]] of $u_t + H(x, Du) = 0$ on $(0, \infty) \times \mathbb{R}^n$;
2. $u(x, 0) = u_0(x)$ for every $x$;
3. for every $T$, $u$ is continuous on $[0, T] \times \mathbb{R}^n$;
4. for every $T$, $u$ is bounded on $[0, T] \times \mathbb{R}^n$.

## Why it matters

The book introduces $T_t^-$ as the value function of the Cauchy problem (Definition 7.3) and then says that, as the viscosity theory is available, properties of the semigroup follow. This is the link: it makes every uniqueness and comparison result for Cauchy problems applicable to $T_t^- u_0$ ([[Lax-Oleinik-Lipschitz-Uniqueness]]), and it is what identifies $T_t^- v$ with $v - ct$ for a cell solution $v$ in the proof of the weak KAM theorem ([[Weak-KAM-Theorem]]).

## Proof idea

The Hamiltonian of a periodic Tonelli Lagrangian is convex, superlinear, continuous and periodic, so the Legendre transform of $H$ is $L$ and $H$ is a periodic coercive Hamiltonian. The optimal control formula for the Cauchy problem (Theorem 2.25 of the book, which the library proves for the value function of [[Cauchy-Value-Function]]) then gives that the value function is a viscosity solution, continuous and bounded on strips, with the right initial value. The semigroup is that value function.

## Fidelity

1. Tran (2021), the optimal control formula Theorem 2.25, `chapter2-HJ.tex`, lines 816–820, applied to the formula before Definition 7.3, `chapter-weakkam.tex`, lines 148–168. The book states in a sentence ("The optimal control formula for $u$ gives ...") that $u$ is the solution of the Cauchy problem, and does not number this statement as a result of Chapter 7.
2. Differences from the book:
   - The book assumes `eq: H weak KAM`, that $H$ is $C^2$ and uniformly convex, and derives the same for $L$; the library assumes the corresponding conditions of $L$ ([[Periodic-Tonelli-Lagrangian]]) and takes $H$ to be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). The converse direction is not proved.
   - The book works on the torus; here $L$ and $u_0$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, and the infimum is over curves in $\mathbb{R}^n$ ([[Lax-Oleinik-Semigroup]] says why the two readings agree).
   - The admissible curves are those of [[Cauchy-Value-Function]]: integrable velocity with the Lagrangian integrable along the curve, which is the absolutely continuous class of Theorem 2.25 for a Lagrangian bounded below.
   - The book's statement gives no regularity at the initial time; here continuity and boundedness on $[0, T] \times \mathbb{R}^n$ and the initial condition are stated, because the library's viscosity solution predicate does not carry them ([[Viscosity-Solution]]). The viscosity property is on the open time set $(0, \infty)$, where relative and ambient extrema coincide.
   - The Hamiltonian is given to the predicate with the gradient as a vector, through the Riesz identification of $\mathbb{R}^n$ with its dual.
3. Vacuity check: the hypotheses hold for $L(x, v) = \frac12 \lvert v \rvert^2$ and $u_0 = 0$, and then $u = 0$; for a nonconstant $u_0$ the Hopf–Lax formula gives a nonconstant solution. The statement is not vacuous: no $\mathrm{fderiv}$ or integral junk values enter, since the viscosity predicate uses test functions and the infimum is over a nonempty class.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concerns these statements.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.LaxOleinikViscosity`

**Lean:** `PDEBase.Control.laxOleinikSemigroup_isViscositySolution`, in `PDEBase.Control.LaxOleinikViscosity`

```lean
PDEBase.Control.laxOleinikSemigroup_isViscositySolution {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₀_cont : Continuous u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) :
  (PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x x_1 D =>
        PDEBase.Control.hamOfTonelli L x_1
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      fun p => PDEBase.Control.laxOleinikSemigroup L p.1 u₀ p.2) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)), PDEBase.Control.laxOleinikSemigroup L 0 u₀ x = u₀ x) ∧
      (∀ (T : ℝ),
          ContinuousOn (fun p => PDEBase.Control.laxOleinikSemigroup L p.1 u₀ p.2)
            (Set.Icc 0 T ×ˢ Set.univ)) ∧
        ∀ (T : ℝ),
          Bornology.IsBounded
            ((fun p => PDEBase.Control.laxOleinikSemigroup L p.1 u₀ p.2) '' Set.Icc 0 T ×ˢ Set.univ)
```

**Proof record:** [[Lax-Oleinik-Viscosity-Solution.proof]]

## Lean dependencies

- [[Lax-Oleinik-Semigroup]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
