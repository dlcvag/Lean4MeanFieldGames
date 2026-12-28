---
type: "theorem"
title: "The discounted value function is a viscosity solution of the static equation"
summary: "Under the standing assumptions of a discounted control problem, the value function is uniformly continuous and is a viscosity solution of lambda u + H(x, Du) = 0 on R^n, where H is the control Hamiltonian."
tags: ["pde", "control", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.Control.discountedValue_isStaticViscositySolution", "PDEBase.Control.uniformContinuous_discountedValue"]
challenge: "Challenges.PDEBase.Control.DiscountedViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $V$ be a nonempty compact metric space with its Borel $\sigma$-algebra. Let $\lambda > 0$ and $C \in \mathbb{R}$, and let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$ and $f : \mathbb{R}^n \times V \to \mathbb{R}$ be continuous with
$$
\Vert b(z, a) \Vert \le C, \quad \Vert b(z_1, a) - b(z_2, a) \Vert \le C \Vert z_1 - z_2 \Vert, \quad |f(z, a)| \le C, \quad |f(z_1, a) - f(z_2, a)| \le C \Vert z_1 - z_2 \Vert
$$
for all $z, z_1, z_2 \in \mathbb{R}^n$ and $a \in V$. Let $u$ be the [[Discounted-Value-Function]] and $H$ the [[Control-Hamiltonian]]. Then $u$ is uniformly continuous on $\mathbb{R}^n$, and $u$ is a [[Static-Viscosity-Solution]] of
$$
\lambda u + H(x, Du) = 0 \qquad \text{in } \mathbb{R}^n,
$$
that is, a [[Static-Viscosity-Subsolution]] and a [[Static-Viscosity-Supersolution]] of the equation $F(x, r, p) = \lambda r + H(x, p) = 0$ on $\mathbb{R}^n$.

## Why it matters

This is the optimal-control representation of the solution of the static equation. Since $u$ is also bounded ([[Discounted-Value-Regularity]]) and $H$ satisfies the structure conditions of [[Control-Hamiltonian-Properties]], the comparison principle ([[Static-Viscosity-Comparison]]) makes $u$ the unique bounded uniformly continuous viscosity solution, which is Tran's Theorem 2.3.

## Proof idea

Existence of trajectories ([[Controlled-ODE-Existence-Uniqueness]]) removes that hypothesis from the dynamic programming principle ([[Discounted-Value-DPP]]) and the regularity estimates ([[Discounted-Value-Regularity]]); the latter give uniform continuity. For the subsolution test at a point where a $C^1$ function $\varphi$ touches $u$ from above, use a constant control $a$ in the principle over a short time $t$, apply the fundamental theorem of calculus to $s \mapsto e^{-\lambda s} \varphi(y(s))$, divide by $t$ and let $t \to 0$: this gives $\lambda \varphi(x) - b(x, a) \cdot D\varphi(x) - f(x, a) \le 0$ for every $a$, hence $\lambda u + H(x, D\varphi) \le 0$. For the supersolution test, take nearly optimal controls over a short time, and use continuity of $b$, $f$, $D\varphi$ along the trajectory, which stays near $x$ by the Lipschitz bound in time.

## Fidelity

1. Tran (2021), Theorem 2.11, label `thm: Static Hamilton--Jacobi equation for the value function`, `chapter2-HJ.tex`, lines 364–373; proof lines 375–460. Standing assumptions of Section 2.1 at lines 51–64 and 115–123.
2. Differences from the book:
   - The hypotheses are the book's standing assumptions, with $V$ nonempty made explicit (the book's control set is implicitly nonempty) and one constant $C$ for all four bounds, as in the book.
   - The book's viscosity solutions of the static equation are continuous functions (Definition 1.9, `chapter1-HJ.tex`, lines 475–486), while the Lean's predicates keep continuity outside; the Lean states uniform continuity of $u$ separately, which gives the book's continuity. The book's Remark 2.10 notes that $u \in \mathrm{BUC}$; boundedness is in [[Discounted-Value-Regularity]].
   - The viscosity predicate tests with Fréchet super- and subdifferentials, Tran's Definition 1.9, which is equivalent to the test-function definition used in the book's proof (Theorem 1.8, [[Static-Viscosity-Test-Function-Equivalence]]).
   This is the full statement of Theorem 2.11.
3. Vacuity check: the hypotheses are satisfiable, for example $V$ a single point, $b = 0$, $f = 0$, $C = 0$, where $u = 0$ and $H = 0$. Junk values: under these hypotheses every cost is a genuine integral and $u$ is a genuine infimum (see [[Discounted-Value-Function]]), and $H$ is a genuine supremum (see [[Control-Hamiltonian]]).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.11.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.DiscountedViscosity`

**Lean:** `PDEBase.Control.discountedValue_isStaticViscositySolution`, in `PDEBase.Control.DiscountedViscosity`

```lean
PDEBase.Control.discountedValue_isStaticViscositySolution.{u_1} {n : ℕ} {V : Type u_1} [Nonempty V]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
  {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ} (hlam : 0 < lam)
  (hb_cont : Continuous (Function.uncurry b))
  (hb_bound : ∀ (z : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z a‖ ≤ C)
  (hb_lip : ∀ (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
  (hf_cont : Continuous (Function.uncurry f))
  (hf_bound : ∀ (z : EuclideanSpace ℝ (Fin n)) (a : V), |f z a| ≤ C)
  (hf_lip : ∀ (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (a : V), |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
  PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
    (fun x r p => lam * r + PDEBase.Control.controlHamiltonian b f x p)
    (PDEBase.Control.discountedValue b lam f)
```

**Proof record:** [[Discounted-Value-Viscosity-Solution.proof]]

## Lean dependencies

- [[Control-Hamiltonian]]
- [[Discounted-Value-Function]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
