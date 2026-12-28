---
type: "theorem"
title: "The Hopf formula for convex Lipschitz initial data"
summary: "For Lipschitz H and convex Lipschitz u₀, the Lipschitz viscosity solution of u_t + H(Du) = 0 with u(0, ·) = u₀ is u(x, T) = sup_z (x·z - u₀*(z) - T H(z)) = sup_z inf_y (u₀(y) + (x - y)·z - T H(z))."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "convex-analysis", "representation-formula"]
aliases: ["Theorem 3.14 of Tran", "Hopf formula"]
lean: ["PDEBase.HamiltonJacobi.hopf_formula"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfFormula"
task: "TRAN-THM-3-14-HOPF"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz and let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be convex and Lipschitz. Let $u$ be a function on $[0, \infty) \times \mathbb{R}^n$ such that, for every $T > 0$, $u$ is Lipschitz on $[0, T] \times \mathbb{R}^n$ and is a [[Viscosity-Solution|viscosity solution]] of
$$
u_t + H(Du) = 0 \quad \text{in } (0, T) \times \mathbb{R}^n,
$$
and let $u(0, x) = u_0(x)$ for all $x$. Put $Z = \{z \in \mathbb{R}^n : y \mapsto y\cdot z - u_0(y) \text{ is bounded above}\}$ and, for $z \in Z$, $u_0^*(z) = \sup_y (y\cdot z - u_0(y))$, the Legendre transform. Then for every $x \in \mathbb{R}^n$ and $T > 0$, $u(T, x)$ is the least upper bound of each of the two sets
$$
\{x\cdot z - u_0^*(z) - T H(z) : z \in Z\}, \qquad \Bigl\{\inf_y \bigl(u_0(y) + (x - y)\cdot z\bigr) - T H(z) : z \in Z\Bigr\},
$$
that is,
$$
u(x, T) = \sup_{z}\bigl(x\cdot z - u_0^*(z) - T H(z)\bigr) = \sup_{z}\inf_{y}\bigl(u_0(y) + (x - y)\cdot z - T H(z)\bigr).
$$

## Why it matters

For convex initial data the representation of the solution by a differential game (Theorem 3.13, [[Initial-Solution-Game-Representation]]) collapses to a one-line formula in terms of the Legendre transform of $u_0$. It is the dual of the Hopf–Lax formula ([[Hopf-Lax-Function]]), where the convexity falls on the Hamiltonian instead of the data.

## Proof idea

Each $\phi_z(x, t) = x\cdot z - u_0^*(z) - tH(z)$, $z \in Z$, is a classical solution with $\phi_z(\cdot, 0) \le u_0$, so $\phi_z \le u$ by comparison, which gives $\sup \le u$. For the reverse inequality, take $R$ bounding $\lvert Du\rvert$ on $\mathbb{R}^n \times [0, T]$ and use the game representation of $u$ ([[Initial-Solution-Game-Representation]]) with $A = \overline{B}(0, R)$ and $B = \overline{B}(0, 1)$. Convexity of $u_0$ gives, by Jensen's inequality, $u_0(y_x(T)) \le \frac1T\int_0^T u_0(x + Ty_x'(s))\,ds$. The strategy $\beta^*[a](s) = \varphi(a(s))$ with $x + TC\varphi(a) \in \partial u_0^*(a)$ turns the integrand into $-TH(a) + a\cdot x - u_0^*(a)$, whose supremum over $a$ is the right-hand side. The second form of the formula is the same sum, since $\inf_y(u_0(y) + (x - y)\cdot z) = x\cdot z - u_0^*(z)$.

## Fidelity

1. Tran (2021), Theorem 3.14 (`thm: the Hopf formula`), `chapter3-HJ.tex`, statement lines 698–708, proof lines 710–776; the assumptions `con:H-Lip-Hopf formula` and `con:g-Lip-Hopf formula` at lines 687–693 and the problem `HJ-Hopf-formula` at lines 678–686.
2. Differences from the book:
   - **The bound $\lVert u_0\rVert_{L^\infty} \le C$ is dropped.** `con:g-Lip-Hopf formula` asks $\lVert u_0\rVert_{L^\infty} + \lVert Du_0\rVert_{L^\infty} \le C$, and a convex function that is bounded on $\mathbb{R}^n$ is constant, so the book's theorem is about constant $u_0$. The statement here assumes only that $u_0$ is convex and Lipschitz, which is what the proof uses and what is meant; it is stronger than the printed one. See row 88 of `paper_registry/misprints/Tran2021.md`.
   - **The solution $u$ is a hypothesis.** The book says "the unique viscosity solution $u \in \mathrm{Lip}(\mathbb{R}^n \times [0, T])$" and takes existence and uniqueness from the text before the theorem. Here $u$ is any such solution, Lipschitz on each $[0, T] \times \mathbb{R}^n$ and solving on each $(0, T) \times \mathbb{R}^n$, so that the formula holds at every $T > 0$.
   - **The two suprema** are restricted to $z \in Z$, where $u_0^*$ is finite, and stated as least upper bounds (see below).
   - $H(Du)$ is $H$ applied to the vector represented by the spatial gradient functional of the test function, as in [[Viscosity-Solution]].
3. Vacuity check: $u_0^*(z) = +\infty$ off $Z$ and, if it were written as a real number, Lean's supremum of an unbounded set would be $0$ and its infimum of a set unbounded below would be $0$. That is why both suprema range over $z \in Z$ only, where $\sup_y(y\cdot z - u_0(y))$ and $\inf_y(u_0(y) + (x - y)\cdot z)$ are over bounded sets; the sets of values are stated with `IsLUB` so that no junk value of a supremum enters. $Z$ is nonempty ($u_0$ is Lipschitz and convex, so it has a subgradient $z$ at $0$, and $y\cdot z - u_0(y) \le -u_0(0)$). The hypotheses are satisfiable: $H = 0$, $u_0(y) = \lvert y\rvert$, $u = u_0$.
4. Misprint: the bound on $\lVert u_0\rVert_{L^\infty}$ together with convexity (above). The reading used is the one without the bound.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfFormula`

**Lean:** `PDEBase.HamiltonJacobi.hopf_formula`, in `PDEBase.HamiltonJacobi.HopfFormula`

```lean
PDEBase.HamiltonJacobi.hopf_formula {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → ℝ} {CH : NNReal}
  (hH : LipschitzWith CH H) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {C₀ : NNReal}
  (hu₀ : LipschitzWith C₀ u₀) (hu₀_cvx : ConvexOn ℝ Set.univ u₀)
  {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_lip : ∀ T > 0, ∃ K, LipschitzOnWith K u (Set.Icc 0 T ×ˢ Set.univ))
  (hu_sol :
    ∀ T > 0,
      PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
        (fun x x_1 q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin n)), u (0, x) = u₀ x) (x : EuclideanSpace ℝ (Fin n))
  {T : ℝ} (hT : 0 < T) :
  IsLUB
      {c |
        ∃ z,
          BddAbove (Set.range fun y => inner ℝ y z - u₀ y) ∧
            c = (inner ℝ x z - ⨆ y, inner ℝ y z - u₀ y) - T * H z}
      (u (T, x)) ∧
    IsLUB
      {c |
        ∃ z,
          BddAbove (Set.range fun y => inner ℝ y z - u₀ y) ∧
            c = (⨅ y, u₀ y + inner ℝ (x - y) z) - T * H z}
      (u (T, x))
```

**Proof record:** [[Hopf-Formula.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
