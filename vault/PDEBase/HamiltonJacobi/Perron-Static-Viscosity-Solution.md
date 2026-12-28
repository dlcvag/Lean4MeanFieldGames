---
type: "theorem"
title: "Perron's method for the static Hamilton–Jacobi equation"
summary: "For a coercive Hamiltonian, the supremum of the Lipschitz subsolutions with values in [-C₀, C₀] is a C₁-Lipschitz viscosity solution of u + H(x, Du) = 0 on the whole space."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.perronStaticSupremum_isStaticViscositySolution", "PDEBase.HamiltonJacobi.exists_lipschitz_staticViscositySolution_perron"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PerronStatic"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Coercive-Static-Hamiltonian]]. For $C_0 \in \mathbb{R}$ and $C_1 \ge 0$ write $u_{C_0, C_1}$ for the [[Perron-Static-Supremum]], the pointwise supremum of the family [[Perron-Static-Subsolutions]].

1. (Explicit constants.) Let $C_0 \in \mathbb{R}$ with $\lvert H(x, 0) \rvert \le C_0$ for all $x$, and let $C_1 \ge 0$ be such that $H(x, p) \le C_0 + 1$ implies $\|p\| \le C_1$ for all $x, p$. Then $-C_0 \le u_{C_0, C_1}(x) \le C_0$ for every $x$, the function $u_{C_0, C_1}$ is globally $C_1$-Lipschitz, and it is a [[Static-Viscosity-Solution]] of $u + H(x, Du) = 0$ on all of $\mathbb{R}^n$.
2. (Existence.) Put $C_0 = \sup_{y} \lvert H(y, 0) \rvert$. There exists $C_1 \ge 0$ such that $H(x, p) \le C_0 + 1$ implies $\|p\| \le C_1$ for all $x, p$, and, for this $C_0$ and this $C_1$, the three conclusions of part 1 hold for $u_{C_0, C_1}$. In particular a Lipschitz viscosity solution exists.

## Why it matters

It produces a Lipschitz viscosity solution of the static equation directly, without the vanishing viscosity method. Combined with [[Static-Viscosity-Uniqueness-Lipschitz]] the solution is the only bounded continuous one.

## Proof idea

The constant $-C_0$ belongs to the family, so the supremum is a real number in $[-C_0, C_0]$, and a supremum of $C_1$-Lipschitz functions is $C_1$-Lipschitz. By [[Static-Viscosity-Subsolution-Supremum]] the supremum, being continuous, is a subsolution. For the supersolution property suppose a $C^1$ function $\varphi$ touches $u$ strictly from below at $x_0$ with $u(x_0) + H(x_0, D\varphi(x_0)) < 0$. If $u(x_0) = C_0$, then $\varphi$ touches the constant supersolution $C_0$ from below, a contradiction. If $u(x_0) < C_0$, on a small ball $\varphi + \varepsilon$ stays below $C_0$, is a strict subsolution, lies below $u$ on the boundary of the ball and has gradient of norm at most $C_1$ by the choice of $C_1$; replacing $u$ by $\max(u, \varphi + \varepsilon)$ on the ball gives a member of the family that exceeds $u$ at $x_0$, a contradiction. Part 2 takes $C_0$ as the supremum, finite by boundedness of $H$ on the slab $\mathbb{R}^n \times B(0, 1)$, and chooses $C_1$ from coercivity.

## Fidelity

1. Tran (2021), Theorem 1.30 (Perron's method for the static equation), `chapter1-HJ.tex`, lines 1519–1527; the constants $C_0, C_1$ are introduced at lines 1511–1517, and the proof is at lines 1530–1579.
2. Differences from the book:
   - The constants. The book sets $C_0 = \sup_x \lvert H(x, 0) \rvert$ and takes $C_1 > 0$ such that $H(x, p) \le C_0 + 1$ for some $(x, p)$ implies $\lvert p \rvert \le C_1$. The Lean uses the same threshold $C_0 + 1$ (the sublevel set of the book), so the constants agree. Part 1 is more general: $C_0$ is any upper bound of $\lvert H(\cdot, 0) \rvert$ and $C_1 \ge 0$ is allowed (the book requires $C_1 > 0$, which is no loss since a larger constant works). Part 2 is the book's choice, with $C_1$ existential.
   - The book concludes that $u$ is "a Lipschitz viscosity solution", and notes in the proof that $\|Du\|_{L^\infty} \le C_1$; the bound $-C_0 \le u \le C_0$ is used in the proof. The Lean states all three conclusions: $u \in [-C_0, C_0]$, $C_1$-Lipschitz, and a solution.
   - The book's family uses $\|Dv\|_{L^\infty(\mathbb{R}^n)} \le C_1$; the Lean uses the $C_1$-Lipschitz bound, see [[Perron-Static-Subsolutions]].
   - The Lean does not assume that the supremum is continuous, unlike the Perron theorem for the Cauchy problem (Theorem 1.34): continuity is a consequence of the Lipschitz bound, which every member of the family has.
   - The book's supersolution argument tests with $C^1$ functions touching strictly from below; the Lean follows it, using the equivalence of that test with the Fréchet form ([[Static-Viscosity-Test-Function-Equivalence]]).
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|^2$ (a coercive Hamiltonian) with $C_0 = 0$ and $C_1 = 1$, where the family is $\{0\}$ and $u \equiv 0$ solves $u + \|Du\|^2 = 0$. In the second declaration, $\sup_y \lvert H(y, 0) \rvert$ is a supremum of a nonempty set bounded above (coercivity includes boundedness of $H$ on $\mathbb{R}^n \times B(0, R)$), so it takes no junk value. The supremum defining $u$ is over a family that contains $-C_0$ and is bounded above by $C_0$, so no junk value occurs there. The Fréchet differentials inside the solution notion are inequality-defined sets, empty where there is no differential. There is no integral and no division.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.30.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PerronStatic`

**Lean:** `PDEBase.HamiltonJacobi.perronStaticSupremum_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.PerronStatic`

```lean
PDEBase.HamiltonJacobi.perronStaticSupremum_isStaticViscositySolution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian H) {C₀ : ℝ}
  (hC₀ : ∀ (x : EuclideanSpace ℝ (Fin n)), |H x 0| ≤ C₀) {C₁ : NNReal}
  (hC₁ : ∀ (x p : EuclideanSpace ℝ (Fin n)), H x p ≤ C₀ + 1 → ‖p‖ ≤ ↑C₁) :
  (∀ (x : EuclideanSpace ℝ (Fin n)),
      -C₀ ≤ PDEBase.HamiltonJacobi.perronStaticSupremum H C₀ C₁ x ∧
        PDEBase.HamiltonJacobi.perronStaticSupremum H C₀ C₁ x ≤ C₀) ∧
    LipschitzWith C₁ (PDEBase.HamiltonJacobi.perronStaticSupremum H C₀ C₁) ∧
      PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (PDEBase.HamiltonJacobi.perronStaticSupremum H C₀ C₁)
```

**Proof record:** [[Perron-Static-Viscosity-Solution.proof]]

## Lean dependencies

- [[Coercive-Static-Hamiltonian]]
- [[Perron-Static-Supremum]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
