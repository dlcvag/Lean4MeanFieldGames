---
type: "theorem"
title: "Existence, uniqueness and Lipschitz regularity for the Cauchy problem"
summary: "For a continuous coercive Hamiltonian with the Lipschitz structure condition and a C1 initial datum with bounded values and derivative, the Cauchy problem has a bounded uniformly continuous viscosity solution, Lipschitz in space and time with the book's time constant, and it is the only such solution."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyExistenceUniqueness"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$, $C \ge 0$, and let $H : \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$ satisfy:

* $H$ is continuous and bounded on $\mathbb{R}^d \times \{\Vert p\Vert  \le R\}$ for every $R$;
* (coercivity) for every $M$ there is $R$ with $H(x, p) \ge M$ whenever $\Vert p\Vert  \ge R$;
* (structure) $\lvert H(x, p) - H(y, p)\rvert  \le C(1 + \Vert p\Vert )\Vert x - y\Vert $ and $\lvert H(x, p) - H(x, q)\rvert  \le C\Vert p - q\Vert $ for all $x, y, p, q$.

Let $u_0 \in C^1(\mathbb{R}^d)$ be bounded with bounded derivative. Then there is $U : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ with $U(0, \cdot) = u_0$ such that

1. $U$ is bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$ for every $T > 0$, and a [[Viscosity-Solution]] of $\partial_t U + H(x, D_x U) = 0$ on $(0, T) \times \mathbb{R}^d$ for every $T > 0$;
2. for every $C_0$ with $\lvert H(x, Du_0(x))\rvert  \le C_0$ for all $x$: $\lvert U(t + s, x) - U(t, x)\rvert  \le C_0 s$ for all $t, s \ge 0$ and $x$;
3. there is $L \ge 0$ with $\lvert U(t, x) - U(t, y)\rvert  \le L\Vert x - y\Vert $ for all $t \ge 0$ and $x, y$;
4. every $V$ that is bounded and uniformly continuous on each $[0, T] \times \mathbb{R}^d$, a viscosity solution on each $(0, T) \times \mathbb{R}^d$, with $V(0, \cdot) = u_0$, satisfies $V(t, x) = U(t, x)$ for all $t \ge 0$ and $x$.

## Why it matters

This is Theorem 1.36 as a single statement: the Cauchy problem for a coercive Hamiltonian is well posed in the class of bounded uniformly continuous solutions, and its solution is Lipschitz, with the time constant the book gives. It is the basis for the finite speed of propagation and large-time results that follow in the chapter.

## Proof idea

Existence and the Lipschitz bound of the solution come from [[Cauchy-Existence-Perron-Lipschitz]]. The structure condition gives the comparison principle ([[Viscosity-Comparison-Cauchy]]). By [[Cauchy-Lipschitz-Bounded-Data]], any bounded uniformly continuous solution with datum $u_0$ lies between the classical barriers $u_0 \mp C_0 t$ for every $C_0 \ge \sup_x|H(x, Du_0(x))|$, hence is Lipschitz in time with constant $C_0$ ([[Cauchy-Lipschitz-Estimates]], Steps 1 and 2) and, by coercivity and Lemma 1.33, Lipschitz in space (Step 3). Applied to $U$ this gives (2) and (3) for the constant $C_0$ the book uses, and uniqueness (4) is [[Viscosity-Uniqueness-Cauchy]].

## Fidelity

1. Tran (2021), Theorem 1.36 (label `priori estimate without Bernstein's method`), `chapter1-HJ.tex`, lines 1814–1821, proof in lines 1830–1869, with hypotheses `con:H-coercive` (line 1506), `con:u-0-Perron` (line 1689) and `con:H-Lip` (line 817).
2. Differences from the book:
   - **The route to existence departs from the book**, see [[Cauchy-Existence-Perron-Lipschitz]]: the book assumes the Perron function is continuous and gets this from a comparison principle for semicontinuous functions that it does not prove.
   - The book says "has a unique viscosity solution, which is Lipschitz in both space and time". The Lean states uniqueness in the class of solutions that are bounded and uniformly continuous on each slab $[0, T] \times \mathbb{R}^d$ (the class of the comparison principle), with the initial condition as a hypothesis, since the book does not state the class.
   - The book gives the a.e. estimate $|u_t| + |Du| \le C$; the Lean states the Lipschitz bounds, from which this follows by Rademacher's theorem (not formalized). The time constant is the book's $C_0$ (any bound of $|H(x, Du_0(x))|$); the space constant $L$ is not made explicit.
   - `con:H-coercive` asks $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$. The Lean assumes continuity and boundedness on closed balls of momenta as hypotheses; uniform continuity on these sets follows from the structure condition, so it is not assumed. Continuity is kept as a hypothesis although it also follows from the structure condition. $\|u_0\|_{C^1} < \infty$ is stated as $u_0 \in C^1$, bounded, with bounded derivative.
   - Step 1 of the book's proof prints the upper barrier as $u_0 - C_0 t$ (misprint row 26 of `paper_registry/misprints/Tran2021.md`); the Lean uses $u_0 + C_0 t$. Row 6 of the same file records that Theorems 1.36 and 1.38 share a label.
   - Momentum-last notation $H(x, p)$; time-independent Hamiltonian; viscosity solutions on the open intervals $(0, T)$.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|$ with $C = 1$ (Lipschitz in $p$, independent of $x$, bounded on balls, coercive) and $u_0 = 0$; then $U = 0$ is the solution. $C_0$ appears only as an upper bound hypothesis on $|H(x, Du_0(x))|$ (a derivative of the $C^1$ function $u_0$, no junk value), and the conclusion asserts the equation, the initial value, regularity and uniqueness, so it is not trivial.
4. Misprints: row 26 (upper barrier in Step 1) and row 6 (repeated label) of `paper_registry/misprints/Tran2021.md`. No new misprint was found in this reading, which covered the statement, the hypotheses and Step 1 to Step 3 only as far as needed to state the result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyExistenceUniqueness`

**Lean:** `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz`, in `PDEBase.HamiltonJacobi.CauchyExistenceUniqueness`

```lean
PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
  {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  (hH_cont : Continuous (Function.uncurry H))
  (hH_bdd :
    ∀ (R : ℝ),
      ∃ M,
        ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
          ‖p‖ ≤ R → |H x p| ≤ M)
  (hcoer :
    ∀ (M : ℝ),
      ∃ R,
        ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
          R ≤ ‖p‖ → M ≤ H x p)
  (hHp :
    ∀ (x : EuclideanSpace ℝ (Fin d)) (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      |H x p - H x q| ≤ C * ‖p - q‖)
  (hHx :
    ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H x p - H y p| ≤ C * ‖x - y‖ * (1 + ‖p‖))
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
  (hu₀_bdd : ∃ M, ∀ (x : EuclideanSpace ℝ (Fin d)), |u₀ x| ≤ M)
  (hDu₀ : ∃ L₀, ∀ (x : EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ u₀ x‖ ≤ L₀) :
  ∃ U,
    (∀ (x : EuclideanSpace ℝ (Fin d)), U (0, x) = u₀ x) ∧
      (∀ (T : ℝ), 0 < T → Bornology.IsBounded (U '' Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ (T : ℝ), 0 < T → UniformContinuousOn U (Set.Icc 0 T ×ˢ Set.univ)) ∧
          (∀ (T : ℝ),
              0 < T →
                PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T) (fun x x_1 p => H x_1 p)
                  U) ∧
            (∀ (C₀ : ℝ),
                (∀ (x : EuclideanSpace ℝ (Fin d)), |H x (fderiv ℝ u₀ x)| ≤ C₀) →
                  ∀ (t : ℝ),
                    0 ≤ t →
                      ∀ (s : ℝ),
                        0 ≤ s →
                          ∀ (x : EuclideanSpace ℝ (Fin d)), |U (t + s, x) - U (t, x)| ≤ C₀ * s) ∧
              (∃ L,
                  ∀ (t : ℝ),
                    0 ≤ t →
                      ∀ (x y : EuclideanSpace ℝ (Fin d)), |U (t, x) - U (t, y)| ≤ ↑L * ‖x - y‖) ∧
                ∀ (V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
                  (∀ (T : ℝ), 0 < T → Bornology.IsBounded (V '' Set.Icc 0 T ×ˢ Set.univ)) →
                    (∀ (T : ℝ), 0 < T → UniformContinuousOn V (Set.Icc 0 T ×ˢ Set.univ)) →
                      (∀ (T : ℝ),
                          0 < T →
                            PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
                              (fun x x_1 p => H x_1 p) V) →
                        (∀ (x : EuclideanSpace ℝ (Fin d)), V (0, x) = u₀ x) →
                          ∀ (t : ℝ), 0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin d)), V (t, x) = U (t, x)
```

**Proof record:** [[Cauchy-Existence-Uniqueness-Lipschitz.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
