---
type: "theorem"
title: "The Perron solution of the static equation is unique"
summary: "For a coercive Hamiltonian, the Lipschitz viscosity solution built by Perron's method is the only Lipschitz, and the only bounded continuous, viscosity solution of u + H(x, Du) = 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.perronStatic_unique_lipschitz", "PDEBase.HamiltonJacobi.perronStatic_unique_bounded_continuous"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PerronStaticUnique"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Coercive-Static-Hamiltonian]]. Put $C_0 = \sup_{y \in \mathbb{R}^n} \lvert H(y, 0) \rvert$, and for $C_1 \ge 0$ write $u_{C_1}$ for the [[Perron-Static-Supremum]] with the constants $C_0$ and $C_1$. All solutions are [[Static-Viscosity-Solution]]s of $u + H(x, Du) = 0$ on $\mathbb{R}^n$.

1. There is $C_1 \ge 0$ such that: $H(x, p) \le C_0 + 1$ implies $\|p\| \le C_1$ for all $x, p$; the function $u_{C_1}$ is $C_1$-Lipschitz and a viscosity solution; and every function $w$ that is $L$-Lipschitz for some $L \ge 0$ and a viscosity solution is equal to $u_{C_1}$.
2. There is $C_1 \ge 0$ such that $u_{C_1}$ is $C_1$-Lipschitz and a viscosity solution, and every function $w$ that is bounded, continuous, and a viscosity solution is equal to $u_{C_1}$.

## Why it matters

Together with [[Perron-Static-Viscosity-Solution]] it gives existence and uniqueness for the static equation under coercivity alone, with no Lipschitz condition on $H$ in $p$ or in $x$ and without the vanishing viscosity method. It is the static well-posedness result that the cell problem of periodic homogenization builds on.

## Proof idea

Existence and the Lipschitz bound are [[Perron-Static-Viscosity-Solution]] with $C_0 = \sup_y \lvert H(y, 0) \rvert$. For uniqueness in part 1, a Lipschitz solution $w$ is first shown to be bounded: at each of its points of differentiability, which are dense by Rademacher's theorem, $w(x) = -H(x, Dw(x))$ with $\|Dw(x)\| \le L$, and $H$ is bounded on $\mathbb{R}^n \times B(0, L + 1)$ by coercivity, so $w$ is bounded on a dense set and hence everywhere by continuity. Then both $w$ and $u_{C_1}$ are bounded and one of them is Lipschitz, so [[Static-Viscosity-Uniqueness-Lipschitz]] applies; its hypothesis that $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ is part of coercivity. For part 2, a bounded continuous solution of a coercive equation is Lipschitz by [[Static-Viscosity-Lipschitz-Coercive]], which reduces it to part 1.

## Fidelity

1. Tran (2021), Theorem 1.31, `chapter1-HJ.tex`, lines 1591–1595, with the paragraph before it, lines 1580–1585. The book gives no separate proof: it refers to Remark 1.21.
2. Differences from the book:
   - The book says $u$ is "the unique Lipschitz viscosity solution", and Part 1 states exactly that: no boundedness of the competitor $w$ is assumed. (An earlier version asked $w$ to be bounded as well, because the comparison principle used is stated for bounded functions; the boundedness is now derived as described in the proof idea. The book does not say how the comparison principle applies to an unbounded Lipschitz solution, so this step is ours, not the book's.)
   - Part 2 is stronger than the book's statement: uniqueness holds among bounded continuous solutions, not only Lipschitz ones. The book discusses this in the paragraph after the theorem, through Lemma 1.32.
   - The book writes "let $u$ be defined as in Theorem 1.30" without fixing $C_1$. The Lean states the existence of a suitable $C_1$; any $C_1$ with the sublevel property gives a solution, and by uniqueness all of them give the same function.
   - The book's Remark 1.21 is the sketch behind the uniqueness; its rigorous form is [[Static-Viscosity-Comparison-Lipschitz]].
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|^2$, where the unique solution is $0$. The supremum $\sup_y \lvert H(y, 0) \rvert$ is of a nonempty set bounded above, because coercivity includes boundedness of $H$ on $\mathbb{R}^n \times B(0, 1)$, so it is not a junk value. The uniqueness conclusions are equalities of functions; the hypotheses on $w$ in each part are satisfied by $u_{C_1}$ itself, so the quantified statements are not vacuous.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.31.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PerronStaticUnique`

**Lean:** `PDEBase.HamiltonJacobi.perronStatic_unique_lipschitz`, in `PDEBase.HamiltonJacobi.PerronStaticUnique`

```lean
PDEBase.HamiltonJacobi.perronStatic_unique_lipschitz {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian H) :
  ∃ C₁,
    (∀ (x p : EuclideanSpace ℝ (Fin n)), H x p ≤ (⨆ y, |H y 0|) + 1 → ‖p‖ ≤ ↑C₁) ∧
      LipschitzWith C₁ (PDEBase.HamiltonJacobi.perronStaticSupremum H (⨆ y, |H y 0|) C₁) ∧
        PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
            (PDEBase.HamiltonJacobi.perronStaticSupremum H (⨆ y, |H y 0|) C₁) ∧
          ∀ (L : NNReal) (w : EuclideanSpace ℝ (Fin n) → ℝ),
            LipschitzWith L w →
              PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w →
                w = PDEBase.HamiltonJacobi.perronStaticSupremum H (⨆ y, |H y 0|) C₁
```

**Proof record:** [[Perron-Static-Uniqueness.proof]]

## Lean dependencies

- [[Coercive-Static-Hamiltonian]]
- [[Perron-Static-Supremum]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
