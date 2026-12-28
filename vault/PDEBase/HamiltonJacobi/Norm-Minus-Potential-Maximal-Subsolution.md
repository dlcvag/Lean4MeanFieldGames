---
type: "theorem"
title: "For H = |p| - V with V >= 0, m_0 is a global solution exactly when V(0) = 0"
summary: "For H(x, p) = |p| - V(x) with V >= 0: 0 is a global subsolution at level 0, m_0 >= 0 and m_0(0) = 0; and if V is bounded and uniformly continuous, m_0 is a viscosity solution of |Du| = V on R^n if and only if V(0) = 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isStaticViscositySolution_iff", "PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isStaticViscositySolution", "PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_not_isStaticViscositySupersolution", "PDEBase.HamiltonJacobi.zero_mem_globalLipschitzSubsolutions_norm_sub", "PDEBase.HamiltonJacobi.zero_mem_admissibleSubsolutionLevels_norm_sub", "PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_nonneg", "PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_zero"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V : \mathbb{R}^n \to \mathbb{R}$ with $V(x) \ge 0$ for all $x$, and let $H(x, p) = \Vert p \Vert - V(x)$. Let $m_0$ be the [[Maximal-Subsolution-With-Vertex]] of $H$ at level $\mu = 0$.

1. The zero function is a global Lipschitz subsolution of $H(x, Dv) = 0$, so $0$ is an admissible level ([[Admissible-Subsolution-Levels]]), and $m_0(0) = 0$.
2. If moreover $V$ is bounded and uniformly continuous, then $m_0(x) \ge 0$ for every $x$.
3. If moreover $V$ is bounded and uniformly continuous and $V(0) > 0$, then $m_0$ is not a [[Static-Viscosity-Supersolution]] of $\Vert Du \Vert - V(x) = 0$ on $\mathbb{R}^n$; in particular it is not a [[Static-Viscosity-Solution]] there.
4. If moreover $V$ is bounded and uniformly continuous and $V(0) = 0$, then $m_0$ is a [[Static-Viscosity-Solution]] of $\Vert Du \Vert - V(x) = 0$ on $\mathbb{R}^n$.
5. Hence, for $V$ bounded, uniformly continuous and nonnegative, $m_0$ is a viscosity solution of $\Vert Du \Vert - V(x) = 0$ on $\mathbb{R}^n$ if and only if $V(0) = 0$.

## Why it matters

It shows that whether $m_\mu$ is a global solution is decided at its vertex: a positive potential at the vertex leaves room for a test function from below.

## Proof idea

The zero function has zero superdifferential, and $\Vert 0 \Vert - V(x) \le 0$. Since $0$ is a competitor in the supremum defining $m_0(x) = m_0(x, 0)$, $m_0 \ge 0$, and every term $v(0) - v(0)$ vanishes at $x = 0$. For item 3, the zero function touches $m_0 \ge 0$ from below at $0$, where $m_0(0) = 0$, and the supersolution test would require $\Vert 0 \Vert - V(0) \ge 0$. For item 4, $m_0$ is a subsolution on $\mathbb{R}^n$ ([[Maximal-Subsolution-Global-Characterization]]) and a supersolution on $\mathbb{R}^n \setminus \{0\}$ (Theorem 2.39, [[Maximal-Subsolution-Lipschitz]]); at $0$ the supersolution test asks $\Vert p \Vert - V(0) = \Vert p \Vert \ge 0$ for each subgradient $p$, which always holds. Item 5 is items 3 and 4, since $V(0) \ge 0$.

## Fidelity

1. Tran (2021), Proposition 2.43, label `prop: m-0`, `chapter2-HJ.tex`, lines 1575–1578; proof lines 1580–1612.
2. Differences from the book (this is the full statement of Proposition 2.43):
   - The proposition states that $m_0$ is a global viscosity solution if and only if $V(0) = 0$, which is item 5. Item 3 is the "only if" direction and item 4 the "if" direction.
   - **The proof of item 4 at the vertex is shorter than the book's.** The book (lines 1597–1611) shows that $|m_0(x)| \le \omega(r) |x|$ on $B(0, r)$, so $m_0$ is differentiable at $0$ with $Dm_0(0) = 0$, and concludes. The supersolution test at $0$ with $V(0) = 0$ is $\Vert p \Vert \ge 0$, true for every $p$, so the Lean proves it directly and does not use the differentiability; the rest of the proof (solution away from $0$ by Theorem 2.39, subsolution everywhere) is the book's.
   - Items 1 and 2 are the first lines of the book's proof ("$0$ is a global subsolution, hence $m_0 \ge 0$ and $m_0(0) = 0$; this gives $\mu_* \le 0$"). Items 1 and $m_0(0) = 0$ need only $V \ge 0$; item 2 uses boundedness and uniform continuity of $V$, under which $H$ is coercive and the supremum defining $m_0$ is genuine.
   - The book assumes $V \in \mathrm{BUC}(\mathbb{R}^n)$ throughout; the Lean assumes it where it is used. No dimension restriction.
3. Vacuity check: the hypotheses are satisfiable, for example $V \equiv 1$, where item 3 applies, and $V \equiv 0$, where item 4 applies. Junk values: under the hypotheses of item 2 the supremum defining $m_0(x)$ is over a nonempty set bounded above ([[Maximal-Subsolution-Global-Characterization]]), so it is genuine; item 1's $m_0(0) = 0$ holds since every element of the set is $0$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Proposition 2.43.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isStaticViscositySolution_iff`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`

```lean
PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isStaticViscositySolution_iff {n : ℕ}
  {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_bdd : Bornology.IsBounded (Set.range V))
  (hV_uc : UniformContinuous V) (hV_nonneg : ∀ (x : EuclideanSpace ℝ (Fin n)), 0 ≤ V x) :
  PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x x_1 p => ‖p‖ - V x)
      (PDEBase.HamiltonJacobi.maximalSubsolution (fun x p => ‖p‖ - V x) 0) ↔
    V 0 = 0
```

**Proof record:** [[Norm-Minus-Potential-Maximal-Subsolution.proof]]

## Lean dependencies

- [[Admissible-Subsolution-Levels]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
