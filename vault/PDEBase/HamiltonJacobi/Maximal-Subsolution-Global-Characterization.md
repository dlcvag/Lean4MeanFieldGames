---
type: "theorem"
title: "The maximal subsolution with a vertex is the supremum of global subsolutions"
summary: "For convex coercive H and n > 0: a Lipschitz subsolution of H(x, Du) = mu away from a point is a subsolution everywhere; m_mu(x, y) is finite and equals the supremum of u(x) over Lipschitz subsolutions on R^n minus {y} vanishing at y; and x -> m_mu(x, y) is a global subsolution."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.metricSubsolution_eq_sSup_punctured", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_punctured", "PDEBase.HamiltonJacobi.metricSubsolution_bddAbove", "PDEBase.HamiltonJacobi.metricSubsolution_isStaticViscositySubsolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MetricSubsolutions"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Coercive-Static-Hamiltonian]], let $\mu \in \mathbb{R}$, and let $m_\mu(x, y)$ be the [[Metric-Subsolution-Function]].

1. (Finiteness.) For all $x, y$, the set $\{ v(x) - v(y) \}$ over global Lipschitz subsolutions $v$ of $H(x, Dv) = \mu$ is bounded above.
2. (Global subsolution.) If $\mu$ is an admissible level ([[Admissible-Subsolution-Levels]]), then for every $y$ the function $x \mapsto m_\mu(x, y)$ is a [[Static-Viscosity-Subsolution]] of $H(x, Du) - \mu = 0$ on $\mathbb{R}^n$.

Suppose moreover that $n > 0$ and that $p \mapsto H(x, p)$ is convex for every $x$.

3. (Removable point.) If $u : \mathbb{R}^n \to \mathbb{R}$ is Lipschitz and is a viscosity subsolution of $H(x, Du) - \mu = 0$ on $\mathbb{R}^n \setminus \{ y \}$, then it is a viscosity subsolution on all of $\mathbb{R}^n$.
4. (The two definitions agree.) For all $x, y$,
$$
m_\mu(x, y) = \sup \{ u(x) \,:\, u \text{ Lipschitz},\ u(y) = 0,\ u \text{ a viscosity subsolution of } H(x, Du) = \mu \text{ in } \mathbb{R}^n \setminus \{ y \} \}.
$$
With $y = 0$, the right side is Tran's Definition 2.38 of the maximal subsolution, and the left side is the [[Maximal-Subsolution-With-Vertex]].

The suprema are suprema of sets of real numbers, with Lean's value $0$ when the set is empty or unbounded; item 1 rules out unboundedness, and for an admissible $\mu$ the sets are nonempty.

## Why it matters

Item 4 shows that the library's definition of the maximal subsolution, through global subsolutions, is the book's, through the pointed problem; item 2 is the book's "in particular, $m_\mu$ is also a global subsolution". Item 3 is the removability of a point for convex equations, which makes the two classes of subsolutions the same up to the normalization $u(y) = 0$.

## Proof idea

Item 1: coercivity bounds the superdifferentials of every subsolution, so every global Lipschitz subsolution is Lipschitz with a common constant ([[Maximal-Subsolution-Lipschitz]]), and $v(x) - v(y) \le C \Vert x - y \Vert$. Item 2: $m_\mu(\cdot, y)$ is the supremum of a family of subsolutions with a common Lipschitz constant, and such a supremum is a subsolution ([[Static-Viscosity-Subsolution-Supremum]]). Item 3: for convex $H$ a Lipschitz subsolution is an almost-everywhere subsolution ([[Convex-Subsolution-Ae-Characterization]]); removing the single point $y$, a null set when $n > 0$, does not change that, and the converse direction gives the subsolution property on $\mathbb{R}^n$. Item 4: by item 3, $u \mapsto u$ and $v \mapsto v - v(y)$ map each class onto the other.

## Fidelity

1. Tran (2021), Corollary 2.41, label `cor: m-mu`, `chapter2-HJ.tex`, lines 1536–1543, with Remark 2.40 (lines 1526–1532) and Definition 2.38 (lines 1485–1491). Standing assumption `con:H-maximal-sub-coercive` (lines 1464–1470).
2. Differences from the book:
   - The book states Corollary 2.41 as $m_\mu(x) = \sup \{ v(x) - v(0) \}$, with $m_\mu$ defined by the pointed problem. The library defines $m_\mu$ by the right side, so the content of the corollary is item 4, read from right to left, with the vertex $y$ in place of $0$. The book's "in particular" is item 2.
   - Remark 2.40 says that a Lipschitz subsolution of the pointed problem is a global subsolution, and that $v - v(0)$ is a subsolution of the pointed problem for a global $v$. The first is item 3; the second is immediate and is used in the proof of item 4. The book calls item 3 "clear"; its proof needs convexity and $n > 0$ (for $n = 0$, $\mathbb{R}^n \setminus \{ y \}$ is empty, every $u$ is a subsolution there, and item 3 fails when $H(0, 0) > \mu$), which the Lean assumes.
   - The book assumes $\mu \ge \mu_*$; items 1, 3 and 4 hold for every $\mu$, and item 2 assumes $\mu$ admissible.
   This is the full statement of Corollary 2.41 and Remark 2.40.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert$, $n = 1$, $\mu = 1$. Junk values: see the last paragraph of the Statement.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Remark 2.40 or Corollary 2.41.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MetricSubsolutions`

**Lean:** `PDEBase.HamiltonJacobi.metricSubsolution_eq_sSup_punctured`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`

```lean
PDEBase.HamiltonJacobi.metricSubsolution_eq_sSup_punctured {n : ℕ} (hn : 0 < n)
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
  (hH : PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian H)
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (x y : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.metricSubsolution H μ x y =
    sSup
      ((fun u => u x) ''
        {u |
          (∃ K, LipschitzWith K u) ∧
            u y = 0 ∧
              PDEBase.HamiltonJacobi.IsStaticViscositySubsolution (Set.univ \ {y})
                (fun z x p => H z p - μ) u})
```

**Proof record:** [[Maximal-Subsolution-Global-Characterization.proof]]

## Lean dependencies

- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Metric-Subsolution-Function]]
- [[Static-Viscosity-Subsolution]]
<!-- generated:end -->
