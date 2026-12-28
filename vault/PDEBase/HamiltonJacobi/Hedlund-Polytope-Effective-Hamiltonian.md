---
type: "theorem"
title: "Every centrally symmetric rational polytope is the support set of an effective Hamiltonian |p|/a(y)"
summary: "For n ≥ 3 and a centrally symmetric polytope P with rational vertices and nonempty interior, there is a smooth periodic a > 0 such that H(y, p) = |p|/a(y) has effective Hamiltonian H̄(p) = max over q in P of p·q."
tags: ["pde", "hamilton-jacobi", "homogenization", "effective-hamiltonian", "hedlund-example"]
aliases: ["Theorem 8.7 of Tran"]
lean: ["PDEBase.HamiltonJacobi.exists_smooth_periodic_effectiveHamiltonian_polytope"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HedlundPolytope"
task: "TRAN-THM-8-7"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 3$ and let $P \subseteq \mathbb{R}^n$ be the convex hull of a finite set of vectors with rational coordinates, with $P = -P$ and nonempty interior (a centrally symmetric polytope with rational vertices and nonempty interior). Then there is a smooth function $a : \mathbb{R}^n \to (0, \infty)$, $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]), such that $H(y, p) = \lvert p\rvert / a(y)$ is a [[Periodic-Coercive-Hamiltonian|periodic coercive Hamiltonian]] and its [[Effective-Hamiltonian]] is
$$
\overline{H}(p) = \max_{q \in P}\, p\cdot q \qquad \text{for all } p \in \mathbb{R}^n.
$$

## Why it matters

It generalizes the Hedlund example, where $P$ is a cube and $\overline{H}(p) = \max_i\lvert p_i\rvert/\delta$. It shows that in dimension three and higher the effective Hamiltonian of a smooth, convex, even Hamiltonian can have any rational polytope as the unit ball of its dual norm: $\overline{H}$ is then only Lipschitz, with many flat faces on its level sets, and the projected Aubry and Mather sets of such an $H$ can be small (the weak KAM remark after Theorem 8.5). In the language of geometry, it realizes every rational polytope as a stable norm unit ball.

## Proof idea

Let $\pm q_1, \dots, \pm q_m$ be the vertices and $L_i = \mathbb{R}q_i$. Choose $y_1, \dots, y_m \in (0, 1)^n$ so that the closed orbits $y_i + L_i + \mathbb{Z}^n$ on the torus are pairwise disjoint (this needs $n \ge 3$ and that the $q_i$ are rational, so that the orbits are closed), and $\delta$ so small that their $\delta$-neighbourhoods $U_{\delta,i}$ are disjoint. Take a smooth periodic $a_A$ equal to $1/(A\lvert q_i\rvert)$ on the $i$-th orbit, between $1/(A\lvert q_i\rvert)$ and $1$ on $U_{\delta,i}$, and $1$ elsewhere, with $A$ large. For $\lvert p\rvert = 1$, a periodic $\phi$ with $D\phi = -p_i^\perp$ on $U_{\delta,i}$ (the part of $p$ orthogonal to $q_i$) gives $\overline{H}_A(p) \le A\max_i\lvert p\cdot q_i\rvert$ by the inf–max formula. For the lower bound, let $v$ be a $C^1$ corrector and $u = p\cdot y + v$; along the $i$-th orbit $A\lvert q_i\rvert\lvert Du\rvert = \overline{H}_A(p)$, and $u(y_i + kq_i) - u(y_i) = k\,p\cdot q_i$ for $kq_i \in \mathbb{Z}^n$, so $\overline{H}_A(p) \ge A\lvert p\cdot q_i\rvert$. Hence $\overline{H}_A(p) = A\max_i\lvert p\cdot q_i\rvert$, and $a = Aa_A$ gives $\overline{H}(p) = \max_i\lvert p\cdot q_i\rvert = \max_{q\in P}p\cdot q$.

## Fidelity

1. Tran (2021), Theorem 8.7 (`thm:polytope`), `chapter-furtherconvex.tex`, lines 508–515; proof lines 517–639, which follows Jing, Tran and Yu.
2. Differences from the book:
   - **The polytope** is given as $P = \operatorname{conv}(S)$ with $S$ finite and rational, rather than by its vertices: a polytope with rational vertices is such a hull, and the vertices of $\operatorname{conv}(S)$ lie in $S$, so the two descriptions agree. Central symmetry is $P = -P$, written $q \in P \Rightarrow -q \in P$. Nonempty interior is that of $P$.
   - **The Hamiltonian's assumptions are part of the conclusion.** `effectiveHamiltonian` takes the proof that $H$ satisfies the standing assumptions of Chapter 4 as an argument, so the Lean says there is such a proof; for $H = \lvert p\rvert/a(y)$ it is the continuity, periodicity and coercivity of $1/a$ bounded below by a positive constant.
   - **The maximum** is `sSup` of the image of $P$ under $q \mapsto p\cdot q$, a genuine maximum since $P$ is compact and nonempty.
   - $a$ is $C^\infty$ ($\infty$-times continuously differentiable) and $\mathbb{Z}^n$-periodic on $\mathbb{R}^n$, standing for $a \in C^\infty(\mathbb{T}^n, (0,\infty))$.
   - **Where the proof prints $a_A(y)\lvert p\rvert$** (Step 2) the Hamiltonian meant is $\lvert p\rvert/a_A(y)$, as the displays of the same step and the statement have (row 89 of `paper_registry/misprints/Tran2021.md`). The statement is read as printed: $H(y, p) = \lvert p\rvert/a(y)$.
3. Vacuity check: the hypotheses are satisfiable, for example the cube $[-1, 1]^3$, $n = 3$. $\lvert p\rvert/a(y)$ at $y$ is $\lvert p\rvert$ times a positive number, and coercivity of $H$ holds since $a$ is bounded above, so the existential over `hH` is not an empty promise. In two dimensions the construction does not work (Remark 8.8: the orbits cannot be disjoint), which is why $n \ge 3$ is assumed.
4. Misprint: Step 2 of the proof (see above).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HedlundPolytope`

**Lean:** `PDEBase.HamiltonJacobi.exists_smooth_periodic_effectiveHamiltonian_polytope`, in `PDEBase.HamiltonJacobi.HedlundPolytope`

```lean
PDEBase.HamiltonJacobi.exists_smooth_periodic_effectiveHamiltonian_polytope {n : ℕ} (hn : 3 ≤ n)
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS_fin : S.Finite)
  (hS_rat : ∀ s ∈ S, ∀ (i : Fin n), ∃ r, s.ofLp i = ↑r)
  (hP_symm : ∀ q ∈ (convexHull ℝ) S, -q ∈ (convexHull ℝ) S)
  (hP_int : (interior ((convexHull ℝ) S)).Nonempty) :
  ∃ a,
    ContDiff ℝ (↑⊤) a ∧
      AnalysisBase.Domains.IsPeriodic a ∧
        (∀ (y : EuclideanSpace ℝ (Fin n)), 0 < a y) ∧
          ∃ (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y p => ‖p‖ / a y),
            ∀ (p : EuclideanSpace ℝ (Fin n)),
              PDEBase.HamiltonJacobi.effectiveHamiltonian hH p =
                sSup ((fun q => inner ℝ p q) '' (convexHull ℝ) S)
```

**Proof record:** [[Hedlund-Polytope-Effective-Hamiltonian.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
