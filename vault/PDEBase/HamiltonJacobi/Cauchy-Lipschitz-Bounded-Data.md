---
type: "theorem"
title: "Lipschitz regularity and uniqueness for the Cauchy problem with smooth bounded data"
summary: "For a coercive Hamiltonian with the Lipschitz structure and a C1 initial datum with bounded values and derivative, every bounded uniformly continuous viscosity solution of the Cauchy problem is Lipschitz in space and time and is unique; the barriers u0 -/+ C0 t are derived by comparison, not assumed."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.cauchy_barriers_of_comparison", "PDEBase.HamiltonJacobi.cauchy_lipschitz_of_bounded_C1_data", "PDEBase.HamiltonJacobi.cauchy_unique_of_bounded_uc"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyLipschitzData"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$, $C \ge 0$, and let $H_0 : (\mathbb{R}^d)^* \times \mathbb{R}^d \to \mathbb{R}$ satisfy the two Lipschitz conditions of [[Viscosity-Comparison-Cauchy]] with constant $C$. Let $u_0 \in C^1(\mathbb{R}^d)$ be bounded with $\|Du_0\| \le K$.

1. (Barriers.) Let $C_0 \ge \sup_x |H_0(Du_0(x), x)|$, and let $u$ be bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$ and a [[Viscosity-Solution]] of $\partial_t u + H_0(D_x u, x) = 0$ on $(0, T) \times \mathbb{R}^d$ for every $T > 0$, with $u(0, \cdot) = u_0$. Then $u_0(x) - C_0 t \le u(t, x) \le u_0(x) + C_0 t$ for all $t \ge 0$ and $x$.
2. (Lipschitz regularity.) Assume in addition that $H_0$ is bounded on $\{\|p\| \le R\} \times \mathbb{R}^d$ for every $R$ and is coercive: for every $M$ there is $R$ with $H_0(p, x) \ge M$ whenever $\|p\| \ge R$. Then for such a $u$ there are $C_0 \ge 0$ and $L \ge 0$ with $|u(t + s, x) - u(t, x)| \le C_0 s$ and $|u(t, x) - u(t, y)| \le L\|x - y\|$ for all $t, s \ge 0$ and $x, y$.
3. (Uniqueness.) Two viscosity solutions bounded and uniformly continuous on every slab $[0, T] \times \mathbb{R}^d$ with the same initial values agree for all $t \ge 0$ (this does not use $C^1$ data or coercivity).

## Why it matters

It is the a priori half of Tran's Theorem 1.36: regularity and uniqueness of the solution of the Cauchy problem, with the barrier hypothesis of [[Cauchy-Lipschitz-Estimates]] removed. Existence of such a solution (by Perron's method, without the continuity assumption of [[Perron-Cauchy-Viscosity-Solution]]) is not part of it.

## Proof idea

For (1), the functions $\varphi_\mp(t, x) = u_0(x) \mp C_0 t$ are classical, hence viscosity, sub- and supersolutions on every slab: their time derivative is $\mp C_0$, their spatial gradient is $Du_0(x)$, and $|H_0(Du_0(x), x)| \le C_0$. They are bounded and uniformly continuous on slabs because $u_0$ is bounded and Lipschitz. The comparison principle [[Viscosity-Comparison-Cauchy]] applied on the slab $[0, t + 1]$ to $\varphi_-$ and $u$, and to $u$ and $\varphi_+$, gives the barriers, since $\varphi_-(0, \cdot) = u_0 = u(0, \cdot) = \varphi_+(0, \cdot)$ up to the order. For (2), take $C_0 = \sup\{|H_0(p, x)| : \|p\| \le K\}$, which is finite by the boundedness of $H_0$, and apply the estimates of [[Cauchy-Lipschitz-Estimates]] (time translation and comparison for time, Lemma 1.33 and coercivity for space). For (3), apply [[Viscosity-Uniqueness-Cauchy]] on the slab $[0, t + 1]$.

## Fidelity

1. Tran (2021), Theorem 1.36 (label `priori estimate without Bernstein's method`), `chapter1-HJ.tex`, lines 1814–1821, proof in lines 1830–1869; Step 1 uses the barriers of Theorem 1.34 (lines 1701–1714), which the Lean derives instead by the comparison principle.
2. Differences from the book:
   - The book proves existence, uniqueness and regularity together, taking the Perron function of Theorem 1.34 as the solution. This note formalizes the statement for a given solution: existence is not formalized (it needs Perron's method for semicontinuous functions and a comparison principle for them, which the library does not have). So Lean says "every bounded uniformly continuous viscosity solution is Lipschitz, and it is unique", which is the regularity and uniqueness part of the theorem.
   - The book's class for the solution is not stated in the theorem; the Lean fixes it as bounded and uniformly continuous on each slab $[0, T] \times \mathbb{R}^d$ (the class of the comparison principle), with the initial condition $u(0, \cdot) = u_0$ a hypothesis outside the definition of viscosity solution.
   - The book assumes `(con:H-coercive)` (boundedness and uniform continuity of $H$ on $\mathbb{R}^n \times B(0, R)$ for every $R$, and coercivity uniformly in $x$) together with `(con:H-Lip)`. The Lean uses the two Lipschitz conditions, boundedness of $H_0$ where the momentum is bounded, and coercivity in the form $\forall M, \exists R, \forall p\, x, R \le \|p\| \to M \le H_0(p, x)$; uniform continuity on $\mathbb{R}^n \times B(0, R)$ follows from the Lipschitz conditions. The book's $\|u_0\|_{C^1} < \infty$ is stated as $u_0 \in C^1$, bounded, with bounded derivative.
   - The constant $C_0$ in the book bounds $|H(x, Du_0(x))|$ and is the barrier slope; the Lean takes $C_0 = \sup\{|H_0(p, x)| : \|p\| \le K\}$ (any larger value also works for (1)).
   - The book states the conclusion as $|u_t| + |Du| \le C$ almost everywhere; the Lean states Lipschitz constants in time and space (equivalent by Rademacher's theorem, not formalized).
   - The book's Step 1 prints the upper barrier as $u_0 - C_0 t$ where $u_0 + C_0 t$ is meant (misprint row in `paper_registry/misprints/Tran2021.md`, finding 26); the Lean uses $u_0 + C_0 t$.
   - Momentum-first notation $H_0(p, x)$, time-dependent viscosity definition on the open sets $(0, T)$, as in [[Viscosity-Comparison-Cauchy]].
3. Vacuity check: the hypotheses are satisfiable, for example $H_0(p, x) = \|p\|$ with $C = 1$ (it is Lipschitz in $p$, independent of $x$, bounded on balls and coercive), $u_0 = 0$ and $u = 0$, a solution with $C_0 = 0$. The only supremum is of $|H_0|$ on $\{\|p\| \le K\} \times \mathbb{R}^d$, which is bounded by hypothesis, so no junk value occurs; derivatives are of $C^1$ functions or of the classical barriers.
4. Misprints: the upper-barrier misprint in Step 1 (see above) is the one on record for this theorem.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyLipschitzData`

**Lean:** `PDEBase.HamiltonJacobi.cauchy_barriers_of_comparison`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`

```lean
PDEBase.HamiltonJacobi.cauchy_barriers_of_comparison {d : ℕ} {C C₀ : ℝ} (hC : 0 ≤ C)
  {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hHp :
    ∀ (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
  (hHx :
    ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
  (hu₀_bdd : Bornology.IsBounded (Set.range u₀))
  (hu₀_grad : ∃ K, ∀ (x : EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ u₀ x‖ ≤ K)
  (hH_u₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), |H₀ (fderiv ℝ u₀ x) x| ≤ C₀)
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' Set.Icc 0 T ×ˢ Set.univ))
  (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hu_sol :
    ∀ T > 0, PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T) (fun x x_1 p => H₀ p x_1) u)
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin d)), u (0, x) = u₀ x) :
  (∀ t ≥ 0, ∀ (x : EuclideanSpace ℝ (Fin d)), u₀ x - C₀ * t ≤ u (t, x)) ∧
    ∀ t ≥ 0, ∀ (x : EuclideanSpace ℝ (Fin d)), u (t, x) ≤ u₀ x + C₀ * t
```

**Proof record:** [[Cauchy-Lipschitz-Bounded-Data.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
