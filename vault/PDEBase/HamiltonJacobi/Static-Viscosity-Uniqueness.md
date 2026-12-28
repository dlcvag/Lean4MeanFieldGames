---
type: "theorem"
title: "Uniqueness for the static Hamilton–Jacobi equation"
summary: "Under Lipschitz conditions on the Hamiltonian, two bounded uniformly continuous viscosity solutions of u + H(x, Du) = 0 on the whole space are equal."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.staticViscosity_unique"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticComparison"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, $C \ge 0$, and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy, for all $x, y, p, q$,
$$
\lvert H(x, p) - H(y, p) \rvert \le C\,(1 + \|p\|)\,\|x - y\|, \qquad \lvert H(x, p) - H(x, q) \rvert \le C\,\|p - q\|.
$$
If $u, v : \mathbb{R}^n \to \mathbb{R}$ are bounded and uniformly continuous and both are [[Static-Viscosity-Solution]]s of $u + H(x, Du) = 0$ on $\mathbb{R}^n$, then $u = v$ as functions on $\mathbb{R}^n$.

## Why it matters

It shows that the static problem has at most one bounded uniformly continuous viscosity solution, so a solution built by any method (vanishing viscosity, Perron) is the solution. It identifies, for instance, the solution produced by Perron's method for the static equation with any other bounded uniformly continuous solution.

## Proof idea

Apply [[Static-Viscosity-Comparison]] twice: $u$ is a subsolution and $v$ a supersolution, giving $u \le v$; then with the roles exchanged, giving $v \le u$. The two inequalities give equality at every point.

## Fidelity

1. Tran (2021), Corollary 1.20 (uniqueness of viscosity solutions of the static equation), `chapter1-HJ.tex`, lines 957–960, proof lines 962–964.
2. Differences from the book: the same as for [[Static-Viscosity-Comparison]]: the constant is allowed to be $0$ (the book's is positive, which covers the same Hamiltonians), and bounded uniformly continuous is stated as two hypotheses. There is no other difference; the conclusion is equality at every point, which is what the book's $u \equiv v$ means.
3. Vacuity check: the hypotheses are satisfiable, for example $H = 0$, $C = 0$: the only static solution is $u = 0$, which is bounded and uniformly continuous, and the statement is then non-trivial (every bounded uniformly continuous solution is $0$). The differentials are sets defined by inequalities and no junk value enters. No integral, infimum, supremum or division occurs.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Corollary 1.20.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparison`

**Lean:** `PDEBase.HamiltonJacobi.staticViscosity_unique`, in `PDEBase.HamiltonJacobi.StaticComparison`

```lean
PDEBase.HamiltonJacobi.staticViscosity_unique {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hHx : ∀ (x y p : EuclideanSpace ℝ (Fin n)), |H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖)
  (hHp : ∀ (x p q : EuclideanSpace ℝ (Fin n)), |H x p - H x q| ≤ C * ‖p - q‖)
  {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu_bdd : Bornology.IsBounded (Set.range u))
  (hu_uc : UniformContinuous u) (hv_bdd : Bornology.IsBounded (Set.range v))
  (hv_uc : UniformContinuous v)
  (hu_sol : PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)
  (hv_sol : PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) v) :
  u = v
```

**Proof record:** [[Static-Viscosity-Uniqueness.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
<!-- generated:end -->
