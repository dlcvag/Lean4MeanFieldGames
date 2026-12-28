---
type: "theorem"
title: "Comparison principle for the static Hamilton–Jacobi equation"
summary: "Under Lipschitz conditions on the Hamiltonian, a bounded uniformly continuous viscosity subsolution of u + H(x, Du) = 0 on the whole space lies below every bounded uniformly continuous viscosity supersolution."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.staticViscosity_comparison"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticComparison"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, $C \ge 0$, and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy, for all $x, y, p, q \in \mathbb{R}^n$,
$$
\lvert H(x, p) - H(y, p) \rvert \le C\,(1 + \|p\|)\,\|x - y\|, \qquad \lvert H(x, p) - H(x, q) \rvert \le C\,\|p - q\|.
$$
Let $u, v : \mathbb{R}^n \to \mathbb{R}$ be bounded and uniformly continuous. Suppose $u$ is a [[Static-Viscosity-Subsolution]] and $v$ is a [[Static-Viscosity-Supersolution]] of $u + H(x, Du) = 0$ on all of $\mathbb{R}^n$, that is, for every $x$ and every $p$ in the Fréchet superdifferential of $u$ at $x$ one has $u(x) + H(x, p) \le 0$, and for every $x$ and every $p$ in the Fréchet subdifferential of $v$ at $x$ one has $v(x) + H(x, p) \ge 0$. Then $u(x) \le v(x)$ for every $x \in \mathbb{R}^n$.

## Why it matters

The comparison principle gives uniqueness of bounded uniformly continuous viscosity solutions ([[Static-Viscosity-Uniqueness]]) and is the basis for the stability and a priori estimate arguments for the static equation. It is the model for the time-dependent comparison principle used for the Cauchy problem.

## Proof idea

The proof is the doubling-of-variables argument. One assumes $\sup (u - v) > 0$ and considers the function $u(x) - v(y) - |x - y|^2/\varepsilon^2 - \varepsilon(|x|^2 + |y|^2)$; the penalisation by $\varepsilon(|x|^2 + |y|^2)$ makes the supremum attained on a compact set. At a maximum point $(x_\varepsilon, y_\varepsilon)$, the gradients of the test terms lie in the superdifferential of $u$ at $x_\varepsilon$ and the subdifferential of $v$ at $y_\varepsilon$, so both viscosity inequalities apply. Subtracting them and using the two Lipschitz conditions on $H$ together with the estimate $|x_\varepsilon - y_\varepsilon| = o(\varepsilon)$ from uniform continuity of $u$ and $v$ gives a contradiction as $\varepsilon \to 0$.

## Fidelity

1. Tran (2021), Theorem 1.18 (comparison principle for the static equation), `chapter1-HJ.tex`, lines 827–831, proof lines 840–941.
2. Differences from the book:
   - The book's constant satisfies $C > 0$; the Lean allows $C \ge 0$, which covers the same conditions (a larger constant may always be used).
   - The book's $u, v \in \mathrm{BUC}(\mathbb{R}^n)$ is a bounded uniformly continuous function; the Lean states boundedness (range bounded) and uniform continuity separately. The Lean's notion of subsolution and supersolution does not include continuity, which is assumed in the hypotheses.
   - The viscosity notion is Definition 1.9 via Fréchet super- and subdifferentials, as in the book; the equation has the form $F(x, r, p) = r + H(x, p)$.
   - The Hamiltonian is a function of two points of $\mathbb{R}^n$ (the gradient is represented by a vector); it is not assumed continuous, but the Lipschitz conditions imply continuity.
3. Vacuity check: the hypotheses are satisfiable, for example $H = 0$, $C = 0$, $u = -1$, $v = 1$ (then every differential is a subset of a singleton $\{0\}$ and $u + H \le 0$, $v + H \ge 0$); or $H(x, p) = \|p\|$ with $C = 1$. No derivative with a junk value is used: the differentials are the Fréchet super- and subdifferential sets defined by an inequality, empty where the function has none. No integral, infimum, supremum or division appears in the statement.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.18.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparison`

**Lean:** `PDEBase.HamiltonJacobi.staticViscosity_comparison`, in `PDEBase.HamiltonJacobi.StaticComparison`

```lean
PDEBase.HamiltonJacobi.staticViscosity_comparison {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hHx : ∀ (x y p : EuclideanSpace ℝ (Fin n)), |H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖)
  (hHp : ∀ (x p q : EuclideanSpace ℝ (Fin n)), |H x p - H x q| ≤ C * ‖p - q‖)
  {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu_bdd : Bornology.IsBounded (Set.range u))
  (hu_uc : UniformContinuous u) (hv_bdd : Bornology.IsBounded (Set.range v))
  (hv_uc : UniformContinuous v)
  (hu_sub : PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
  (hv_sup :
    PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v)
  (x : EuclideanSpace ℝ (Fin n)) : u x ≤ v x
```

**Proof record:** [[Static-Viscosity-Comparison.proof]]

## Lean dependencies

- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
