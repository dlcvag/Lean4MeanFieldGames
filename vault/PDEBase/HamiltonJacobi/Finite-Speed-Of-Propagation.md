---
type: "theorem"
title: "Finite speed of propagation for Hamilton–Jacobi equations"
summary: "For a Hamiltonian that is Lipschitz in the sense of the comparison principle, a bounded uniformly continuous subsolution lies below a supersolution inside a shrinking ball if it does so initially in the larger ball."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.finite_speed_of_propagation"]
challenge: "Challenges.PDEBase.HamiltonJacobi.FiniteSpeed"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $C > 0$ and $R > 0$, and let $H_0(p, x)$, with $p \in (\mathbb{R}^d)^*$ and $x \in \mathbb{R}^d$, satisfy for all $p, q, x, y$
$$
\lvert H_0(p, x) - H_0(q, x) \rvert \le C\,\|p - q\|, \qquad \lvert H_0(p, x) - H_0(p, y) \rvert \le C\,\|x - y\|\,(1 + \|p\|).
$$
Let $u, v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be bounded and uniformly continuous on $[0, R/C] \times \mathbb{R}^d$. Suppose $u$ is a [[Viscosity-Subsolution]] and $v$ is a [[Viscosity-Supersolution]] of $\partial_t u + H_0(D_x u, x) = 0$ on $(0, R/C) \times \mathbb{R}^d$, and that $u(0, x) \le v(0, x)$ for all $x$ in the open ball $B(0, R)$. Then $u(t, x) \le v(t, x)$ for all $t \in [0, R/C]$ and all $x$ in the open ball $B(0, R - Ct)$.

## Why it matters

It says that information in these equations travels at speed at most $C$: the values of a solution at $(t, x)$ depend only on the initial data in the ball of radius $Ct$ around $x$. It is a localised comparison principle and the first step towards local theory.

## Proof idea

As in the book, put $w = u - v$. By [[Viscosity-Subsolution-Difference]], $w$ is a viscosity subsolution of the front-propagation equation $\partial_t w - C\|D_x w\| = 0$, and it is bounded and uniformly continuous on $[0, R/C] \times \mathbb{R}^d$ with $w(0, \cdot) \le 0$ on $B(0, R)$. By [[Front-Propagation-Cone-Bound]], $w \le 0$ in the cone $\{(t, x) : \|x\| < R - Ct\}$ for $t \in [0, R/C]$. This is the claim.

## Fidelity

1. Tran (2021), Theorem 1.39 (finite speed of propagation), label `thm: finite speed of propagation`, `chapter1-HJ.tex`, lines 1951–1959, proof lines 2059–2062.
2. Differences from the book:
   - The book states the theorem for a subsolution and a supersolution of the Cauchy problem `Cauchy-finite-speed` on $\mathbb{R}^n \times (0, \infty)$, with no explicit regularity of $u, v$ and with the data of the standing Lipschitz assumption $|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|$, $|H(x, p) - H(x, q)| \le C|p - q|$. The Lean states that $u$ and $v$ are sub- and supersolution on the finite time interval $(0, R/C)$ only, and assumes them bounded and uniformly continuous on the closed slab $[0, R/C] \times \mathbb{R}^d$. The extra regularity is what the comparison principle needs and the book leaves it implicit (it is the standard class $\mathrm{BUC}$ of Section 1.6).
   - The book's conclusion is for all $x \in B(0, R - Ct)$ and $t \le R/C$; the Lean takes $t \in [0, R/C]$, where at $t = R/C$ the ball $B(0, R - Ct)$ is empty and the statement is empty, and at $t = 0$ it is the hypothesis.
   - The book's constant is $C > 0$; the Lean requires $C > 0$ and $R > 0$ (the quantity $R/C$ is a division, but $C > 0$ is assumed, so it is not a junk value).
   - The Hamiltonian is written $H_0(p, x)$ with $p$ a continuous linear functional.
3. Vacuity check: the hypotheses are satisfiable, for example $H_0 = 0$, $u = v = 0$ (or $H_0(p, x) = \|p\|$, $C = 1$, $u = v = 0$), for any $C, R > 0$. The only division is $R/C$ with $C > 0$ assumed. The statement uses image-boundedness and uniform continuity on a closed slab, with no derivative with junk values (test functions are $C^1$), no integral, infimum or supremum.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.39.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.FiniteSpeed`

**Lean:** `PDEBase.HamiltonJacobi.finite_speed_of_propagation`, in `PDEBase.HamiltonJacobi.FiniteSpeed`

```lean
PDEBase.HamiltonJacobi.finite_speed_of_propagation {d : ℕ} {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
  {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hHp :
    ∀ (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
  (hHx :
    ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
  {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu_bdd : Bornology.IsBounded (u '' Set.Icc 0 (R / C) ×ˢ Set.univ))
  (hu_uc : UniformContinuousOn u (Set.Icc 0 (R / C) ×ˢ Set.univ))
  (hv_bdd : Bornology.IsBounded (v '' Set.Icc 0 (R / C) ×ˢ Set.univ))
  (hv_uc : UniformContinuousOn v (Set.Icc 0 (R / C) ×ˢ Set.univ))
  (hu_sub :
    PDEBase.HamiltonJacobi.IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun x x_1 p => H₀ p x_1) u)
  (hv_sup :
    PDEBase.HamiltonJacobi.IsViscositySupersolution (Set.Ioo 0 (R / C)) (fun x x_1 p => H₀ p x_1) v)
  (hinit : ∀ x ∈ Metric.ball 0 R, u (0, x) ≤ v (0, x)) (t : ℝ) :
  t ∈ Set.Icc 0 (R / C) → ∀ x ∈ Metric.ball 0 (R - C * t), u (t, x) ≤ v (t, x)
```

**Proof record:** [[Finite-Speed-Of-Propagation.proof]]

## Lean dependencies

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
