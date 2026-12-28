---
type: "theorem"
title: "Difference of a viscosity sub- and supersolution"
summary: "If u is a viscosity subsolution and v a viscosity supersolution of a Lipschitz Hamilton–Jacobi equation, then u - v is a viscosity subsolution of the front-propagation equation w_t - C |D w| = 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscositySubsolution_sub_of_sub_sup"]
challenge: "Challenges.PDEBase.HamiltonJacobi.FiniteSpeedLemmas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $I \subseteq \mathbb{R}$ be open, let $C \ge 0$, and let $H_0(p, x)$, with $p \in (\mathbb{R}^d)^*$ and $x \in \mathbb{R}^d$, satisfy for all $p, q, x, y$
$$
\lvert H_0(p, x) - H_0(q, x) \rvert \le C\,\|p - q\|, \qquad \lvert H_0(p, x) - H_0(p, y) \rvert \le C\,\|x - y\|\,(1 + \|p\|).
$$
Let $u, v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be continuous on $I \times \mathbb{R}^d$, with $u$ a [[Viscosity-Subsolution]] and $v$ a [[Viscosity-Supersolution]] of $\partial_t u + H_0(D_x u, x) = 0$ on $I \times \mathbb{R}^d$. Then $w = u - v$ is a viscosity subsolution on $I \times \mathbb{R}^d$ of
$$
\partial_t w - C\,\|D_x w\| = 0,
$$
that is, of the equation with Hamiltonian $(t, x, p) \mapsto -C\|p\|$: whenever a $C^1$ function $\varphi$ is such that $w - \varphi$ has a local maximum at $(t_0, x_0)$ with $t_0 \in I$, then $\partial_t \varphi(t_0, x_0) - C\,\|D_x \varphi(t_0, x_0)\| \le 0$.

## Why it matters

It reduces the comparison of two solutions of a general Lipschitz equation to the one-dimensional front-propagation equation, whose solutions can be controlled by explicit barriers ([[Front-Propagation-Cone-Bound]]), and thereby gives [[Finite-Speed-Of-Propagation]].

## Proof idea

The proof doubles the variables on a compact ball around the test point $(t_0, x_0)$, which is why continuity of $u$ and $v$ on $I \times \mathbb{R}^d$ suffices. One maximizes $u(z) - v(z') - \varphi(z) - \text{(quadratic penalisation in } z - z')$, with an additional small term making the maximum strict, obtaining maximizers $(p_m, q_m)$ with both coordinates converging to the test point. The sub- and supersolution tests at $p_m$ and $q_m$ for the penalised test functions, subtracted, together with the two Lipschitz conditions on $H_0$ (the first controls the difference of the momenta, bounded using the gradient of $\varphi$ and the penalisation; the second controls the difference in $x$), give $\partial_t \varphi - C\|D_x \varphi\| \le o(1)$, and one passes to the limit.

## Fidelity

1. Tran (2021), Lemma 1.40 (the difference of a sub- and a supersolution), label `lem: finite speed 1`, `chapter1-HJ.tex`, lines 1963–1971, proof lines 1973–2002.
2. Differences from the book:
   - The book's lemma is stated for $\mathbb{R}^n \times (0, \infty)$ and for sub- and supersolutions of the Cauchy problem; the Lean works on any open time set $I$, which includes $(0, \infty)$ and finite intervals, with only continuity of $u$ and $v$ on $I \times \mathbb{R}^d$ assumed. The book's proof takes a test function with a global strict maximum tending to $-\infty$ at infinity; the Lean's definition of viscosity subsolution uses local maxima for globally $C^1$ test functions, and the doubling of variables is done on a compact ball (the Lean docstring states this).
   - The book's constant is $C > 0$; the Lean allows $C \ge 0$.
   - The conclusion equation is $w_t - C|Dw| = 0$ in the book and the Lean's Hamiltonian is $-C\|p\|$ with $p$ the spatial derivative; the same.
3. Vacuity check: the hypotheses are satisfiable, for example $H_0 = 0$, $u = v = 0$, any $C \ge 0$; then $w = 0$ and the conclusion holds. The conclusion's Hamiltonian involves the norm of a continuous linear functional, no division. All derivatives are of $C^1$ test functions and genuine; no integral, infimum or supremum occurs.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 1.40.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.FiniteSpeedLemmas`

**Lean:** `PDEBase.HamiltonJacobi.viscositySubsolution_sub_of_sub_sup`, in `PDEBase.HamiltonJacobi.FiniteSpeedLemmas`

```lean
PDEBase.HamiltonJacobi.viscositySubsolution_sub_of_sub_sup {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
  {C : ℝ} (hC : 0 ≤ C) {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hHp :
    ∀ (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
  (hHx :
    ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
  {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
  (hv_cont : ContinuousOn v (I ×ˢ Set.univ))
  (hu_sub : PDEBase.HamiltonJacobi.IsViscositySubsolution I (fun x x_1 p => H₀ p x_1) u)
  (hv_sup : PDEBase.HamiltonJacobi.IsViscositySupersolution I (fun x x_1 p => H₀ p x_1) v) :
  PDEBase.HamiltonJacobi.IsViscositySubsolution I (fun x x_1 p => -C * ‖p‖) fun z => u z - v z
```

**Proof record:** [[Viscosity-Subsolution-Difference.proof]]

## Lean dependencies

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
