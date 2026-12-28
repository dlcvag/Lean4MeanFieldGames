---
type: "theorem"
title: "Fréchet differentials as touching by C¹ functions"
summary: "For f continuous on an open set Ω, a vector p lies in D⁺f(x) iff some C¹ function with gradient p at x touches f from above at x; likewise D⁻ and touching from below."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax", "PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax", "PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiff_isLocalMin", "PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin"]
challenge: "Challenges.PDEBase.HamiltonJacobi.FrechetTouching"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $\Omega \subseteq \mathbb{R}^n$ be open, let $f : \mathbb{R}^n \to \mathbb{R}$ be continuous on $\Omega$, let $x \in \Omega$ and $p \in \mathbb{R}^n$. Then the following four equivalences hold.
1. $p \in D^+f(x)$ ([[Frechet-Superdifferential]]) if and only if there is a function $\varphi : \mathbb{R}^n \to \mathbb{R}$ of class $C^1$ on all of $\mathbb{R}^n$ with $\nabla\varphi(x) = p$ such that $f - \varphi$ has a local maximum at $x$.
2. The same as 1, with $\varphi$ only required to be of class $C^1$ on $\Omega$ (as a function on $\mathbb{R}^n$ that is $C^1$ on the open set $\Omega$).
3. $p \in D^-f(x)$ ([[Frechet-Subdifferential]]) if and only if there is a globally $C^1$ function $\varphi$ with $\nabla\varphi(x) = p$ such that $f - \varphi$ has a local minimum at $x$.
4. The same as 3, with $\varphi$ only $C^1$ on $\Omega$.

The local extremum is in the sense of a neighbourhood of $x$ in $\mathbb{R}^n$. No normalization $\varphi(x) = f(x)$ is required.

## Why it matters

It is the bridge between the differential definition of viscosity solutions ([[Static-Viscosity-Subsolution]]) and the test-function definition: it shows that testing against $C^1$ functions touching from above or below is the same as testing against all elements of the one-sided differentials ([[Static-Viscosity-Test-Function-Equivalence]]).

## Proof idea

The direction from a touching function to the differential is direct: if $f - \varphi$ has a local maximum at $x$ and $\nabla\varphi(x) = p$, the first-order expansion of $\varphi$ gives the $\varepsilon$-inequality. For the converse, cut off the centred remainder $u_0(h) = f(x+h) - f(x) - \langle p, h \rangle$ with a smooth bump supported in $\Omega$, and set $\sigma(r) = \sup_{\lVert y \rVert \le r} \max(u_0(y), 0)/\lVert y \rVert$. This modulus is nondecreasing and tends to $0$. Then $\rho(r) = \int_r^{2r}\sigma(s)\,ds$ satisfies $\sigma(r) \le \rho(r)/r \le \sigma(2r)$ and is $C^1$ with $\rho(0) = \rho'(0) = 0$, and $\varphi(y) = f(x) + \langle p, y - x \rangle + \rho(\lVert y - x \rVert)$ is a globally $C^1$ touching function. The subdifferential case follows by applying the superdifferential case to $-f$.

## Fidelity

Tran (2021), Theorem 1.8, `chapter1-HJ.tex`, lines 403–407, proof lines 409–458. Differences:

- The book has $f \in C(\Omega)$ and $\varphi \in C^1(\Omega, \mathbb{R})$, with $D\varphi(x) = p$, and says "the same claim holds" for subdifferential and minimum. The Lean states both cases separately, and in both a $C^1(\Omega)$ form (items 2 and 4, the book's) and a stronger form with $\varphi$ globally $C^1$ (items 1 and 3). The global form is a stronger conclusion in the forward direction, and the converse is the same since global $C^1$ implies $C^1$ on $\Omega$. The book itself only says the proof extends $\varphi$ "smoothly to $\Omega$"; the global extension is done in the Lean.
- $f$ is a function on $\mathbb{R}^n$ continuous on $\Omega$, whereas the book has $f$ defined on $\Omega$. Only values near $x \in \Omega$ matter.
- The book proves only the direction from the differential to the touching function and calls the converse clear; the Lean proves both.
- The book's proof has two misprints recorded in `paper_registry/misprints/Tran2021.md`: row 22 (the function $f$ of the statement is written $u$ in the proof) and row 23 (the supremum defining $\sigma$ must exclude $y = x$, where the quotient is undefined; the Lean also takes the positive part, which handles the two cases of the book's proof at once). Neither changes the statement.
- The book's $\varphi$ satisfies $\varphi(x) = f(x)$; the statement does not ask for it and neither does the Lean.

Vacuity check: the hypotheses are satisfiable, for example $\Omega$ an open ball, $f \equiv 0$, $x \in \Omega$, $p = 0$, $\varphi \equiv 0$. The gradient $\nabla\varphi(x)$ is not a junk value, because in each case $\varphi$ is $C^1$ at $x$ (globally, or on the open set $\Omega \ni x$), so it is differentiable there. No integral or supremum occurs in the statement itself (the integral $\rho$ and the supremum $\sigma$ appear only in the proof, where $\sigma$ is finite because $p \in D^+f(x)$ and $f$ is continuous on a closed ball in $\Omega$, so the real supremum is genuine).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.FrechetTouching`

**Lean:** `PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`, in `PDEBase.HamiltonJacobi.FrechetTouching`

```lean
PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax {n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  (hf : ContinuousOn f Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
  (p : EuclideanSpace ℝ (Fin n)) :
  p ∈ AnalysisBase.Convex.frechetSuperdiff f x ↔
    ∃ φ, ContDiff ℝ 1 φ ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x
```

**Proof record:** [[Frechet-Differentials-Touching.proof]]

## Lean dependencies

- [[Frechet-Subdifferential]]
- [[Frechet-Superdifferential]]
<!-- generated:end -->
