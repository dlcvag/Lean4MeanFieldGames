---
type: "theorem"
title: "Stability of viscosity solutions under locally uniform convergence"
summary: "Locally uniform limits of viscosity sub-, super- and solutions of equations with locally uniformly converging continuous Hamiltonians are again viscosity sub-, super- and solutions."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isViscositySubsolution_of_tendstoLocallyUniformly", "PDEBase.HamiltonJacobi.isViscositySupersolution_of_tendstoLocallyUniformly", "PDEBase.HamiltonJacobi.isViscositySolution_of_tendstoLocallyUniformly"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityStability"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $I \subseteq \mathbb{R}$ be open. Let $H : \mathbb{R} \times \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$, written $H(t, x, p)$, be continuous on the whole of $\mathbb{R} \times \mathbb{R}^d \times (\mathbb{R}^d)^*$, and let $H_k$ ($k \in \mathbb{N}$) be functions of the same arguments (not assumed continuous) such that $H_k \to H$ locally uniformly on $\mathbb{R} \times \mathbb{R}^d \times (\mathbb{R}^d)^*$, that is, uniformly on a neighbourhood of every point. Let $u_k : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be continuous on $I \times \mathbb{R}^d$ and converge locally uniformly on $I \times \mathbb{R}^d$ to a function $u$. All viscosity notions are on $I \times \mathbb{R}^d$ for the equation $\partial_t u + H(t, x, D_x u) = 0$ (see [[Viscosity-Subsolution]], [[Viscosity-Supersolution]], [[Viscosity-Solution]]).

1. If every $u_k$ is a viscosity subsolution for $H_k$ on $I \times \mathbb{R}^d$, then $u$ is a viscosity subsolution for $H$ on $I \times \mathbb{R}^d$.
2. If every $u_k$ is a viscosity supersolution for $H_k$ on $I \times \mathbb{R}^d$, then $u$ is a viscosity supersolution for $H$ on $I \times \mathbb{R}^d$.
3. If every $u_k$ is a viscosity solution for $H_k$ on $I \times \mathbb{R}^d$, then $u$ is a viscosity solution for $H$ on $I \times \mathbb{R}^d$.

No regularity of $u$ beyond the stated convergence is assumed, and no initial condition appears.

## Why it matters

Stability is what makes viscosity solutions compatible with compactness arguments: limits of solutions, whether from the vanishing viscosity method, from Perron's method, or from approximation of the Hamiltonian, remain solutions. It is the interior part of Tran's Theorem 1.17 and is used for [[Vanishing-Viscosity-Limit]].

## Proof idea

Given a $C^1$ test function $\varphi$ for which $u - \varphi$ has a local maximum at $(t_0, x_0)$ with $t_0 \in I$, one adds $(t - t_0)^2 + \|x - x_0\|^2$ to $\varphi$, which leaves the derivative at the point unchanged and makes the maximum strict. [[Strict-Extrema-Stability-Space-Time]] gives a subsequence of local maxima of $u_{\sigma(m)} - \varphi$ at points $z_m \to (t_0, x_0)$ in $I \times \mathbb{R}^d$. The subsolution inequality for $H_{\sigma(m)}$ at $z_m$ is passed to the limit using the continuity of the derivative of the test function, the locally uniform convergence of $H_k$ and the continuity of $H$. Supersolutions follow by applying the subsolution result to $-u_k$ with the Hamiltonian $(t, x, p) \mapsto -H(t, x, -p)$, and solutions by combining the two.

## Fidelity

1. Tran (2021), Theorem 1.17 (stability of viscosity solutions of the Cauchy problem), `chapter1-HJ.tex`, lines 772–789, proof lines 791–807.
2. Differences from the book:
   - The book's Hamiltonians are autonomous, $H_k(x, p)$, with $H_k \to H$ locally uniformly in $\mathbb{R}^n \times \mathbb{R}^n$; the Lean allows dependence on $t$ and works on an arbitrary open time set $I$ instead of $(0, \infty)$. The special case is $I = (0, \infty)$ and $H_k(t, x, p) = H_k(x, p)$.
   - The book includes initial data: $u_k(\cdot, 0) = u_{0,k}$, $u_{0,k} \to u_0$ locally uniformly, convergence on $\mathbb{R}^n \times [0, \infty)$, and the conclusion that $u$ attains $u_0$. The Lean states the interior equation only, with convergence on $I \times \mathbb{R}^d$. The initial condition of the limit is a one-line consequence of convergence at time $0$ and is not part of the library's notion of viscosity solution.
   - The book bundles continuity into viscosity solutions; the Lean assumes continuity of $u_k$ on $I \times \mathbb{R}^d$ separately and obtains that of $u$ from the convergence.
   - The book does not say that $H$ is continuous, but its Hamiltonians are continuous throughout; the Lean assumes it explicitly. The Lean requires $H$ continuous on all of $\mathbb{R} \times \mathbb{R}^d \times (\mathbb{R}^d)^*$ and $H_k \to H$ locally uniformly there, not merely over $I$; this is slightly stronger than what the proof uses.
   - The book tests with $C^1$ functions on the open set; the Lean tests with globally $C^1$ functions, equivalent by [[Viscosity-Smooth-Test-Equivalence]] when the data are continuous.
   - The book proves the subsolution case and says the supersolution case is similar; the Lean proves all three.
3. Vacuity check: the hypotheses are satisfiable, for example $H_k = H = 0$ and $u_k = u = 0$. The only junk values that could enter are those of `fderiv` in the definition of viscosity solution, and these are always genuine derivatives because test functions are $C^1$ on the whole space. No integral, infimum, supremum or division occurs.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.17 (the label clash of row 6 concerns Theorems 1.36 and 1.38).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityStability`

**Lean:** `PDEBase.HamiltonJacobi.isViscositySubsolution_of_tendstoLocallyUniformly`, in `PDEBase.HamiltonJacobi.ViscosityStability`

```lean
PDEBase.HamiltonJacobi.isViscositySubsolution_of_tendstoLocallyUniformly {d : ℕ} {I : Set ℝ}
  (hI : IsOpen I) {Hk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hH_cont : Continuous fun q => H q.1 q.2.1 q.2.2)
  (hH_tend :
    TendstoLocallyUniformly (fun k q => Hk k q.1 q.2.1 q.2.2) (fun q => H q.1 q.2.1 q.2.2)
      Filter.atTop)
  (hu_cont : ∀ (k : ℕ), ContinuousOn (uk k) (I ×ˢ Set.univ))
  (hu_tend : TendstoLocallyUniformlyOn uk u Filter.atTop (I ×ˢ Set.univ))
  (hsub : ∀ (k : ℕ), PDEBase.HamiltonJacobi.IsViscositySubsolution I (Hk k) (uk k)) :
  PDEBase.HamiltonJacobi.IsViscositySubsolution I H u
```

**Proof record:** [[Viscosity-Solution-Stability.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
