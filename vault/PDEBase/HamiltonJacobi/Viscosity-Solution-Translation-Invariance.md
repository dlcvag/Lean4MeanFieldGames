---
type: "theorem"
title: "Time-translation and constant-shift invariance of viscosity solutions"
summary: "A viscosity solution of an autonomous Hamilton–Jacobi equation stays one after a forward time shift, and any viscosity solution stays one after adding a constant."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isViscositySolution_timeShift", "PDEBase.HamiltonJacobi.isViscositySolution_add_const"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyLipschitz"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$.

1. (Time shift.) Let $H_0 : (\mathbb{R}^d)^* \times \mathbb{R}^d \to \mathbb{R}$, $(p, x) \mapsto H_0(p, x)$, be any function (the Hamiltonian does not depend on time), let $T \in \mathbb{R}$ and $s \ge 0$. If $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is a [[Viscosity-Solution]] of $\partial_t u + H_0(D_x u, x) = 0$ on $(0, T + s) \times \mathbb{R}^d$, then the shifted function $(t, x) \mapsto u(t + s, x)$ is a viscosity solution of the same equation on $(0, T) \times \mathbb{R}^d$.
2. (Constant shift.) Let $I \subseteq \mathbb{R}$ be any set, $H(t, x, p)$ any time-dependent Hamiltonian, and $c \in \mathbb{R}$. If $u$ is a viscosity solution of $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$, then so is $(t, x) \mapsto u(t, x) + c$.

No continuity of $u$ is assumed in either statement.

## Why it matters

These two elementary invariances are what the proof of the time-Lipschitz estimate for the Cauchy problem uses ([[Cauchy-Lipschitz-Estimates]]): a solution shifted in time and adjusted by a constant is again a solution, to which the comparison principle can be applied.

## Proof idea

For the time shift, if $\varphi$ is a $C^1$ test function for which $u(\cdot + s, \cdot) - \varphi$ has a local maximum at $(t_0, x_0)$ with $0 < t_0 < T$, then the back-shifted function $\varphi(\cdot - s, \cdot)$ is $C^1$, $u - \varphi(\cdot - s, \cdot)$ has a local maximum at $(t_0 + s, x_0)$, and $0 < t_0 + s < T + s$. The chain rule shows that the derivatives of $\varphi(\cdot - s, \cdot)$ at $(t_0 + s, x_0)$ equal those of $\varphi$ at $(t_0, x_0)$, and the Hamiltonian does not see the time, so the inequality transfers. The minimum case is the same. For the constant shift, $u + c - \varphi$ has a local extremum where $u - (\varphi - c)$ does, with the same derivatives for the $C^1$ function $\varphi - c$.

## Fidelity

1. Tran (2021), Theorem 1.36, Step 2 of the proof, `chapter1-HJ.tex`, lines 1845–1846 (time translation) and 1848–1854 (constant shift); neither is stated by the book as a separate result.
2. Differences from the book:
   - The book says only that $v(x, t) = u(x, s + t)$ "is still a solution" with initial datum $u(\cdot, s)$, because $H$ is independent of $t$; and uses the constant shift implicitly in the comparison. The Lean states them as separate lemmas about the interior equation, without initial data.
   - The time shift is stated for the open interval $(0, T + s)$ and gives the interval $(0, T)$: the shifted function is a solution on the shorter interval, as it must be (it is only known on times where $t + s < T + s$).
   - The constant shift holds for any time set $I$ and any Hamiltonian, more general than used.
   - There is no hypothesis on $T$: for $T \le 0$ the interval is empty and the statement is trivial.
3. Vacuity check: the hypotheses are satisfiable, for example $u = 0$ and $H_0 = 0$ on any interval. The statements involve the derivatives of $C^1$ test functions only, which are genuine Fréchet derivatives. No integral, infimum, supremum or division occurs.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these two steps; row 6 concerns the labels of the displays in Theorems 1.36 and 1.38, and row 26 the sign of the upper barrier in Step 1.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.isViscositySolution_timeShift`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`

```lean
PDEBase.HamiltonJacobi.isViscositySolution_timeShift {d : ℕ} {T s : ℝ} (hs : 0 ≤ s)
  {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 (T + s)) (fun x x_1 p => H₀ p x_1) u) :
  PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T) (fun x x_1 p => H₀ p x_1) fun p =>
    u (p.1 + s, p.2)
```

**Proof record:** [[Viscosity-Solution-Translation-Invariance.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
