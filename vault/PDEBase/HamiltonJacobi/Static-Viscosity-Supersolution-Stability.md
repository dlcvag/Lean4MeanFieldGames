---
type: "theorem"
title: "Stability of static viscosity supersolutions under locally uniform limits"
summary: "A locally uniform limit of continuous supersolutions of F + e_k = 0, with constants e_k tending to 0 and F continuous, is a supersolution of F = 0."
tags: ["pde", "hamilton-jacobi", "homogenization", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CellProblemExistence"
sources: []
authored_by: ["claude"]
---

## Statement

Let $\Omega \subseteq \mathbb{R}^n$ be open and $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ continuous on $\Omega \times \mathbb{R} \times \mathbb{R}^n$. Let $u_k : \mathbb{R}^n \to \mathbb{R}$, $k \in \mathbb{N}$, be continuous and converge locally uniformly on $\mathbb{R}^n$ to $v$, and let $e_k \in \mathbb{R}$ with $e_k \to 0$. If each $u_k$ is a [[Static-Viscosity-Supersolution]] on $\Omega$ of $F(x, u, Du) + e_k = 0$, then $v$ is a [[Static-Viscosity-Supersolution]] on $\Omega$ of $F(x, u, Du) = 0$.

## Why it matters

It is the supersolution half of stability for the static equation, used in the existence proof of the cell problem to pass to the limit as the discount tends to $0$ ([[Cell-Problem-Existence]]). The subsolution half is the library's `isStaticViscositySubsolution_of_tendstoLocallyUniformly`; the time-dependent analogue is [[Viscosity-Solution-Stability]].

## Proof idea

By reflection: $-u_k$ is a subsolution of the reflected equation $-F(x, -r, -q) - e_k = 0$, since the subdifferentials of $u_k$ are the negatives of the superdifferentials of $-u_k$ ([[Static-Viscosity-Reflection]]). The subsolution theorem gives that $-v$ is a subsolution of the reflected limit equation, and reflecting back gives the claim.

## Fidelity

1. **Project lemma: no printed source.** Tran (2021) prints no theorem on the stability of static viscosity supersolutions. The proof of Theorem 4.3, `chapter-periodic.tex`, line 321, says only "by stability results" when it passes from the discounted equations to the cell problem. The stability theorem the book does print is Theorem 1.17 (`chapter1-HJ.tex`, lines 772–789), for viscosity solutions of the Cauchy problem $u_t + H(x, Du) = 0$ on $\mathbb{R}^n \times (0, \infty)$: it takes Hamiltonians $H_k \to H$ locally uniformly on $\mathbb{R}^n \times \mathbb{R}^n$, initial data $u_{0,k} \to u_0$ and solutions $u_k \to u$ locally uniformly, and concludes that $u$ solves the limit problem. This note is the static, supersolution-only analogue that the cited step needs, and it is not that theorem. Its proof is the reflection argument above, or equivalently the test-function argument of Theorem 1.17 at interior minima.
2. **Relation to Theorem 1.17.** The equations change with $k$ there too, through $H_k \to H$. The equation $F + e_k = 0$ with constants $e_k \to 0$ is the special case $F_k = F + e_k$, which converges to $F$ uniformly; this note does not generalize the book's theorem in that respect. It differs from it in being static, in allowing $F$ to depend on the value $u$, in treating supersolutions alone, and in the differential form of the definition ([[Static-Viscosity-Supersolution]]).
3. **Restriction: stronger hypotheses than needed.** A local statement on $\Omega$ would only need each $u_k$ continuous on $\Omega$, convergence locally uniform on $\Omega$, and $F_k \to F$ locally uniformly. The Lean asks more: each $u_k$ continuous on all of $\mathbb{R}^n$ (`hu_cont`), convergence locally uniform on all of $\mathbb{R}^n$ (`htend`), and errors that are constants rather than functions of $(x, r, q)$. This is a restricted case, and the note proves less than the general local stability theorem. It suffices for its use: [[Cell-Problem-Existence]] applies it with $\Omega = \mathbb{R}^n$ to the $\mathbb{Z}^n$-periodic lifts $w^{\lambda_j}$, which are Lipschitz, hence continuous everywhere, and converge uniformly on all of $\mathbb{R}^n$ (uniform convergence on the torus), and the discounted equations differ from the cell equation by $\lambda_j w^{\lambda_j} + \lambda_j v^{\lambda_j}(0) + c$, which is bounded by a constant tending to $0$. $F$ itself need only be continuous on $\Omega \times \mathbb{R} \times \mathbb{R}^n$.
4. Vacuity check: satisfiable ($u_k = v = 0$, $F(x, r, q) = r$, $e_k = 0$, $\Omega = \mathbb{R}^n$). The differentials are sets, empty where nothing touches, so neither hypothesis nor conclusion uses a junk value. No integral, infimum, supremum or division appears.
5. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblemExistence`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly`, in `PDEBase.HamiltonJacobi.CellProblemExistence`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly {n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  (hF_cont : ContinuousOn (fun q => F q.1 q.2.1 q.2.2) (Ω ×ˢ Set.univ ×ˢ Set.univ))
  {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ} {err : ℕ → ℝ}
  (hu_cont : ∀ (k : ℕ), Continuous (u k)) (htend : TendstoLocallyUniformly u v Filter.atTop)
  (herr : Filter.Tendsto err Filter.atTop (nhds 0))
  (hsup :
    ∀ (k : ℕ),
      PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Ω (fun x r p => F x r p + err k)
        (u k)) :
  PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Ω F v
```

**Proof record:** [[Static-Viscosity-Supersolution-Stability.proof]]

## Lean dependencies

- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
