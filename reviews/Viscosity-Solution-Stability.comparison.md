# Audit comparison: `Viscosity-Solution-Stability`

Rechecked on 4 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.17 (`Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789):

Assume $H_k \to H$ locally uniformly (in Tran: autonomous $H_k(x, p) \to H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ with $H$ continuous as a standing assumption; generalized here to $H_k(t, x, p) \to H(t, x, p)$), and $u_k \to u$ locally uniformly on $I \times \mathbb{R}^n$ (in Tran: $[0, \infty) \times \mathbb{R}^n$, with each $u_k$ continuous as a standing assumption of viscosity solutions). If each $u_k$ is a viscosity subsolution (resp. supersolution, solution) of $(u_k)_t + H_k(t, x, Du_k) = 0$ on $I \times \mathbb{R}^n$, then $u$ is a viscosity subsolution (resp. supersolution, solution) of $u_t + H(t, x, Du) = 0$ on $I \times \mathbb{R}^n$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityStability` declares all three theorems (`isViscositySubsolution_of_tendstoLocallyUniformly`, `isViscositySupersolution_of_tendstoLocallyUniformly`, `isViscositySolution_of_tendstoLocallyUniformly`) with the exact signatures in the note. Generalizing autonomous $H_k(x, p)$ on $(0, \infty)$ to time-dependent $H_k(t, x, p)$ on any open $I \subseteq \mathbb{R}$ matches the library's `IsViscositySolution` convention (`PDEBase.Spec.HamiltonJacobi.Viscosity`).
- **Constants and witnesses:** None in the conclusions.
- **Vacuity and junk values:** Satisfiable by $H_k = H = 0$, $u_k = u = 0$. Inside `IsViscositySubsolution`/`Supersolution`/`Solution`, `fderiv` is evaluated only on globally `C¹` test functions. No integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Viscosity-Solution-Stability`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.17. |
| `{I : Set ℝ}` | source | Time domain $I \subseteq \mathbb{R}$ (generalizing $(0, \infty)$ in line 784). |
| `(hI : IsOpen I)` | source | Openness of $I$ (matching $(0, \infty)$ in line 784). |
| `{Hk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Approximating Hamiltonians $H_k$ (generalized to $(t, x, p)$ with dual-gradient convention of `Viscosity.lean`). |
| `{H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Limit Hamiltonian $H$ (generalized to $(t, x, p)$). |
| `{uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Sequence of viscosity sub-/super-/solutions $u_k$ (line 781). |
| `{u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Limit function $u$ (line 778). |
| `(hH_cont : Continuous (fun q => H q.1 q.2.1 q.2.2))` | standing | Continuity of $H$ (standing assumption of Tran Chapter 1). |
| `(hH_tend : TendstoLocallyUniformly (fun k q => Hk k q.1 q.2.1 q.2.2) (fun q => H q.1 q.2.1 q.2.2) atTop)` | source | Locally uniform convergence $H_k \to H$ (line 776). |
| `(hu_cont : ∀ k, ContinuousOn (uk k) (I ×ˢ Set.univ))` | standing | Continuity of each $u_k$ on $I \times \mathbb{R}^d$ (standing in Tran's viscosity solution definition). |
| `(hu_tend : TendstoLocallyUniformlyOn uk u atTop (I ×ˢ Set.univ))` | source | Locally uniform convergence $u_k \to u$ on $I \times \mathbb{R}^d$ (line 778, weaker than $[0, \infty)$). |
| `(hsub : ∀ k, IsViscositySubsolution I (Hk k) (uk k))` (resp. `hsup`, `hsol`) | source | Each $u_k$ is a viscosity subsolution / supersolution / solution for $H_k$ on $I \times \mathbb{R}^d$ (line 781). |
