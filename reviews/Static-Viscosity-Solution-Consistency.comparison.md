# Audit comparison: `Static-Viscosity-Solution-Consistency`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Exercise 1.4(a)–(b) (`chapter1-HJ.tex`, lines 570–574), Definition 1.9 (lines 475–486), and Proposition 1.10(c) (lines 497–498):

Let $\Omega \subset \mathbb{R}^n$ (open in the book; any set suffices), $F : \Omega \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ (continuous in the book; continuity not needed), and $u : \mathbb{R}^n \to \mathbb{R}$. If $u$ is a viscosity subsolution (resp. supersolution, solution) of $F(x, u(x), Du(x)) = 0$ on $\Omega$ and is differentiable at $x \in \Omega$, then $F(x, u(x), \nabla u(x)) \le 0$ (resp. $\ge 0$, $= 0$).

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscosity` declares all three theorems (`staticViscositySubsolution_le_zero_of_differentiableAt`, `staticViscositySupersolution_nonneg_of_differentiableAt`, `staticViscositySolution_eq_zero_of_differentiableAt`) with the exact signatures in the note. Dropping openness of $\Omega$ and continuity of $u$ and $F$ strictly strengthens Tran Exercise 1.4.
- **Constants and witnesses:** None in the conclusions.
- **Vacuity and junk values:** Satisfiable by $u(x) = -\text{abs}(x)$ at $x \ne 0$ in $\mathbb{R}$ with $F(x, r, p) = p^2 - 1$. `gradient u x` is guaranteed to be genuine by `hd : DifferentiableAt ℝ u x`. No integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Solution-Consistency`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Exercise 1.4 / Definition 1.9. |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}` | source | Domain $\Omega \subseteq \mathbb{R}^n$ (openness dropped, strictly generalizing Tran). |
| `{F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}` | source | PDE operator $F(x, r, p)$ (continuity dropped, strictly generalizing Tran). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Candidate function $u$ (continuity dropped, strictly generalizing Tran). |
| `(hsub : IsStaticViscositySubsolution Ω F u)` (resp. `hsup`, `hsol`) | source | Viscosity subsolution / supersolution / solution hypothesis on $\Omega$. |
| `{x : EuclideanSpace ℝ (Fin n)}` | source | Point $x$ at which $u$ is differentiable. |
| `(hx : x ∈ Ω)` | source | Point $x \in \Omega$ in Tran Exercise 1.4. |
| `(hd : DifferentiableAt ℝ u x)` | source | Differentiability of $u$ at $x$ (also ensures `gradient u x` is genuine). |
