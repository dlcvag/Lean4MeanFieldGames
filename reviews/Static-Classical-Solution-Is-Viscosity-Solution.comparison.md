# Audit comparison: `Static-Classical-Solution-Is-Viscosity-Solution`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Definition 1.9 (`chapter1-HJ.tex`, lines 468–486) and Proposition 1.10(c) (lines 497–498; converse of Exercise 1.4(b), lines 570–574):

Let $\Omega \subset \mathbb{R}^n$ be open, $F : \Omega \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ (continuous in the book's standing setting, though continuity is not needed here), and $u \in C^1(\Omega, \mathbb{R})$. Since $u$ is differentiable at every $x \in \Omega$, Proposition 1.10(c) gives $D^+ u(x) = D^- u(x) = \{\nabla u(x)\}$. Hence:
1. If $F(x, u(x), \nabla u(x)) \le 0$ for all $x \in \Omega$, then $u$ is a viscosity subsolution on $\Omega$.
2. If $F(x, u(x), \nabla u(x)) \ge 0$ for all $x \in \Omega$, then $u$ is a viscosity supersolution on $\Omega$.
3. If $F(x, u(x), \nabla u(x)) = 0$ for all $x \in \Omega$, then $u$ is a viscosity solution on $\Omega$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscosity` declares all three theorems (`isStaticViscositySubsolution_of_contDiffOn`, `isStaticViscositySupersolution_of_contDiffOn`, `isStaticViscositySolution_of_contDiffOn`) with the exact signatures in the note. Dropping continuity of $F$ strictly generalizes the result.
- **Constants and witnesses:** None in the conclusions.
- **Vacuity and junk values:** Satisfiable by $\Omega = \mathbb{R}^n$, $u(x) = \|x\|^2 / 2$, $F(x, r, p) = \|p\|^2 - \|x\|^2$. `gradient u x` is genuine for every $x \in \Omega$ because `hΩ : IsOpen Ω` and `hu : ContDiffOn ℝ 1 u Ω` imply `DifferentiableAt ℝ u x`. No integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Classical-Solution-Is-Viscosity-Solution`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Definition 1.9 / Proposition 1.10(c). |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}` | source | Domain $\Omega \subseteq \mathbb{R}^n$ of the static PDE. |
| `(hΩ : IsOpen Ω)` | source | Openness of $\Omega$ in Tran Definition 1.9 (line 472); ensures `ContDiffOn ℝ 1 u Ω` yields `DifferentiableAt ℝ u x` for $x \in \Omega$. |
| `{F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}` | source | PDE operator $F(x, r, p)$ (continuity dropped, which is weaker). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Classical solution $u$ (totalized on $\mathbb{R}^n$). |
| `(hu : ContDiffOn ℝ 1 u Ω)` | source | Classical $C^1(\Omega)$ regularity of $u$. |
| `(hpde : ∀ x ∈ Ω, F x (u x) (gradient u x) ≤ 0)` (resp. `0 ≤ ...`, `... = 0`) | source | Classical PDE inequality / equation on $\Omega$. |
