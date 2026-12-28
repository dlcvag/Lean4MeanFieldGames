# Audit comparison: `Static-Viscosity-Reflection`

Rechecked on 6 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Exercise 7 of Chapter 1 (`chapter1-HJ.tex`, lines 587–598):

Let $\Omega \subset \mathbb{R}^n$ be a bounded domain, $F : \Omega \times \mathbb{R}^n \to \mathbb{R}$ continuous, and $u \in C(\Omega)$ a viscosity solution of $F(y, Du(y)) = 0$ in $\Omega$. Then $\tilde u = -u$ is a viscosity solution of $\tilde F(y, D\tilde u(y)) = 0$ in $\Omega$, where $\tilde F(y, p) = -F(y, -p)$. More generally, for any $\Omega \subseteq \mathbb{R}^n$, any $F(x, r, p)$, and any $u : \mathbb{R}^n \to \mathbb{R}$, setting $\tilde F(x, r, p) = -F(x, -r, -p)$ swaps subsolutions and supersolutions via $D^+(-u)(x) = -D^- u(x)$ and $D^-(-u)(x) = -D^+ u(x)$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalExamples` declares all three equivalences (`isStaticViscositySubsolution_neg_iff`, `isStaticViscositySupersolution_neg_iff`, `isStaticViscositySolution_neg_iff`) with the exact signatures in the note. Dropping boundedness/openness of $\Omega$ and continuity of $F, u$, allowing $r$-dependence via `-F x (-r) (-p)`, and upgrading the implication to an equivalence all strictly strengthen Tran Exercise 7.
- **Constants and witnesses:** None (pure logical equivalences).
- **Vacuity and junk values:** Each equivalence holds unconditionally for all data and is non-trivially satisfiable (e.g., $F(x, r, p) = r$, $u = 0$). No unguarded derivatives, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Reflection`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Exercise 7. |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}` | source | Domain $\Omega \subseteq \mathbb{R}^n$ (boundedness and openness dropped, strictly generalizing Tran Exercise 7). |
| `{F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Equation operator $F(x, r, p)$ (generalizing $F(y, p)$ to include $r$-dependence, matching Tran Definition 1.9). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Candidate function $u$ (continuity dropped, strictly generalizing Tran Exercise 7). |
