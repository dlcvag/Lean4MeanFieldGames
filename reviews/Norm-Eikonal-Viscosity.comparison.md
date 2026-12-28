# Audit comparison: `Norm-Eikonal-Viscosity`

Rechecked on 6 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Exercise 6 of Chapter 1 (`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–584):

Let $u(x) = |x|$ on $B_1(0) \subset \mathbb{R}^n$ (standing $n \ge 1$). Show that $u$ is not a viscosity solution of $|Du| = 1$ (i.e., $|Du| - 1 = 0$) in $B_1(0)$. Companion properties: $|x|$ is a viscosity subsolution on $\mathbb{R}^n$ but fails to be a supersolution at $0$ (since $0 \in D^- u(0)$ gives $|0| - 1 = -1 < 0$), whereas $-|x|$ is a viscosity solution in $B_1(0)$ for $n > 0$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalExamples` declares all four theorems (`norm_isStaticViscositySubsolution_eikonal`, `norm_not_isStaticViscositySupersolution_eikonal`, `norm_not_isStaticViscositySolution_eikonal`, `neg_norm_isStaticViscositySolution_eikonal`) with the exact signatures in the note. Parts 1–3 hold for all `n : ℕ`, while part 4 requires `hn : 0 < n` (essential because at `n = 0`, `D⁻(-‖·‖)(0) = {0}` violates `0 ≤ ‖0‖ - 1`).
- **Constants and witnesses:** None in the conclusions.
- **Vacuity and junk values:** Concrete functions `fun x => ‖x‖` and `fun x => -‖x‖` tested on `Set.univ` and `Metric.ball 0 1`. No unguarded derivatives, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Norm-Eikonal-Viscosity`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Exercise 1.5. |
| `(hn : 0 < n)` (in `neg_norm_isStaticViscositySolution_eikonal`) | standing | Positive dimension $n \ge 1$ (standing in Tran's $\mathbb{R}^n$, and required so `D⁻(-‖·‖)(0) = ∅`). |
