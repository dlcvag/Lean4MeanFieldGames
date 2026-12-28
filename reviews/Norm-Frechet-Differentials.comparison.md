# Audit comparison: `Norm-Frechet-Differentials`

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Exercise 6 of Chapter 1 (`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–580):

For $u(x) = |x|$ on $B_1(0) \subset \mathbb{R}^n$ (standing $n \ge 1$; since Fréchet differentials are local, the same holds on all of $\mathbb{R}^n$), compute $D^\pm u(x)$:
1. $D^- u(0) = \overline{B}_1(0)$.
2. $D^+ u(0) = \emptyset$ (for $n > 0$).
3. For $x \neq 0$, $D^+ u(x) = D^- u(x) = \{ x / |x| \}$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalExamples` declares all three theorems (`frechetSubdiff_norm_zero`, `frechetSuperdiff_norm_zero`, `frechetDifferentials_norm_of_ne_zero`) with the exact signatures in the note. Computing on all of $\mathbb{R}^n$ agrees with $B_1(0)$ since Fréchet differentials are local.
- **Constants and witnesses:** Exact set equalities, no existential witnesses.
- **Vacuity and junk values:** Concrete set equalities for `fun x => ‖x‖`. `hx : x ≠ 0` ensures `‖x‖ ≠ 0`, so `‖x‖⁻¹ • x` has no division-by-zero junk value. `hn : 0 < n` in `frechetSuperdiff_norm_zero` is essential because at `n = 0` the superdifferential at `0` is `{0}`, not `∅`.
- **Mechanical warnings:** None reported for `Norm-Frechet-Differentials`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Exercise 1.5. |
| `(hn : 0 < n)` (in `frechetSuperdiff_norm_zero`) | standing | Positive dimension $n \ge 1$ (standing in Tran's $\mathbb{R}^n$, and required so $D^+ u(0) = \emptyset$). |
| `{x : EuclideanSpace ℝ (Fin n)}` (in `frechetDifferentials_norm_of_ne_zero`) | source | Point $x \in \mathbb{R}^n$ where the differentials are computed. |
| `(hx : x ≠ 0)` (in `frechetDifferentials_norm_of_ne_zero`) | source | Nonzero point condition separating $x \neq 0$ from $x = 0$ and guarding `‖x‖⁻¹`. |
