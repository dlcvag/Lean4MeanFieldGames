# Audit comparison: `Eikonal-1D-Example`

Rechecked on 6 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Example 1.4 (`chapter1-HJ.tex`, lines 205–225), Exercise 1(a) (`Exercise 1.1`, lines 348–357), and Remark 2.35 (`chapter2-HJ.tex`, lines 1280–1288):

Consider the 1D eikonal boundary value problem
$$
|u'(x)| = 1 \quad \text{in } (-1, 1), \qquad u(-1) = u(1) = 0.
$$
1. There is no classical ($C^1$) solution (indeed, no continuous function on $[-1, 1]$ differentiable on $(-1, 1)$ satisfying $|u'(x)| = 1$ on $(-1, 1)$ and $u(-1) = u(1) = 0$, by Rolle's theorem).
2. $u(x) = 1 - |x|$ is a viscosity solution of $|u'| - 1 = 0$ on $(-1, 1)$.
3. Companion example: $u(x) = |x| - 1$ is a viscosity subsolution of $|u'| - 1 = 0$ on $(-1, 1)$, but not a viscosity supersolution (since $0 \in D^- u(0)$ gives $|0| - 1 = -1 < 0$).

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalExamples` declares all four theorems (`not_exists_classical_eikonal_1d`, `one_sub_abs_isStaticViscositySolution_eikonal_1d`, `abs_sub_one_isStaticViscositySubsolution_eikonal_1d`, `abs_sub_one_not_isStaticViscositySupersolution_eikonal_1d`) with the exact signatures described in the note. Part 1 strictly strengthens Tran Exercise 1.1(a) by dropping continuity of $u'$. The note transparently documents that parts 3–4 are the formalization's own companion examples and that the docstring in Lean has a filename slip (`chapter1-HJ.tex` instead of `chapter2-HJ.tex` for lines 1280–1288).
- **Constants and witnesses:** None in the conclusions (concrete functions on `(-1, 1)`).
- **Vacuity and junk values:** In part 1 (a nonexistence statement), every subset of hypotheses excluding `hu_eq` is satisfiable (e.g., $u(x) = 1 - x^2$), and `deriv u x` is genuine on `(-1, 1)` by `_hu_diff` (and `|deriv u x| = 1` rules out the `0` junk value anyway). Parts 2–4 evaluate `IsStaticViscositySolution`/`Subsolution`/`Supersolution` on concrete functions without junk values.
- **Mechanical warnings:** None reported for `Eikonal-1D-Example`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(u : ℝ → ℝ)` (in `not_exists_classical_eikonal_1d`) | source | Candidate classical solution $u$ of the 1D eikonal problem in Tran Example 1.4 / Exercise 1.1(a). |
| `(hu_cont : ContinuousOn u (Set.Icc (-1) 1))` (in `not_exists_classical_eikonal_1d`) | source | Continuity of $u$ on $[-1, 1]$ (weaker than $C^1([-1, 1])$ in Tran Exercise 1.1(a)). |
| `(_hu_diff : ∀ x ∈ Set.Ioo (-1) 1, DifferentiableAt ℝ u x)` (in `not_exists_classical_eikonal_1d`) | source | Differentiability of $u$ on $(-1, 1)$ (weaker than $C^1$ in Tran Exercise 1.1(a)). |
| `(hu_neg1 : u (-1) = 0)` (in `not_exists_classical_eikonal_1d`) | source | Left boundary condition $u(-1) = 0$ (line 209 / 353). |
| `(hu_1 : u 1 = 0)` (in `not_exists_classical_eikonal_1d`) | source | Right boundary condition $u(1) = 0$ (line 209 / 353). |
| `(hu_eq : ∀ x ∈ Set.Ioo (-1) 1, abs (deriv u x) = 1)` (in `not_exists_classical_eikonal_1d`) | source | Eikonal equation $\text{abs}(u'(x)) = 1$ in $(-1, 1)$ (line 208 / 352). |
| (no binders in parts 2–4) | source | Concrete statements for $1 - \text{abs}(x_0)$ and $\text{abs}(x_0) - 1$ on $(-1, 1) \subset \mathbb{R}^1$. |
