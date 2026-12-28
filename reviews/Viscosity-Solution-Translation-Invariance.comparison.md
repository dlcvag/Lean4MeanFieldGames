# Audit comparison: `Viscosity-Solution-Translation-Invariance`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.36, Step 2 of the proof (`chapter1-HJ.tex`, lines 1845–1854):

1. Time-translation invariance: For an autonomous Hamiltonian $H_0(p, x)$ and $s \ge 0$, if $u$ is a viscosity solution of $u_t + H_0(D_x u, x) = 0$ on $(0, T + s) \times \mathbb{R}^d$, then $(t, x) \mapsto u(t + s, x)$ is a viscosity solution on $(0, T) \times \mathbb{R}^d$.
2. Constant-shift invariance: For any time set $I \subseteq \mathbb{R}$, any Hamiltonian $H(t, x, p)$, and any constant $c \in \mathbb{R}$, if $u$ is a viscosity solution of $u_t + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$, then $u + c$ is also a viscosity solution on $I \times \mathbb{R}^d$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyLipschitz` declares both `isViscositySolution_timeShift` and `isViscositySolution_add_const` with the exact signatures in the note. Both hold without any continuity assumptions on $u$ or $H$.
- **Constants and witnesses:** None in the conclusions.
- **Vacuity and junk values:** Satisfiable by $u = 0$, $H_0 = 0$, $T = 1$, $s = 1$, $c = 1$. Inside `IsViscositySolution`, `fderiv` is evaluated only on globally `C¹` test functions. No integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Viscosity-Solution-Translation-Invariance`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.36 Step 2. |
| `{T : ℝ}` (in `timeShift`) | source | Finite time horizon $T$ of the interval $(0, T)$. |
| `{s : ℝ}` (in `timeShift`) | source | Forward time shift $s$ in Tran line 1846. |
| `(hs : 0 ≤ s)` (in `timeShift`) | source | Nonnegativity of the shift $s$ (weakening $s > 0$ in line 1846; ensures $t \in (0, T) \implies t + s \in (0, T + s)$). |
| `{I : Set ℝ}` (in `add_const`) | source | Time domain $I \subseteq \mathbb{R}$ (generalizing $(0, \infty)$). |
| `{H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}` (in `timeShift`) | source | Autonomous Hamiltonian $H(x, p)$ (dual-gradient convention of `Viscosity.lean`). |
| `{H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` (in `add_const`) | source | General time-dependent Hamiltonian $H(t, x, p)$ (generalizing autonomous $H$). |
| `{u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Viscosity solution $u$ in Tran Theorem 1.36 Step 2. |
| `(c : ℝ)` (in `add_const`) | source | Constant shift $c$ (e.g., $\pm \|u_0 - v_0\|_{L^\infty}$ in line 1853). |
| `(hu : IsViscositySolution ...)` | source | Viscosity solution hypothesis on $(0, T + s)$ (resp. $I$). |
