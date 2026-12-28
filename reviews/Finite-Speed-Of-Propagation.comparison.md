# Audit comparison: `Finite-Speed-Of-Propagation`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.39 (`thm: finite speed of propagation`, `chapter1-HJ.tex`, lines 1935–1959):

Consider the autonomous Cauchy PDE
$$
u_t(x, t) + H(x, Du(x, t)) = 0 \qquad \text{in } \mathbb{R}^n \times (0, \infty).
$$
Assume `\eqref{con:H-Lip}`: there exists $C > 0$ such that for all $x, y, p, q \in \mathbb{R}^n$,
$$
|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|, \qquad |H(x, p) - H(x, q)| \le C|p - q|.
$$
Let $u, v$ be a viscosity subsolution and a viscosity supersolution of the PDE (in Tran's standing $\mathrm{BUC}$ regularity class for doubling-of-variables comparison). Assume $R > 0$ and $u(x, 0) \le v(x, 0)$ for all $x \in B(0, R)$. Then
$$
u(x, t) \le v(x, t) \qquad \text{for all } t \in [0, R/C] \text{ and } x \in B(0, R - Ct).
$$

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.FiniteSpeed` declares `finite_speed_of_propagation` with the exact signature in the note. Requiring `IsViscositySubsolution` / `IsViscositySupersolution` only on `(0, R/C)` and boundedness/uniform continuity only on `[0, R/C] × ℝ^d` is strictly weaker (better) than requiring them on all of `(0, ∞)`.
- **Constants and witnesses:** No existential witnesses in the conclusion; the cone speed `C` and initial radius `R` match Tran Theorem 1.39 exactly.
- **Vacuity and junk values:** Satisfiable by $H_0 = 0$ (or $H_0(p, x) = \|p\|$, $C = 1$), $u = v = 0$, for any $C, R > 0$. The division `R / C` is guarded by `hC : 0 < C`, so no division-by-zero junk value can occur. No unguarded derivatives, integrals, suprema, or infima appear.
- **Mechanical warnings:** None reported for `Finite-Speed-Of-Propagation`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.39. |
| `{C : ℝ}` | source | Lipschitz constant / propagation speed $C$ in `\eqref{con:H-Lip}`. |
| `{R : ℝ}` | source | Initial ball radius $R$ in Tran Theorem 1.39. |
| `(hC : 0 < C)` | source | Stated $C > 0$ in `\eqref{con:H-Lip}` (line 1942); also guards division `R / C`. |
| `(hR : 0 < R)` | source | Stated $R > 0$ in Tran Theorem 1.39 (line 1954). |
| `{H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ (written $H_0(p, x)$ with dual-gradient convention of `Viscosity.lean`). |
| `(hHp : ∀ p q x, abs (H₀ p x - H₀ q x) ≤ C * ‖p - q‖)` | source | Second inequality of `\eqref{con:H-Lip}` (line 1946). |
| `(hHx : ∀ p x y, abs (H₀ p x - H₀ p y) ≤ C * ‖x - y‖ * (1 + ‖p‖))` | source | First inequality of `\eqref{con:H-Lip}` (line 1945). |
| `{u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Subsolution $u$ and supersolution $v$ in Tran Theorem 1.39. |
| `(hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))` | standing | Boundedness of $u$ on $[0, R/C] \times \mathbb{R}^d$ (Tran's standing $\mathrm{BUC}$ class for doubling of variables). |
| `(hu_uc : UniformContinuousOn u (Set.Icc 0 (R / C) ×ˢ Set.univ))` | standing | Uniform continuity of $u$ on $[0, R/C] \times \mathbb{R}^d$ (Tran's standing $\mathrm{BUC}$ class). |
| `(hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))` | standing | Boundedness of $v$ on $[0, R/C] \times \mathbb{R}^d$ (Tran's standing $\mathrm{BUC}$ class). |
| `(hv_uc : UniformContinuousOn v (Set.Icc 0 (R / C) ×ˢ Set.univ))` | standing | Uniform continuity of $v$ on $[0, R/C] \times \mathbb{R}^d$ (Tran's standing $\mathrm{BUC}$ class). |
| `(hu_sub : IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun _ x p => H₀ p x) u)` | source | $u$ is a viscosity subsolution of $u_t + H(x, Du) = 0$ (restricted to $(0, R/C)$). |
| `(hv_sup : IsViscositySupersolution (Set.Ioo 0 (R / C)) (fun _ x p => H₀ p x) v)` | source | $v$ is a viscosity supersolution of $v_t + H(x, Dv) = 0$ (restricted to $(0, R/C)$). |
| `(hinit : ∀ x ∈ Metric.ball 0 R, u (0, x) ≤ v (0, x))` | source | Initial ordering $u(x, 0) \le v(x, 0)$ for all $x \in B(0, R)$ (line 1954). |
