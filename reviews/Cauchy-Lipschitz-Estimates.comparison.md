# Audit comparison: `Cauchy-Lipschitz-Estimates`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.36 (`priori estimate without Bernstein's method`, `chapter1-HJ.tex`, lines 1790–1871) and Exercise `exe:step3` (lines 1922–1924):

Consider the autonomous Cauchy problem
$$
\begin{cases}
u_t(x, t) + H(x, Du(x, t)) = 0 & \text{in } \mathbb{R}^n \times (0, \infty), \\
u(x, 0) = u_0(x) & \text{on } \mathbb{R}^n.
\end{cases}
$$
Assumptions in Tran Theorem 1.36:
- `\eqref{con:H-Lip}`: there is $C > 0$ (or $C \ge 0$) such that $|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|$ and $|H(x, p) - H(x, q)| \le C|p - q|$ for all $x, y, p, q \in \mathbb{R}^n$.
- `\eqref{con:H-coercive}`: $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ (in particular $H$ is continuous), and $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$.
- `\eqref{con:u-0-Perron}`: $u_0 \in C^1(\mathbb{R}^n)$ with $\|u_0\|_{C^1(\mathbb{R}^n)} < \infty$, which in Step 1 yields the barrier bounds $u_0(x) - C_0 t \le u(x, t) \le u_0(x) + C_0 t$ (note: Tran line 1836 has a misprint printing $u_0(x) - C_0 t$ on the right, recorded as row 26 of `paper_registry/misprints/Tran2021.md`).
- Standing comparison-principle regularity: $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ for all $T > 0$ (used in Step 2 to apply comparison to $u(x, t + s)$ and $u(x, t)$).

Conclusions in Tran Theorem 1.36 (Steps 1–3):
1. (Steps 1–2) $u$ is Lipschitz in time with constant $C_0$: $|u(x, t + s) - u(x, t)| \le C_0 s$ for all $t, s \ge 0$, $x \in \mathbb{R}^n$.
2. (Step 3 / Exercise `exe:step3`) From time-Lipschitz regularity and coercivity of $H$, $u$ is globally Lipschitz in space: there exists $L \ge 0$ such that $|u(x, t) - u(y, t)| \le L |x - y|$ for all $t \ge 0$, $x, y \in \mathbb{R}^n$.
3. (Combined) $u$ is Lipschitz in both time and space.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** All three declarations in `Challenges.PDEBase.HamiltonJacobi.CauchyLipschitz` (`cauchy_time_lipschitz_of_barriers`, `cauchy_space_lipschitz_of_time_lipschitz`, `cauchy_lipschitz_of_barriers_coercive`) match the note accurately. The note transparently documents that existence/uniqueness of the Perron solution is separated from these a priori estimates, that the Lean theorems take the barrier bounds directly (and weaker assumptions on $H_0$ in parts 1 and 2), and that the upper barrier corrects Tran's line 1836 misprint (row 26 of `paper_registry/misprints/Tran2021.md`).
- **Constants and witnesses:** In (1) and (3), the time-Lipschitz constant is explicitly `C₀` (matching Step 2 of Tran). In (2) and (3), the space-Lipschitz constant `L : NNReal` is quantified existentially after `H₀`, `C₀`, and `u`, uniform in `t ≥ 0`, `x`, and `y`. This matches Tran Theorem 1.36's conclusion ("there exists a constant $C > 0$..."), and the note explicitly notes the distinction between the formal quantifier order and the docstring's remark that `L` depends only on `C₀` and `H₀`.
- **Vacuity and junk values:** Satisfiable by $H_0(p, x) = \|p\|$, $C = 1$, $u_0 = 0$, $u = 0$, $C_0 = 0$. No unguarded derivatives, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Cauchy-Lipschitz-Estimates`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.36. |
| `{C : ℝ}` (in 1, 3) | source | Lipschitz constant $C$ of $H$ in Tran `\eqref{con:H-Lip}`. |
| `{C₀ : ℝ}` (in 1, 2, 3) | source | Barrier and time-Lipschitz constant $C_0$ in Tran Theorem 1.36 Steps 1–2. |
| `(hC : 0 ≤ C)` (in 1, 3) | source | Nonnegativity of the Lipschitz constant $C$ in `\eqref{con:H-Lip}` (weakened from $C > 0$ to $C \ge 0$). |
| `(hC₀ : 0 ≤ C₀)` (in 2) | source | Nonnegativity of the time-Lipschitz constant $C_0$ from Step 1 (in 1 and 3 it follows from the barriers). |
| `{H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ (with arguments `(p, x)` and dual-gradient convention of `Viscosity.lean`). |
| `(hHp : ∀ p q x, abs (H₀ p x - H₀ q x) ≤ C * ‖p - q‖)` (in 1, 3) | source | Second inequality of Tran `\eqref{con:H-Lip}` (`chapter1-HJ.tex`, line 1802). |
| `(hHx : ∀ p x y, abs (H₀ p x - H₀ p y) ≤ C * ‖x - y‖ * (1 + ‖p‖))` (in 1, 3) | source | First inequality of Tran `\eqref{con:H-Lip}` (`chapter1-HJ.tex`, line 1801). |
| `(hH₀_cont : Continuous (Function.uncurry H₀))` (in 2) | source | Continuity of $H$, implied by Tran `\eqref{con:H-coercive}` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$). |
| `(hH₀_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x)` (in 2, 3) | source | Uniform coercivity $\lim_{\text{abs}(p) \to \infty} \inf_x H(x, p) = +\infty$ from Tran `\eqref{con:H-coercive}`. |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}` (in 1, 3) | source | Initial datum $u_0$ of the Cauchy problem `\eqref{Lec10Cauchy}`. |
| `{u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Solution (or subsolution in 2) of the Cauchy problem `\eqref{Lec10Cauchy}`. |
| `(hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))` (in 1, 3) | standing | Boundedness on $[0, T] \times \mathbb{R}^d$ required by the Cauchy comparison principle in Tran Step 2 (`u ∈ BUC`). |
| `(hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))` (in 1, 3) | standing | Uniform continuity on $[0, T] \times \mathbb{R}^d$ required by the Cauchy comparison principle in Tran Step 2 (`u ∈ BUC`). |
| `(hu_cont : ∀ T > 0, ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))` (in 2) | standing | Continuity of the viscosity subsolution on $[0, T] \times \mathbb{R}^d$ in Tran Theorem 1.36 / Exercise `exe:step3`. |
| `(hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)` (in 1, 3) | source | $u$ is a viscosity solution of $u_t + H(x, Du) = 0$ on $(0, \infty) \times \mathbb{R}^d$ (`\eqref{Lec10Cauchy}`). |
| `(hu_sub : ∀ T > 0, IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)` (in 2) | source | $u$ is a viscosity subsolution of $u_t + H(x, Du) = 0$ on $(0, \infty) \times \mathbb{R}^d$ (weakening solution to subsolution for Step 3). |
| `(hu_init : ∀ x, u (0, x) = u₀ x)` (in 1, 3) | source | Initial condition $u(x, 0) = u_0(x)$ of `\eqref{Lec10Cauchy}` (`chapter1-HJ.tex`, line 1793). |
| `(hu_lower : ∀ t ≥ 0, ∀ x, u₀ x - C₀ * t ≤ u (t, x))` (in 1, 3) | source | Lower barrier $u_0(x) - C_0 t \le u(x, t)$ from Step 1 of Tran Theorem 1.36. |
| `(hu_upper : ∀ t ≥ 0, ∀ x, u (t, x) ≤ u₀ x + C₀ * t)` (in 1, 3) | source | Upper barrier $u(x, t) \le u_0(x) + C_0 t$ from Step 1 of Tran Theorem 1.36 (correcting line 1836 misprint, row 26 of `Tran2021.md`). |
| `(hu_time : ∀ t ≥ 0, ∀ s ≥ 0, ∀ x, abs (u (t + s, x) - u (t, x)) ≤ C₀ * s)` (in 2) | source | Time-Lipschitz estimate from Step 2, used as the hypothesis for Step 3 (`exe:step3`). |
