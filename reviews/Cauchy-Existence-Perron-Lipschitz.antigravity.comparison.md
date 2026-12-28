# Audit comparison: `Cauchy-Existence-Perron-Lipschitz`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.34 (Perron's method for the Cauchy problem, lines 1701–1714), Remark 1.35 (lines 1774–1784), and Theorem 1.36 (existence and Lipschitz regularity, lines 1814–1869).
- **Premises in source:**
  - Spatial dimension $n$, time-independent Hamiltonian $H(x, p)$ satisfying `(con:H-coercive)` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ and $\lim_{|p| \to \infty} \inf_x H(x, p) = +\infty$); Tran's Theorem 1.36 also assumes `(con:H-Lip)`.
  - Initial datum $u_0$ satisfying `(con:u-0-Perron)`: $u_0 \in C^1(\mathbb{R}^n)$ with $\|u_0\|_{C^1(\mathbb{R}^n)} < \infty$.
- **Conclusion in source:** There exists a viscosity solution $U$ of $U_t + H(x, DU) = 0$ on $\mathbb{R}^n \times (0, \infty)$ with $U(x, 0) = u_0(x)$, bounded by barriers $u_0(x) \mp C_0 t$, bounded and uniformly continuous on slabs $[0, T] \times \mathbb{R}^n$, and jointly Lipschitz in space and time.

## Binder table

Target declaration: `PDEBase.HamiltonJacobi.exists_bounded_uc_viscositySolution_cauchy` in `Challenges.PDEBase.HamiltonJacobi.CauchyExistence`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (extended to include $d = 0$ per `plan.md` section 14). |
| `{H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$. |
| `(hH_cont : Continuous (Function.uncurry H))` | source | Continuity of $H$ (strictly weaker than $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `(con:H-coercive)`). |
| `(hcoer : ∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p)` | source | Uniform coercivity $\lim_{\lVert p \rVert \to \infty} \inf_x H(x, p) = +\infty$ in `(con:H-coercive)`. |
| `(hH_bdd : ∀ R, ∃ C, ∀ x p, ‖p‖ ≤ R → abs (H x p) ≤ C)` | source | Boundedness on $\mathbb{R}^d \times \{\lVert p \rVert \le R\}$ from `(con:H-coercive)`. |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}`, `(hu₀ : ContDiff ℝ 1 u₀)` | source | $u_0 \in C^1(\mathbb{R}^d)$ from `(con:u-0-Perron)`. |
| `(hu₀_bdd : ∃ M, ∀ x, abs (u₀ x) ≤ M)` | source | Boundedness of $u_0$ from $\|u_0\|_{C^1} < \infty$ in `(con:u-0-Perron)`. |
| `{L₀ : ℝ}`, `(hDu₀ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ L₀)` | source | Boundedness of $Du_0$ from $\|u_0\|_{C^1} < \infty$ in `(con:u-0-Perron)`. |

## Statement, witnesses, and fidelity check

- **Note vs. Lean/Challenge:** `PDEBase.HamiltonJacobi.exists_bounded_uc_viscositySolution_cauchy` in `Challenges/PDEBase/HamiltonJacobi/CauchyExistence.lean` matches the note's generated signature verbatim.
- **Strength relative to source:** Drops both `(con:H-Lip)` and uniform continuity of $H$, proving existence of a bounded, uniformly continuous, jointly Lipschitz viscosity solution directly from continuity, coercivity, and boundedness on momentum balls.
- **Constants and witnesses:** `C₀ ≥ 0`, `U`, and `L ≥ 0` depend only on `(d, H, u₀, L₀)` and are uniform over all `t, s ≥ 0` and `x, y ∈ ℝ^d`, matching Tran Theorem 1.36.
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|$, $u_0 = 0$, $L_0 = 0$, $C_0 = 0$, $U = 0$, $L = 0$. `fderiv ℝ u₀ x` is a genuine derivative because `hu₀ : ContDiff ℝ 1 u₀`.
- **Coherence warnings:** None reported for `Cauchy-Existence-Perron-Lipschitz`.

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes (and strictly strengthens on the hypotheses) the existence and Lipschitz-regularity half of Tran (2021), Theorems 1.34 and 1.36, with no excess hypotheses.
