# Audit comparison: `Cauchy-Existence-Uniqueness-Lipschitz`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.36 (`priori estimate without Bernstein's method`, lines 1814–1821, proof lines 1830–1869), with hypotheses `(con:H-coercive)` (line 1506), `(con:u-0-Perron)` (line 1689), and `(con:H-Lip)` (line 817).
- **Premises in source:**
  - Spatial dimension $n$, Lipschitz constant $C > 0$ (here $C \ge 0$).
  - Autonomous Hamiltonian $H(x, p)$ satisfying `(con:H-coercive)` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ and $\lim_{|p| \to \infty} \inf_x H(x, p) = +\infty$) and `(con:H-Lip)` ($|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|$ and $|H(x, p) - H(x, q)| \le C|p - q|$).
  - Initial datum $u_0 \in C^1(\mathbb{R}^n)$ with $\|u_0\|_{C^1(\mathbb{R}^n)} < \infty$.
- **Conclusion in source:** The Cauchy problem $u_t + H(x, Du) = 0$ on $\mathbb{R}^n \times (0, \infty)$, $u(x, 0) = u_0(x)$, has a unique viscosity solution $U$ (in the slab-BUC class), which is Lipschitz in time with constant $C_0 \ge \sup_x |H(x, Du_0(x))|$ and Lipschitz in space.

## Binder table

Target declaration: `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz` in `Challenges.PDEBase.HamiltonJacobi.CauchyExistenceUniqueness`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.36 (extended to include $d = 0$ per `plan.md` section 14). |
| `{C : ℝ}`, `(hC : 0 ≤ C)` | source | Lipschitz constant $C$ in `(con:H-Lip)` (relaxed from $C > 0$ to $C \ge 0$). |
| `{H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$. |
| `(hH_cont : Continuous (Function.uncurry H))` | source | Continuity of $H$ from `(con:H-coercive)` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$). |
| `(hH_bdd : ∀ R, ∃ M, ∀ x p, ‖p‖ ≤ R → abs (H x p) ≤ M)` | source | Boundedness of $H$ on $\mathbb{R}^d \times \{\lVert p \rVert \le R\}$ from `(con:H-coercive)`. |
| `(hcoer : ∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p)` | source | Uniform coercivity from `(con:H-coercive)`. |
| `(hHp : ∀ x p q, abs (H x p - H x q) ≤ C * ‖p - q‖)` | source | Momentum Lipschitz condition from `(con:H-Lip)`. |
| `(hHx : ∀ p x y, abs (H x p - H y p) ≤ C * ‖x - y‖ * (1 + ‖p‖))` | source | Spatial Lipschitz condition from `(con:H-Lip)`. |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}`, `(hu₀ : ContDiff ℝ 1 u₀)` | source | $u_0 \in C^1(\mathbb{R}^d)$ from `(con:u-0-Perron)`. |
| `(hu₀_bdd : ∃ M, ∀ x, abs (u₀ x) ≤ M)` | source | Boundedness of $u_0$ from $\|u_0\|_{C^1} < \infty$ in `(con:u-0-Perron)`. |
| `(hDu₀ : ∃ L₀, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ L₀)` | source | Boundedness of $Du_0$ from $\|u_0\|_{C^1} < \infty$ in `(con:u-0-Perron)`. |

## Statement, witnesses, and fidelity check

- **Note vs. Lean/Challenge:** `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz` in `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceUniqueness.lean` matches the note's generated signature verbatim.
- **Constants and witnesses:** `U` depends on `(d, H, u₀)`; the time-Lipschitz bound holds for every `C₀` bounding `abs (H x (fderiv ℝ u₀ x))` (matching Tran Step 2); the spatial Lipschitz constant `L : ℝ≥0` depends only on `(d, H, u₀)` and is uniform over `t ≥ 0` and `x, y ∈ ℝ^d`; uniqueness holds against every slab-BUC viscosity solution `V` with `V(0, ·) = u₀`.
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|$, $C = 1$, $u_0 = 0$, $U = 0$. `fderiv ℝ u₀ x` is a genuine derivative because `hu₀ : ContDiff ℝ 1 u₀`.
- **Coherence warnings:** None reported for `Cauchy-Existence-Uniqueness-Lipschitz`.

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes Tran (2021), Theorem 1.36 (existence, uniqueness, and space-time Lipschitz regularity for the Cauchy problem) with no excess hypotheses.
