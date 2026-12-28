# Audit comparison: `Cauchy-Lipschitz-Bounded-Data`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`:
  - §1.5, Theorem 1.34 (Perron's method for the Cauchy problem, lines 1663–1714): barriers $\varphi_1(x, t) = u_0(x) - C_0 t$ and $\varphi_2(x, t) = u_0(x) + C_0 t$ under `(con:u-0-Perron)` ($u_0 \in C^1(\mathbb{R}^n)$ with $\|u_0\|_{C^1(\mathbb{R}^n)} < \infty$) and $|H(x, Du_0(x))| \le C_0$.
  - §1.6, Theorem 1.36 (`priori estimate without Bernstein's method`, lines 1814–1869): under `(con:H-coercive)` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ and $\lim_{|p| \to \infty} \inf_x H(x, p) = +\infty$), `(con:u-0-Perron)`, and `(con:H-Lip)` ($|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|$ and $|H(x, p) - H(x, q)| \le C|p - q|$), the Cauchy problem $u_t + H(x, Du) = 0$ on $\mathbb{R}^n \times (0, \infty)$ with $u(x, 0) = u_0(x)$ has a unique viscosity solution $u$, which is Lipschitz in space and time (Step 1: barrier bound; Step 2: time-shift comparison for time-Lipschitz; Step 3: coercivity for space-Lipschitz).
  - §1.3, Corollary (lines 1216–1222): uniqueness of bounded uniformly continuous viscosity solutions of the Cauchy problem under `(con:H-Lip)`.
- **Misprint noted in source:** In `chapter1-HJ.tex` line 1836 (Step 1 of Theorem 1.36), the upper barrier is printed as $u_0(x) - C_0 t$ instead of $u_0(x) + C_0 t$ (recorded in `paper_registry/misprints/Tran2021.md`).

## Binder table

Target declarations in `Challenges.PDEBase.HamiltonJacobi.CauchyLipschitzData`:
`cauchy_barriers_of_comparison`, `cauchy_lipschitz_of_bounded_C1_data`, and `cauchy_unique_of_bounded_uc`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (all three) | source | Spatial dimension $n$ of $\mathbb{R}^n$ (extended to include $d = 0$ per `plan.md` section 14; at $d = 0$ all spatial differences vanish and coercivity holds vacuously). |
| `{C : ℝ}`, `(hC : 0 ≤ C)` (all three) | source | Lipschitz constant of $H_0$ in `(con:H-Lip)` (relaxed from $C > 0$ to $C \ge 0$ to include constant Hamiltonians). |
| `{C₀ : ℝ}` (`cauchy_barriers_of_comparison`) | source | Barrier slope $C_0$ bounding $|H_0(Du_0(x), x)|$. |
| `{H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}` (all three) | source | Time-independent Hamiltonian $H(x, p)$ (written momentum-first $H_0(p, x)$). |
| `(hHp : ∀ p q x, abs (H₀ p x - H₀ q x) ≤ C * ‖p - q‖)` (all three) | source | Momentum Lipschitz condition in Tran `(con:H-Lip)`. |
| `(hHx : ∀ p x y, abs (H₀ p x - H₀ p y) ≤ C * ‖x - y‖ * (1 + ‖p‖))` (all three) | source | Spatial Lipschitz condition in Tran `(con:H-Lip)`. |
| `(hH_bdd : ∀ R, ∃ M, ∀ p x, ‖p‖ ≤ R → abs (H₀ p x) ≤ M)` (`cauchy_lipschitz_of_bounded_C1_data`) | source | Boundedness on $\mathbb{R}^d \times B(0, R)$ from Tran `(con:H-coercive)`. |
| `(hH₀_coercive : ∀ M, ∃ R, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x)` (`cauchy_lipschitz_of_bounded_C1_data`) | source | Uniform coercivity $\lim_{\lVert p \rVert \to \infty} \inf_x H_0(p, x) = +\infty$ from Tran `(con:H-coercive)`. |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}` (barriers, lipschitz) | source | Initial datum $u_0$ on $\mathbb{R}^d$. |
| `(hu₀ : ContDiff ℝ 1 u₀)` (barriers, lipschitz) | source | $u_0 \in C^1(\mathbb{R}^d)$ from Tran `(con:u-0-Perron)`. |
| `(hu₀_bdd : Bornology.IsBounded (Set.range u₀))` (barriers, lipschitz) | source | Boundedness of $u_0$ from $\|u_0\|_{C^1} < \infty$ in `(con:u-0-Perron)`. |
| `(hu₀_grad : ∃ K, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ K)` (barriers, lipschitz) | source | Boundedness of $Du_0$ from $\|u_0\|_{C^1} < \infty$ in `(con:u-0-Perron)`. |
| `(hH_u₀ : ∀ x, abs (H₀ (fderiv ℝ u₀ x) x) ≤ C₀)` (`cauchy_barriers_of_comparison`) | source | Bound $|H(x, Du_0(x))| \le C_0$ defining the barrier slope in Tran §1.5. |
| `{g : EuclideanSpace ℝ (Fin d) → ℝ}` (`cauchy_unique_of_bounded_uc`) | source | Common initial datum $u(0, \cdot) = v(0, \cdot) = g$. |
| `{u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` (all three), `{v}` (unique) | source | Candidate viscosity solution(s) on $[0, \infty) \times \mathbb{R}^d$. |
| `(hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))`, `(hv_bdd)` | standing | Boundedness on every finite-time slab $[0, T] \times \mathbb{R}^d$, the standing solution class for Tran's Cauchy comparison principle. |
| `(hu_uc : ∀ T > 0, UniformContinuousOn u (Icc 0 T ×ˢ univ))`, `(hv_uc)` | standing | Uniform continuity on every finite-time slab $[0, T] \times \mathbb{R}^d$, the standing solution class for Tran's Cauchy comparison principle. |
| `(hu_sol : ∀ T > 0, IsViscositySolution (Ioo 0 T) (fun _ x p => H₀ p x) u)`, `(hv_sol)` | source | Viscosity solution of $\partial_t u + H_0(D_x u, x) = 0$ on $(0, T) \times \mathbb{R}^d$ for all $T > 0$. |
| `(hu_init : ∀ x, u (0, x) = u₀ x)` (or `g x`), `(hv_init)` | source | Initial condition $u(0, x) = u_0(x)$ (or $g(x)$). |

## Statement, constants, and fidelity check

- **Restricted scope (a priori half of Theorem 1.36):** Existence via Perron's method for semicontinuous functions is not formalized; the note states and proves the barrier, Lipschitz-regularity, and uniqueness half for any given bounded uniformly continuous viscosity solution. This is clearly named in the title, summary, Statement, Why it matters, and Fidelity, satisfying the restricted-statement rule in `plan.md` section 7.
- **Constants and witnesses:** In `cauchy_lipschitz_of_bounded_C1_data`, the existential constants `C₀ : ℝ` (`0 ≤ C₀`) and `L : NNReal` depend on the data `(d, C, H₀, u₀)` and not on `(t, s, x, y)`, matching Tran Theorem 1.36.
- **Non-vacuity and junk values:** Satisfiable by $H_0(p, x) = \|p\|$, $C = 1$, $u_0 = 0$, $u = 0$, $C_0 = 0$. `fderiv ℝ u₀ x` is a genuine derivative because `hu₀ : ContDiff ℝ 1 u₀`.
- **Note vs. Lean/Challenge:** All three declarations in `Challenges/PDEBase/HamiltonJacobi/CauchyLipschitzData.lean` match the note's Statement and Fidelity sections faithfully.
- **Coherence warnings:** No mechanical warnings for `Cauchy-Lipschitz-Bounded-Data`.

## Verdict

Theorem verdict: **PASS**. The three theorems accurately formalize the barrier bounds, space-time Lipschitz regularity, and uniqueness for the Cauchy problem with bounded $C^1$ data from Tran (2021), Chapter 1, with no excess hypotheses and clear documentation of the a priori scope.
