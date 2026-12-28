# Audit comparison: `Vanishing-Viscosity-Limit`

Rechecked on 4 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.13 (`Existence of viscosity solution via vanishing viscosity method.`, `chapter1-HJ.tex`, lines 659–675):

For each $\varepsilon > 0$ (formalized as a sequence $\varepsilon_k > 0$ with $\varepsilon_k \to 0$), consider the viscous Cauchy problem
$$
\begin{cases}
u_t^\varepsilon + H(Du^\varepsilon) = \varepsilon \Delta u^\varepsilon & \text{in } \mathbb{R}^n \times (0, \infty), \\
u^\varepsilon(x, 0) = u_0(x) & \text{on } \mathbb{R}^n,
\end{cases}
$$
with $H$ continuous (standing assumption) and $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$ (not even needed in the proof). Assume smooth solutions $u^\varepsilon$ exist and satisfy $|u_t^\varepsilon| + |Du^\varepsilon| \le C$ uniformly in $\varepsilon \in (0, 1)$. Then:
1. Any locally uniform limit $u$ on $(0, \infty) \times \mathbb{R}^n$ is a viscosity solution of $u_t + H(Du) = 0$ on $(0, \infty) \times \mathbb{R}^n$.
2. There exist a subsequence $\varepsilon_{\sigma(j)} \to 0$ and a continuous limit $u$ on $[0, \infty) \times \mathbb{R}^n$ such that $u^{\varepsilon_{\sigma(j)}} \to u$ locally uniformly on $[0, \infty) \times \mathbb{R}^n$, $u(0, x) = u_0(x)$, and $u$ is a viscosity solution of $u_t + H(Du) = 0$ on $(0, \infty) \times \mathbb{R}^n$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.VanishingViscosity` declares both `viscositySolution_of_vanishing_viscosity` and `exists_vanishing_viscosity_limit` with the exact signatures in the note. Weakening smoothness of $u_k$ to `ContinuousOn` + `huk_diff_t` + `huk_c2_x`, dropping regularity on $u_0$, and allowing `0 ≤ C` strictly generalize Tran Theorem 1.13.
- **Constants and witnesses:** In `exists_vanishing_viscosity_limit`, the existential witnesses `σ : ℕ → ℕ` and `u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` may depend on the input data, matching Tran Theorem 1.13.
- **Vacuity and junk values:** Satisfiable by $H = 0$, $u_k \equiv c$, $u_0 \equiv c$, $C = 0$, any $\varepsilon_k > 0$ with $\varepsilon_k \to 0$. Every derivative in the statement (`deriv` in $t$, `fderiv` and `Laplacian.laplacian` in $x$) is guarded by `huk_diff_t` and `huk_c2_x` on `Set.Ioi 0 ×ˢ Set.univ`, so no junk values occur. No integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Vanishing-Viscosity-Limit`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.13. |
| `{H : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Hamiltonian $H(p)$ (dual-gradient convention of `Viscosity.lean`). |
| `(hH_cont : Continuous H)` | standing | Continuity of $H$ (standing assumption of Tran Chapter 1). |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}` (in part 2) | source | Initial datum $u_0$ in Tran line 664 (regularity assumptions dropped). |
| `{C : ℝ}` (in part 2) | source | Uniform derivative bound constant $C$ in Tran line 669. |
| `(hC : 0 ≤ C)` (in part 2) | source | Nonnegativity of $C$ (weakened from $C > 0$ in Tran line 669). |
| `{ε : ℕ → ℝ}` | source | Viscosity parameters $\varepsilon_k$ (sequential form of $\varepsilon > 0$ in line 660). |
| `(hε_pos : ∀ k, 0 < ε k)` | source | Positivity $\varepsilon_k > 0$ (line 660). |
| `(hε_tend : Tendsto ε atTop (𝓝 0))` | source | Vanishing viscosity limit $\varepsilon_k \to 0$ (line 673). |
| `{uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Sequence of viscous solutions $u_k$ (line 668). |
| `{u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` (in part 1) | source | Candidate limit function $u$ (line 673). |
| `(huk_cont : ∀ k, ContinuousOn (uk k) ...)` | source | Continuity of $u_k$ on $(0, \infty) \times \mathbb{R}^d$ (part 1) or $[0, \infty) \times \mathbb{R}^d$ (part 2), weaker than smooth in line 668. |
| `(huk_diff_t : ∀ k, ∀ t ∈ Set.Ioi 0, ∀ x, DifferentiableAt ℝ (fun s => uk k (s, x)) t)` | source | Time differentiability of $u_k$, weaker than smooth in line 668 (guards `deriv`). |
| `(huk_c2_x : ∀ k, ∀ t ∈ Set.Ioi 0, ∀ x, ContDiffAt ℝ 2 (fun y => uk k (t, y)) x)` | source | Spatial $C^2$ regularity of $u_k$, weaker than smooth in line 668 (guards `fderiv` and `Laplacian.laplacian`). |
| `(huk_pde : ∀ k, ∀ t ∈ Set.Ioi 0, ∀ x, deriv ... + H (fderiv ...) = ε k * Laplacian.laplacian ...)` | source | Viscous PDE $u_t^\varepsilon + H(Du^\varepsilon) = \varepsilon \Delta u^\varepsilon$ on $(0, \infty) \times \mathbb{R}^d$ (line 663). |
| `(hu_tend : TendstoLocallyUniformlyOn uk u atTop (Set.Ioi 0 ×ˢ Set.univ))` (in part 1) | source | Locally uniform convergence $u_k \to u$ on $(0, \infty) \times \mathbb{R}^d$ (line 673). |
| `(huk_init : ∀ k, ∀ x, uk k (0, x) = u₀ x)` (in part 2) | source | Initial condition $u^\varepsilon(x, 0) = u_0(x)$ (line 664). |
| `(huk_bound : ∀ k, ∀ t ∈ Set.Ioi 0, ∀ x, abs (deriv ...) + ‖fderiv ...‖ ≤ C)` (in part 2) | source | Uniform a priori estimate $\text{abs}(u_t^\varepsilon) + \text{abs}(Du^\varepsilon) \le C$ (line 671). |
