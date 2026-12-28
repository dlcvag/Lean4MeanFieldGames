# Audit comparison: `Perron-Static-Viscosity-Solution`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.30 (`thm: Perron's method for static equation`, `chapter1-HJ.tex`, lines 1512–1527):

Assume `\eqref{con:H-coercive}` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ and $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$). Set $C_0 = \sup_{x \in \mathbb{R}^n} |H(x, 0)|$ (or any $C_0$ with $|H(x, 0)| \le C_0$ for all $x$), and choose $C_1 > 0$ (or $C_1 \ge 0$) such that $H(x, p) \le C_0 + 1 \implies |p| \le C_1$. Let $u(x)$ be the Perron supremum of admissible subsolutions (`Perron-Static-Supremum`). Then $u$ satisfies $-C_0 \le u \le C_0$, is $C_1$-Lipschitz, and is a viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.PerronStatic` declares both `perronStaticSupremum_isStaticViscositySolution` (explicit `C₀`, `C₁`) and `exists_lipschitz_staticViscositySolution_perron` (`C₀ = ⨆ y, abs (H y 0)`, existential `C₁`) with the exact signatures in the note. Part 1 slightly generalizes Tran by allowing any upper bound `C₀` of `abs (H x 0)` and any `C₁ : ℝ≥0`.
- **Constants and witnesses:** In part 2, `∃ C₁ : ℝ≥0` depends only on `H`, matching Tran lines 1514–1517.
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|^2$, $C_0 = 0$, $C_1 = 1$, where $u \equiv 0$. Both `⨆ y, abs (H y 0)` (bounded above by `hH.bdd_ball 1` on nonempty `EuclideanSpace ℝ (Fin n)`) and `perronStaticSupremum H C₀ C₁ x` (nonempty via `-C₀` and bounded above by `C₀`) are genuine real suprema. No unguarded derivatives, integrals, or divisions appear.
- **Mechanical warnings:** None reported for `Perron-Static-Viscosity-Solution`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.30. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hH : IsCoerciveStaticHamiltonian H)` | source | Tran's coercivity assumption `\eqref{con:H-coercive}` (line 1520). |
| `hH.bdd_ball : ∀ R > 0, Bornology.IsBounded (Function.uncurry H '' (Set.univ ×ˢ Metric.ball 0 R))` | source | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `\eqref{con:H-coercive}`. |
| `hH.uc_ball : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R)` | source | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `\eqref{con:H-coercive}`. |
| `hH.coercive : Tendsto (fun p => ⨅ x, H x p) (Bornology.cobounded _) atTop` | source | Coercivity $\lim_{\text{abs}(p) \to \infty} \inf_x H(x, p) = +\infty$ in `\eqref{con:H-coercive}`. |
| `{C₀ : ℝ}` (in part 1) | source | Amplitude bound $C_0$ from Tran line 1512 (generalized to any upper bound of `abs (H x 0)`). |
| `(hC₀ : ∀ x, abs (H x 0) ≤ C₀)` (in part 1) | source | Condition $\text{abs}(H(x, 0)) \le C_0$ for all $x \in \mathbb{R}^n$ (Tran line 1512). |
| `{C₁ : ℝ≥0}` (in part 1) | source | Lipschitz constant $C_1$ from Tran line 1514 (weakened from $C_1 > 0$ to `ℝ≥0`). |
| `(hC₁ : ∀ x p, H x p ≤ C₀ + 1 → ‖p‖ ≤ (C₁ : ℝ))` (in part 1) | source | Sublevel momentum bound defining $C_1$ in Tran lines 1514–1517. |
