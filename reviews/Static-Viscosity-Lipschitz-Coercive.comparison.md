# Audit comparison: `Static-Viscosity-Lipschitz-Coercive`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.32 (`lemma upper gradient bound implies Lipschitz - u bounded`, `chapter1-HJ.tex`, lines 1602–1629; constants $C_0, C_1$ from lines 1512–1517):

Assume `\eqref{con:H-coercive}` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ and $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$). Set $C_0 = \sup_{x \in \mathbb{R}^n} |H(x, 0)|$ and choose $C_1 > 0$ such that $H(x, p) \le C_0 + 1 \implies |p| \le C_1$ (or $H(x, p) \le C_0 \implies |p| \le C_1$). Let $u \in \mathrm{BUC}(\mathbb{R}^n)$ be a viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. Then $u$ is globally Lipschitz on $\mathbb{R}^n$ (with Lipschitz constant at most $C_1$).

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticLipschitz` declares both `staticViscosity_lipschitzWith_of_coercive` and `staticViscosity_lipschitz_of_coercive` with the exact signatures described in the note. Weakening $u \in \mathrm{BUC}(\mathbb{R}^n)$ to bounded + continuous (`hu_bdd`, `hu_cont`) strengthens the result.
- **Constants and witnesses:** In `staticViscosity_lipschitzWith_of_coercive`, `C₁ : ℝ≥0` is any constant bounding the sublevel set `H x p ≤ ⨆ y, abs (H y 0)` (independent of `u` and slightly sharper than Tran's `C₀ + 1`). In `staticViscosity_lipschitz_of_coercive`, `∃ C₁ : ℝ≥0` asserts existence of such a constant and `LipschitzWith C₁ u`, matching Tran Lemma 1.32.
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|^2$, $u = 0$, $C_0 = 0$, $C_1 = 0$. The supremum `⨆ y, abs (H y 0)` is over a nonempty set (`0 ∈ EuclideanSpace ℝ (Fin n)`) that is bounded above by `hH.bdd_ball 1`, so it is a genuine real supremum and never Lean's junk value `0`. No unguarded derivatives, integrals, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Lipschitz-Coercive`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Lemma 1.32. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hH : IsCoerciveStaticHamiltonian H)` | source | Tran's coercivity assumption `\eqref{con:H-coercive}` (line 1603). |
| `hH.bdd_ball : ∀ R > 0, Bornology.IsBounded (Function.uncurry H '' (Set.univ ×ˢ Metric.ball 0 R))` | source | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `\eqref{con:H-coercive}`. |
| `hH.uc_ball : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R)` | source | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `\eqref{con:H-coercive}`. |
| `hH.coercive : Tendsto (fun p => ⨅ x, H x p) (Bornology.cobounded _) atTop` | source | Coercivity $\lim_{\text{abs}(p) \to \infty} \inf_x H(x, p) = +\infty$ in `\eqref{con:H-coercive}`. |
| `{C₁ : ℝ≥0}` (in `lipschitzWith`) | source | Explicit Lipschitz constant $C_1$ from Tran lines 1514–1517, 1614. |
| `(hC₁ : ∀ x p, H x p ≤ (⨆ y, abs (H y 0)) → ‖p‖ ≤ (C₁ : ℝ))` (in `lipschitzWith`) | source | Sublevel momentum bound defining $C_1$ in Tran lines 1514–1517 (sharpened from $C_0 + 1$ to $C_0$). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Viscosity solution $u$ in Tran Lemma 1.32. |
| `(hu_bdd : Bornology.IsBounded (Set.range u))` | source | Boundedness of $u$ from $u \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1604). |
| `(hu_cont : Continuous u)` | source | Continuity of $u$ from $u \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1604, weaker than uniform continuity). |
| `(hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)` | source | $u$ is a viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ (line 1604). |
