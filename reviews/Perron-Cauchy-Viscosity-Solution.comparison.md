# Audit comparison: `Perron-Cauchy-Viscosity-Solution`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.34 (`Perron method for Cauchy problem`, `chapter1-HJ.tex`, lines 1695–1730):

Assume `\eqref{con:H-coercive}` (in particular $H$ is continuous) and `\eqref{con:u-0-Perron}` ($u_0 \in C^1(\mathbb{R}^n)$ with $\|u_0\|_{C^1(\mathbb{R}^n)} < \infty$), which yields a constant $C_0 > 0$ such that $|H(x, Du_0(x))| \le C_0$ for all $x \in \mathbb{R}^n$, so $\varphi_1(x, t) = u_0(x) - C_0 t$ and $\varphi_2(x, t) = u_0(x) + C_0 t$ are classical sub- and supersolutions. Let $u(x, t)$ be the Perron supremum of continuous viscosity subsolutions $\varphi$ on $\mathbb{R}^n \times (0, \infty)$ satisfying $\varphi_1 \le \varphi \le \varphi_2$. In the proof (line 1728), Tran explicitly assumes: "For simplicity, we assume that $u$ is continuous" (matching Chapter 1's standing requirement that viscosity solutions are continuous, without introducing semicontinuous envelopes). Then $u$ is a viscosity solution of $u_t + H(x, Du) = 0$ on $\mathbb{R}^n \times (0, \infty)$ (and satisfies $u_0(x) - C_0 t \le u(x, t) \le u_0(x) + C_0 t$).

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.PerronCauchy` declares `perronSupremum_isViscositySolution` with the exact signature in the note. The note's Fidelity section transparently documents the explicit continuity hypothesis `hu_cont` (matching line 1728 of Tran's proof and `docs/TRAN2021_PLAN.md` Q8) as well as the weaker assumptions on $H$ and $u_0$ (dropping coercivity, uniform continuity, and boundedness of $u_0, Du_0$, and weakening $C_0 > 0$ to $C_0 \ge 0$).
- **Constants and witnesses:** No existential witnesses in the conclusion; the barrier constant `C₀` is given as an input parameter.
- **Vacuity and junk values:** Satisfiable by $H = 0$, $u_0 = 0$, $C_0 = 0$, where `perronSupremum = 0` on $(0, \infty) \times \mathbb{R}^d$. `fderiv ℝ u₀ x` is genuine because `hu₀ : ContDiff ℝ 1 u₀`. For $t > 0$, `perronSupremum H u₀ C₀ (t, x)` is a genuine real supremum (nonempty via the lower barrier, bounded above by the upper barrier).
- **Mechanical warnings:** None reported for `Perron-Cauchy-Viscosity-Solution`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.34. |
| `{H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ (dual-gradient convention of `Viscosity.lean`). |
| `(hH_cont : Continuous (Function.uncurry H))` | source | Continuity of $H$, implied by Tran `\eqref{con:H-coercive}`. |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}` | source | Initial datum $u_0$ in Tran Theorem 1.34. |
| `(hu₀ : ContDiff ℝ 1 u₀)` | source | $u_0 \in C^1(\mathbb{R}^n)$ from Tran `\eqref{con:u-0-Perron}` (weakened by dropping boundedness of $u_0, Du_0$). |
| `{C₀ : ℝ}` | source | Barrier constant $C_0$ from Tran line 1695. |
| `(hC₀ : 0 ≤ C₀)` | source | Nonnegativity of $C_0$ (weakened from $C_0 > 0$ in Tran line 1695). |
| `(hH_u₀ : ∀ x, abs (H x (fderiv ℝ u₀ x)) ≤ C₀)` | source | Barrier condition $\text{abs}(H(x, Du_0(x))) \le C_0$ for all $x \in \mathbb{R}^n$ (Tran line 1695). |
| `(hu_cont : ContinuousOn (perronSupremum H u₀ C₀) (Set.Ioi 0 ×ˢ Set.univ))` | source | Explicitly assumed in Tran's proof (`chapter1-HJ.tex`, line 1728: "For simplicity, we assume that $u$ is continuous"), matching Chapter 1's standing continuity requirement for viscosity solutions (see also `docs/TRAN2021_PLAN.md`, Q8). |
