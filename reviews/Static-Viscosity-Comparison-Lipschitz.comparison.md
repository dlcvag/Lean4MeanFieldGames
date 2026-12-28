# Audit comparison: `Static-Viscosity-Comparison-Lipschitz`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Remark 1.21, item 3 (`rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017):

Assume `\eqref{con:H-BUC-relax}`: $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R > 0$. If $u, v \in \mathrm{BUC}(\mathbb{R}^n)$ are a viscosity subsolution and a viscosity supersolution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ and at least one of $u, v$ is globally $L$-Lipschitz, then $u(x) \le v(x)$ for all $x \in \mathbb{R}^n$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparisonLipschitz` declares both `staticViscosity_comparison_of_lipschitz_right` (`v` Lipschitz) and `staticViscosity_comparison_of_lipschitz_left` (`u` Lipschitz) with the exact signatures in the note. Both strictly generalize Tran Remark 1.21(3) by dropping boundedness of $H$ on slabs (requiring only `UniformContinuousOn`) and weakening the non-Lipschitz function from $\mathrm{BUC}(\mathbb{R}^n)$ to bounded and continuous.
- **Constants and witnesses:** No existential witnesses in the conclusion; `L : NNReal` is an arbitrary Lipschitz constant.
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|$, $u = -1$, $v = 1$, $L = 0$. No unguarded derivatives, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Comparison-Lipschitz`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Remark 1.21(3). |
| `{L : NNReal}` | source | Global Lipschitz constant $L$ of the Lipschitz function ($v$ in part 1, $u$ in part 2). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))` | source | Uniform continuity part of Tran `\eqref{con:H-BUC-relax}` (line 1014, weakening $\mathrm{BUC}$ by dropping boundedness). |
| `{u v : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Subsolution $u$ and supersolution $v$ in Tran Remark 1.21(3). |
| `(hu_bdd : Bornology.IsBounded (Set.range u))` | source | Boundedness of $u$ from $u \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1001). |
| `(hv_bdd : Bornology.IsBounded (Set.range v))` | source | Boundedness of $v$ from $v \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1001). |
| `(hu_cont : Continuous u)` (in `right`) / `(hv_cont : Continuous v)` (in `left`) | source | Continuity of the non-Lipschitz function, weaker than $\mathrm{BUC}(\mathbb{R}^n)$ in line 1001. |
| `(hv_lip : LipschitzWith L v)` (in `right`) / `(hu_lip : LipschitzWith L u)` (in `left`) | source | Global Lipschitz assumption on one of the two functions (line 999). |
| `(hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)` | source | $u$ is a viscosity subsolution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. |
| `(hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v)` | source | $v$ is a viscosity supersolution of $v + H(x, Dv) = 0$ on $\mathbb{R}^n$. |
