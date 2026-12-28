# Audit comparison: `Static-Viscosity-Uniqueness-Lipschitz`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Remark 1.21, item 3 (`rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017):

Assume `\eqref{con:H-BUC-relax}`: $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R > 0$. If $u, v \in \mathrm{BUC}(\mathbb{R}^n)$ are viscosity solutions of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ and $u$ is globally $L$-Lipschitz, then $u = v$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparisonLipschitz` declares `staticViscosity_unique_of_lipschitz` with the exact signature in the note. Dropping boundedness of $H$ on slabs (keeping `UniformContinuousOn`) and weakening $v \in \mathrm{BUC}(\mathbb{R}^n)$ to bounded and continuous strictly strengthens Tran Remark 1.21(3).
- **Constants and witnesses:** None in the conclusion (`u = v`).
- **Vacuity and junk values:** Satisfiable by $H = 0$, $L = 0$, $u = v = 0$. No unguarded derivatives, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Uniqueness-Lipschitz`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Remark 1.21(3). |
| `{L : NNReal}` | source | Global Lipschitz constant $L$ of $u$ (line 999). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))` | source | Uniform continuity part of `\eqref{con:H-BUC-relax}` (line 1014, weakening $\mathrm{BUC}$ by dropping boundedness). |
| `{u v : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Two viscosity solutions $u, v$ in Tran Remark 1.21(3). |
| `(hu_bdd : Bornology.IsBounded (Set.range u))` | standing | Boundedness of $u$ (standing $\mathrm{BUC}(\mathbb{R}^n)$ class for doubling-of-variables comparison in Tran Section 1.5). |
| `(hu_lip : LipschitzWith L u)` | source | Global $L$-Lipschitzness of $u$ (line 999). |
| `(hv_bdd : Bornology.IsBounded (Set.range v))` | source | Boundedness of $v$ from $v \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1001). |
| `(hv_cont : Continuous v)` | source | Continuity of $v$ from $v \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1001, weaker than uniform continuity). |
| `(hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)` | source | $u$ is a viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ (line 999). |
| `(hv_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) v)` | source | $v$ is a viscosity solution of $v + H(x, Dv) = 0$ on $\mathbb{R}^n$ (line 1001). |
