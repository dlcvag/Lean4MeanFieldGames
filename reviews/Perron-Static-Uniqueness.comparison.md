# Audit comparison: `Perron-Static-Uniqueness`

Verdict: PASS
Rechecked on 8 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.31 (`thm: Perron's method for static equation new`, `chapter1-HJ.tex`, lines 1582–1595) together with Remark 1.21 (`rem:2-comment`, lines 966–1010) and Lemma 1.32 (lines 1602–1606):

Assume `\eqref{con:H-coercive}` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ and $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$). Let $u$ be the Perron supremum of Theorem 1.30 (with $C_0 = \sup_y |H(y, 0)|$ and $C_1$ bounding $|p|$ on $\{H \le C_0 + 1\}$). Then $u$ is a Lipschitz viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$, and it is the unique viscosity solution in the standing bounded Lipschitz (and, via Lemma 1.32, bounded continuous / $\mathrm{BUC}(\mathbb{R}^n)$) class.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.PerronStaticUnique` declares both `perronStatic_unique_lipschitz` and `perronStatic_unique_bounded_continuous` with the exact signatures in the note. Updated on 7 December 2026: `Bornology.IsBounded (Set.range w)` was removed from `perronStatic_unique_lipschitz` (see `docs/SPEC_CHANGES.md`), so it now states uniqueness among *all* Lipschitz viscosity solutions directly matching Tran Theorem 1.31, while `perronStatic_unique_bounded_continuous` extends uniqueness to all bounded continuous solutions (stronger than $\mathrm{BUC}(\mathbb{R}^n)$).
- **Constants and witnesses:** `∃ C₁ : ℝ≥0` depends only on `H` (as in Tran Theorem 1.30 / 1.31); `L : ℝ≥0` and `w` are universally quantified inside the uniqueness conjunct, independent of `C₁`.
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|^2$, where $u \equiv 0$ is the unique solution. `⨆ y, abs (H y 0)` is a genuine real supremum because `EuclideanSpace ℝ (Fin n)` is nonempty and `hH.bdd_ball 1` bounds `abs (H y 0)` above. The uniqueness quantifiers over `w` are non-vacuous because `u = perronStaticSupremum H C₀ C₁` itself satisfies all hypotheses on `w`. No unguarded derivatives, integrals, or divisions appear.
- **Mechanical warnings:** None reported for `Perron-Static-Uniqueness`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.31. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hH : IsCoerciveStaticHamiltonian H)` | source | Tran's coercivity assumption `\eqref{con:H-coercive}` (line 1592). |
| `hH.bdd_ball : ∀ R > 0, Bornology.IsBounded (Function.uncurry H '' (Set.univ ×ˢ Metric.ball 0 R))` | source | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `\eqref{con:H-coercive}`. |
| `hH.uc_ball : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R)` | source | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `\eqref{con:H-coercive}`. |
| `hH.coercive : Tendsto (fun p => ⨅ x, H x p) (Bornology.cobounded _) atTop` | source | Coercivity $\lim_{\text{abs}(p) \to \infty} \inf_x H(x, p) = +\infty$ in `\eqref{con:H-coercive}`. |
