# Audit comparison: `Static-Viscosity-Sup-Bound`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Exercise `exe:u-bounded` (`chapter1-HJ.tex`, lines 1647–1655, invoked in Lemma 1.32 at line 1609):

Assume `\eqref{con:H-coercive}` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ and $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$). Set $C_0 = \sup_{x \in \mathbb{R}^n} |H(x, 0)|$. Let $u \in \mathrm{BUC}(\mathbb{R}^n)$ be a viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. Then $-C_0 \le u(x) \le C_0$, i.e., $|u(x)| \le \sup_{y \in \mathbb{R}^n} |H(y, 0)|$ for all $x \in \mathbb{R}^n$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticLipschitz` declares `staticViscosity_abs_le_sup_zero` with the exact signature in the note. Weakening $u \in \mathrm{BUC}(\mathbb{R}^n)$ to bounded + continuous (`hu_bdd`, `hu_cont`) strengthens Tran's Exercise `exe:u-bounded`.
- **Constants and witnesses:** No existential witnesses; the explicit bound `⨆ y, abs (H y 0)` matches Tran's $C_0 = \sup_y |H(y, 0)|$ verbatim.
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|^2$, $u \equiv 0$. `⨆ y, abs (H y 0)` is a genuine real supremum because `EuclideanSpace ℝ (Fin n)` is nonempty (`0`) and `hH.bdd_ball 1` bounds `abs (H y 0)` above. No unguarded derivatives, integrals, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Sup-Bound`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Exercise `exe:u-bounded`. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hH : IsCoerciveStaticHamiltonian H)` | source | Tran's coercivity assumption `\eqref{con:H-coercive}` (line 1648). |
| `hH.bdd_ball : ∀ R > 0, Bornology.IsBounded (Function.uncurry H '' (Set.univ ×ˢ Metric.ball 0 R))` | source | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `\eqref{con:H-coercive}`. |
| `hH.uc_ball : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R)` | source | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ in `\eqref{con:H-coercive}`. |
| `hH.coercive : Tendsto (fun p => ⨅ x, H x p) (Bornology.cobounded _) atTop` | source | Coercivity $\lim_{\text{abs}(p) \to \infty} \inf_x H(x, p) = +\infty$ in `\eqref{con:H-coercive}`. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Viscosity solution $u$ in Tran Exercise `exe:u-bounded`. |
| `(hu_bdd : Bornology.IsBounded (Set.range u))` | source | Boundedness of $u$ from $u \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1650). |
| `(hu_cont : Continuous u)` | source | Continuity of $u$ from $u \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1650, weaker than uniform continuity). |
| `(hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)` | source | $u$ is a viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ (line 1650). |
