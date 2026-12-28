# Report: `INTERVAL-NEUMANN-MAXIMUM`

## Summary of Results Stated and Proved

In `lean/PDEBase/Elliptic/IntervalMaximumPrinciple.lean` (`namespace PDEBase.Elliptic`, 290 lines), we formalized the Neumann maximum principle and its sign and $L^\infty$ corollaries from Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Chapter 8, Section 8.5 (printed pp. 229–230, PDF pp. 244–245):

1. **`PDEBase.Elliptic.interval_neumann_maximum_principle`** (Proposition 8.21, printed p. 230; proposed note `Interval-Neumann-Maximum-Principle`):
   For any continuous representative $u$ on $[0, 1]$ with $(u, u') \in H^1(0, 1)$ satisfying the weak Neumann formulation $\int_0^1 u' v' + \int_0^1 u v = \int_0^1 f v$ for all continuous $H^1(0, 1)$ test pairs $(v, v')$, where $f \in L^2(0, 1)$:
   - if $f \le M$ almost everywhere on $(0, 1)$, then $u(x) \le M$ for all $x \in [0, 1]$;
   - if $m \le f$ almost everywhere on $(0, 1)$, then $m \le u(x)$ for all $x \in [0, 1]$.
   The proof follows Brezis's Stampacchia truncation argument verbatim, composing $u$ with the shifted $C^1(\mathbb{R})$ truncation $t \mapsto G(t - K)$ via `AnalysisBase.Sobolev.interval_sobolev_chain_rule` (Brezis Corollary 8.11) from `lean/AnalysisBase/Sobolev/IntervalCalculus.lean`.

2. **`PDEBase.Elliptic.interval_neumann_sign`** (Section 8.5, Corollary 8.20(i) Neumann counterpart / Proposition 8.21 sign consequence, printed p. 230; proposed note `Interval-Neumann-Sign`):
   Under the same hypotheses, $f \ge 0$ a.e. on $(0, 1)$ implies $u(x) \ge 0$ for all $x \in [0, 1]$, and $f \le 0$ a.e. on $(0, 1)$ implies $u(x) \le 0$ for all $x \in [0, 1]$.

3. **`PDEBase.Elliptic.interval_neumann_linfty_bound`** (Section 8.5, Corollary 8.20(ii) Neumann counterpart / Proposition 8.21 $L^\infty$ consequence, printed p. 230; proposed note `Interval-Neumann-Linfty-Bound`):
   Under the same hypotheses:
   - for every $M \in \mathbb{R}$, $|f| \le M$ a.e. on $(0, 1)$ implies $|u(x)| \le M$ for all $x \in [0, 1]$;
   - if $f \in L^\infty(0, 1)$ (`MemLp f ⊤ (volume.restrict (Set.Ioo 0 1))`), then $u \in L^\infty(0, 1)$, $|u(x)| \le \|f\|_{L^\infty(0, 1)}$ (`(eLpNorm f ⊤ _).toReal`) for all $x \in [0, 1]$, and `eLpNorm u ⊤ ≤ eLpNorm f ⊤`.

Proposed vault note names, readable mathematical statements, modeling notes, and exact character-for-character Lean signatures are recorded in `docs/proposals/INTERVAL-NEUMANN-MAXIMUM.md`.

## What the Library and Mathlib Already Had

- **Item 1 — Dirichlet maximum principle (Brezis Theorem 8.19, printed p. 229) and Dirichlet comparison corollaries (Brezis Corollary 8.20, printed p. 230):**
  Both are already stated and proved in `lean/PDEBase/Elliptic/IntervalDirichlet.lean` (and proposed in `docs/proposals/INTERVAL-DIRICHLET.md`):
  - **Theorem 8.19** (printed p. 229) corresponds directly to `PDEBase.Elliptic.interval_dirichlet_maximum_principle` (`IntervalDirichlet.lean`, lines 900–936; proposed note `Interval-Dirichlet-Maximum-Principle`), proving both $u(x) \le \max(\alpha, \max(\beta, M))$ on $[0, 1]$ from $f \le M$ a.e. on $(0, 1)$ and $\min(\alpha, \min(\beta, m)) \le u(x)$ on $[0, 1]$ from $m \le f$ a.e. on $(0, 1)$ for weak solutions with boundary values $u(0) = \alpha$, $u(1) = \beta$.
  - **Corollary 8.20** (printed p. 230) for the Dirichlet problem corresponds directly to `PDEBase.Elliptic.interval_dirichlet_comparison` (`IntervalDirichlet.lean`, lines 945–994; proposed note `Interval-Dirichlet-Comparison`), proving parts (i) nonnegativity, (ii) $|f| \le M \text{ a.e.} \implies |u| \le M$ for homogeneous boundary values, and (iii) $f = 0 \text{ a.e.} \implies |u| \le \max(|\alpha|, |\beta|)$.
  Per Item 1 of `TASK.md`, we did not restate these Dirichlet theorems in `IntervalMaximumPrinciple.lean`.
- **1D Sobolev chain rule:** `AnalysisBase.Sobolev.interval_sobolev_chain_rule` (`lean/AnalysisBase/Sobolev/IntervalCalculus.lean`) directly supplies $(G(\cdot - K) \circ u, G'(\cdot - K)(u) u') \in H^1(0, 1)$ for our $C^1$ Stampacchia truncation $G$.
- **$L^\infty$ norm bounds:** Mathlib's `ae_le_eLpNormEssSup`, `eLpNorm_exponent_top`, `memLp_top_of_bound`, and `eLpNorm_le_of_ae_bound` connect almost-everywhere real bounds to `MemLp · ⊤` and `eLpNorm · ⊤`.

## What Was Left Out and Why

- **Theorem 8.19 and Corollary 8.20 (Dirichlet case):** Omitted as instructed because `PDEBase.Elliptic.IntervalDirichlet` already proves them in full generality.
- **Remarks 26 and 27 (printed p. 230):** Narrative remarks describing the classical maximum-point proof when $f \in C([0, 1])$ and $u \in C^2([0, 1])$ (already formalized in general dimension by `PDEBase.Elliptic.weak_maximum_principle_nonneg_zeroth_order` in `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`).
- **Remark 28 (printed p. 231):** States the maximum principle on the whole real line $\mathbb{R}$ rather than on the bounded interval $(0, 1)$ targeted by this module.

## New Definitions Needing Owner Approval

None. All public declarations in `lean/PDEBase/Elliptic/IntervalMaximumPrinciple.lean` are theorems, and the Stampacchia truncation helpers (`stampacchiaDeriv`, `stampacchiaG`) are `private`.

## Uncertainties and Notes

- Following `PDEBase.Elliptic.interval_dirichlet_maximum_principle`, essential bounds on $f \in L^2(0, 1)$ are stated via real bounds $f \le M$ a.e. and $m \le f$ a.e. rather than real-valued `essSup f μ : ℝ` / `essInf f μ : ℝ`, because Mathlib's `ConditionallyCompleteLinearOrder` defaults on `ℝ` assign the junk value `0` when $f \in L^2(0, 1)$ is unbounded above or below (which would falsify `u x ≤ essSup f μ` for positive unbounded $f \in L^2(0, 1)$ such as $f(x) = x^{-1/4}$).
- Once weak-solution existence for the homogeneous Neumann problem (Brezis Proposition 8.17, printed p. 225) is added to `PDEBase.Elliptic`, its output will match the inline $H^1(0, 1)$ hypotheses of `interval_neumann_maximum_principle`, `interval_neumann_sign`, and `interval_neumann_linfty_bound` directly.

## Verification

- `lake build PDEBase.Elliptic.IntervalMaximumPrinciple check_axioms` — passed with zero warnings.
- `lake exe check_axioms PDEBase.Elliptic.IntervalMaximumPrinciple` — `check_axioms: OK (55 declarations)`.
- `python3 tools/mfg.py check` — passed all checks (`check_replay`, `check_axioms`, coherence, packages).
