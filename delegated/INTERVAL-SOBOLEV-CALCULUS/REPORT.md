# Task Report: `INTERVAL-SOBOLEV-CALCULUS`

## Summary of Work

1. **Mathlib & Codebase Inspection**:
   - Checked Mathlib (`v4.35.0-56a005855ea1`) for existing `Distribution`, `Sobolev`, and interval absolute continuity lemmas. Mathlib does not yet define $W^{1,p}(a, b)$, `Distribution`, or weak derivatives, so the weak derivative condition is stated directly via `MemLp` on `volume.restrict (Set.Ioo a b)` and integration by parts against `C¹` test functions with compact support in `Set.Ioo a b`.
   - Reused Mathlib's `AbsolutelyContinuousOnInterval` API from `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus` (`AbsolutelyContinuousOnInterval.fun_mul`, `LipschitzOnWith.comp_absolutelyContinuousOnInterval`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, and `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`).
2. **Self-Contained Private Copy of Theorem 8.2 (`INTERVAL-WEAK-DERIVATIVE`)**:
   - Because `INTERVAL-WEAK-DERIVATIVE` (`lean/AnalysisBase/Sobolev/IntervalWeakDeriv.lean`) has not yet landed on `main`, `lean/AnalysisBase/Sobolev/IntervalCalculus.lean` includes private helper lemmas `ae_eq_const_of_weakDeriv_zero_Ioo` and `exists_ac_rep_of_weakDeriv_Ioo` establishing the fundamental theorem of calculus for $W^{1,1}(a, b)$ (Brezis Theorem 8.2), together with `eqOn_Icc_of_continuousOn_of_ae_eq_Ioo` showing that any continuous representative on $[a, b]$ agreeing with $u$ a.e. on $(a, b)$ coincides on $[a, b]$ with the canonical absolutely continuous representative $U(x) = c + \int_a^x g(s)\,ds$. Once `INTERVAL-WEAK-DERIVATIVE` lands on `main`, these private helpers can be replaced by imports from `AnalysisBase.Sobolev.IntervalWeakDeriv`.
3. **Proved Theorems in `lean/AnalysisBase/Sobolev/IntervalCalculus.lean`**:
   - `AnalysisBase.Sobolev.interval_sobolev_product_rule` (Brezis Corollary 8.10, p. 215, note `Interval-Sobolev-Product-Rule`): product rule $(uv)' = u'v + uv'$ in $W^{1,p}(a, b)$ for $1 \le p \le \infty$ and integration by parts $\int_y^x u' v = \tilde{u}(x)\tilde{v}(x) - \tilde{u}(y)\tilde{v}(y) - \int_y^x u v'$ for all $x, y \in [a, b]$.
   - `AnalysisBase.Sobolev.interval_sobolev_chain_rule` (Brezis Corollary 8.11, p. 215, note `Interval-Sobolev-Chain-Rule`): chain rule $(G \circ u)' = (G' \circ u) u'$ in $W^{1,p}(a, b)$ for $1 \le p \le \infty$ and $G \in C^1(\mathbb{R})$ on a bounded interval $(a, b)$ (without requiring $G(0) = 0$, per Brezis footnote 9).
   - `AnalysisBase.Sobolev.interval_sobolev_zero_boundary` (Brezis Theorem 8.12, p. 217, note `Interval-Sobolev-Zero-Boundary`): for $1 \le p < \infty$, $\tilde{u}(a) = \tilde{u}(b) = 0$ holds if and only if $(u, g)$ is the $W^{1,p}(a, b)$ limit of a sequence of $C_c^1(a, b)$ functions.
4. **Statement Proposal**:
   - Wrote `docs/proposals/INTERVAL-SOBOLEV-CALCULUS.md` with the mathematical statements, citations (`brezisFunctionalAnalysisSobolev2010`, Sections 8.2–8.3), textbook restrictions, and exact character-for-character Lean theorem signatures.

## Verification

- `lake build AnalysisBase.Sobolev.IntervalCalculus`: passed with zero `sorry` and zero warnings (923 lines, all $\le 100$ columns).
- `lake exe check_axioms AnalysisBase.Sobolev.IntervalCalculus`: `check_axioms: OK (29 declarations)`.
- `python3 tools/mfg.py check`: passed.
