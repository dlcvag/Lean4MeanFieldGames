# Task Report: `CONVEX-SUBGRADIENT` (`SUBGRADIENT-GRADIENT`, `SUBGRADIENT-C1`)

## Summary of Changes

Created `lean/AnalysisBase/Convex/Subgradient.lean` (72 lines), proving both target theorems in `Challenges/AnalysisBase/Convex/Subgradient.lean`:

1. **`AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`:**
   - For any real inner product space $E$, $f : E \to \mathbb{R}$, and continuous $g : E \to E$ satisfying $f(x) + \langle g(x), y - x \rangle \le f(y)$ for all $x, y \in E$, proved `HasFDerivAt f (innerSL ℝ (g x)) x`.
   - Used the two-sided subgradient sandwich $0 \le f(y) - f(x) - \langle g(x), y - x \rangle \le \langle g(y) - g(x), y - x \rangle$, bounded the upper side via Cauchy–Schwarz (`real_inner_le_norm`), and concluded `IsLittleO` from continuity of $g$ at $x$.

2. **`AnalysisBase.Convex.contDiff_of_continuous_subgradient`:**
   - Proved `ContDiff ℝ 1 f` directly from `contDiff_one_iff_hasFDerivAt.mpr`, combining `(innerSL ℝ).continuous.comp hg` with `hasFDerivAt_of_continuous_subgradient hg hsub`.

## What Mathlib Replaced & Line Counts

- **Source file (`delegated/CONVEX-SUBGRADIENT/source/Envelope.lean`, lines 46–144):** ~99 lines for `hasFDerivAt_of_continuous_subgradient_field` on `Fin d → ℝ`, using custom coordinate dot products (`euclideanDot`), custom continuous linear maps (`dotCLMHam`), and a dimension-dependent coordinate Cauchy–Schwarz bound (`abs_euclideanDot_le_card_mul_norm` with factor $d$).
- **Ported file (`lean/AnalysisBase/Convex/Subgradient.lean`):** 72 lines total (including copyright header, module docstring, and both theorems).
  - `innerSL ℝ` replaced `dotCLMHam` and `subgrad_sum_eq_dot`.
  - `real_inner_le_norm`, `inner_sub_left`, and `inner_neg_right` replaced the finite-dimensional coordinate sum manipulations and eliminated the dimension factor $d$.
  - `contDiff_one_iff_hasFDerivAt` reduced `contDiff_of_continuous_subgradient` to a 3-line proof.

## Verification

All required checks passed on branch `work/CONVEX-SUBGRADIENT`:

- `lake build AnalysisBase.Convex.Subgradient Challenges.AnalysisBase.Convex.Subgradient check_challenge check_axioms` — succeeded (9054 jobs).
- `lake exe check_challenge Challenges/AnalysisBase/Convex/Subgradient.json` —
  - `PASS AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`
  - `PASS AnalysisBase.Convex.contDiff_of_continuous_subgradient`
- `lake exe check_axioms AnalysisBase.Convex.Subgradient` — `check_axioms: OK (2 declarations)`.
- Read-only checks (`source_problems`, `import_problems`, `structure_problems`, `dependency_problems`, and 100-column line limit) — all clean (`[]`).

## Surprises & Unfinished Items

- **Surprises:** None; generalizing from `Fin d → ℝ` to an arbitrary real inner product space `E` shortened the proof and removed all coordinate boilerplate.
- **Unfinished items:** None.
