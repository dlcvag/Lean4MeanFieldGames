# Report: ABGU-RECTANGLE-REGULARIZER

## What Was Stated and Proved

Created [RectangleRegularizer.lean](~/WorkLocal/lean4mfg/delegated/ABGU-RECTANGLE-REGULARIZER/lean/AnalysisBase/Sobolev/RectangleRegularizer.lean) (`AnalysisBase.Sobolev.RectangleRegularizer`), following `AnalysisBase.Sobolev.TorusRegularizer` line by line for `RectW1p0 hab hcd (ENNReal.ofReal q)` ($a < b$, $c < d$, $1 < q < \infty$):

- **Definition:** `RectW1p0.regularizer`: componentwise $q$-power regularizer built as the sum of pullbacks of `AnalysisBase.Lp.dualityMap` along `RectW1p0.valueMap`, `RectW1p0.derivFstMap`, and `RectW1p0.derivSndMap`.
- **Theorems (all proved without `sorry` or extra axioms):**
  1. `RectW1p0.regularizer_apply`: integral pairing identity $\langle R u, \zeta \rangle = \int_\Omega |u|^{q-2} u \zeta + \int_\Omega |u_t|^{q-2} u_t \zeta_t + \int_\Omega |u_x|^{q-2} u_x \zeta_x$.
  2. `RectW1p0.isMonotoneOperator_regularizer`: monotonicity (`IsMonotoneOperator`) on every subset $D$.
  3. `RectW1p0.isHemicontinuousOperator_regularizer`: hemicontinuity (`IsHemicontinuousOperator`) on every subset $D$.
  4. `RectW1p0.regularizer_self`: self-pairing identity $\langle R u, u \rangle = \|u\|_{L^q}^q + \|u_t\|_{L^q}^q + \|u_x\|_{L^q}^q$.
  5. `RectW1p0.regularizer_self_eq_qNorm_rpow`: $\langle R u, u \rangle = u.\mathrm{qNorm}^q$.
  6. `RectW1p0.norm_rpow_le_regularizer_self`: $\|u\|^q \le \langle R u, u \rangle$ for the inherited maximum norm.
  7. `RectW1p0.regularizer_sub_lower_bound`: radial difference lower bound $(\|u\|^{q-1} - \|v\|^{q-1})(\|u\| - \|v\|) \le \langle R u - R v, u - v \rangle$ for $\|v\| \le \|u\|$.
  8. `RectW1p0.isCoerciveOperator_regularizer`: coercivity (`IsCoerciveOperator`) on every nonempty subset $D$.
  9. `RectW1p0.exists_strong_vi_regularizer`: existence of strong variational inequality solutions for $A + \varepsilon R$ on any nonempty closed convex subset $K$ for $\varepsilon > 0$ and monotone hemicontinuous $A$.

Nothing requested for the componentwise regularizer was left out.

## Componentwise vs. Euclidean Gradient Regularizer

Only the componentwise form $\int_\Omega (|w|^{q-2} w \zeta + |w_t|^{q-2} w_t \zeta_t + |w_x|^{q-2} w_x \zeta_x)$ was proved (matching `TorusRegularizer.lean` and `RectW1p0.qNorm`). The Euclidean-norm gradient form $|Dw|^{q-2} Dw \cdot D\zeta$ used in the paper's `Split_operator` (line 1070) was not implemented separately, as `AnalysisBase.Lp.dualityMap` is scalar-valued on `Lp ℝ p μ`. Because the regularizer is an auxiliary $\varepsilon$-approximation device that vanishes in the $\varepsilon \to 0$ limit and does not appear in the final theorem statements, the componentwise form has the exact same monotonicity, hemicontinuity, and coercivity properties; whether this is an acceptable replacement in the paper's package is the owner's call.

## Reuse of Mathlib and Existing Library Code

- Reused `AnalysisBase.Lp.dualityMap`, `dualityMap_apply`, `dualityMap_self`, `isMonotoneOperator_dualityMap`, `isHemicontinuousOperator_dualityMap`, and `dualityMap_sub_lower_bound` from `AnalysisBase.Lp.DualityMap`.
- Reused `IsMonotoneOperator.pullback`, `IsHemicontinuousOperator.pullback`, `isCoerciveOperator_of_power_lower_bound`, and `exists_strong_vi_regularized` from `AnalysisBase.Monotone.Pullback` / `CoerciveCriteria` / `VariationalInequality`.
- Reused `RectW1p0`, `valueMap`, `derivFstMap`, `derivSndMap`, `qNorm`, `norm_valueMap_le`, `norm_derivFstMap_le`, `norm_derivSndMap_le` from `RectangleZero.lean`, and `RectW1p0.reflexive` from `RectangleZeroReflexive.lean`.

## New Definitions (Awaiting Owner Approval)

- `AnalysisBase.Sobolev.RectW1p0.regularizer` (in `lean/AnalysisBase/Sobolev/RectangleRegularizer.lean`).

## Extra Detail Needed Beyond the Paper's Argument

In Proposition 3.15 (`Coercivity theorem`, lines 1159–1170), the paper verifies coercivity at $0 \in \mathcal{M}_0^+$ using $\langle A_\varepsilon w, w \rangle / \|w\| \to \infty$. Because `AnalysisBase.Spec.Monotone.Basic.IsCoerciveOperator` uses the base-point-free difference pairing $\langle R u - R v, u - v \rangle / \|u - v\| \to \infty$ for every $v \in D$, we follow `TorusRegularizer.lean` and prove the radial difference lower bound `regularizer_sub_lower_bound` from `dualityMap_sub_lower_bound` and `power_lower_bound_mono_base`, then apply `isCoerciveOperator_of_power_lower_bound`.

## Proposal

Wrote [ABGU-RECTANGLE-REGULARIZER.md](~/WorkLocal/lean4mfg/delegated/ABGU-RECTANGLE-REGULARIZER/docs/proposals/ABGU-RECTANGLE-REGULARIZER.md) with proposed note names, readable statements, and exact Lean signatures.

## Verification

- `lake build AnalysisBase.Sobolev.RectangleRegularizer check_axioms`: succeeded (9071 jobs, zero warnings in `RectangleRegularizer.lean` apart from the standard `imports Mathlib` notice).
- `lake exe check_axioms AnalysisBase.Sobolev.RectangleRegularizer`: `check_axioms: OK (339 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (11149 declarations in 467 modules)`, `check_axioms: OK (10310 declarations)`, `coherence: 456 notes, 0 problems`).

## Uncertainties

- Owner decision needed on whether the componentwise regularizer is an acceptable replacement for the paper's Euclidean-gradient $|Dw|^{q-2} Dw \cdot D\zeta$ regularizer (as noted in `TASK.md` under "Not yet decided").
