# LP-MARCINKIEWICZ Report

## Summary of Work

1. **Implemented `lean/AnalysisBase/Lp/Marcinkiewicz.lean`** (in `namespace AnalysisBase.Lp`, 996 lines, no `sorry` or non-standard axioms):
   - `lp_subset_weak_lp` (note `Lp-Subset-Weak-Lp`): proves the Chebyshev–Markov bound $t^{p.\text{toReal}} \mu(\{x \mid t < \|f(x)\|_e\}) \le \|f\|_{L^p(\mu)}^{p.\text{toReal}}$ for all $t \in \mathbb{R}_{\ge 0}^\infty$ and the weak-$L^p$ embedding $\sup_t t \, \mu(\{x \mid t < \|f(x)\|_e\})^{1/p.\text{toReal}} \le \|f\|_{L^p(\mu)} < \infty$ from Mathlib's `MeasureTheory.mul_meas_ge_le_pow_eLpNorm'`.
   - `lp_norm_distribution_function` (note `Lp-Norm-Distribution-Function`): proves the layer-cake norm identity `eLpNorm f (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {x | t < ‖f x‖} * ENNReal.ofReal (t ^ (p - 1))` from Mathlib's `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`.
   - `marcinkiewicz_interpolation` (note `Marcinkiewicz-Interpolation`): ports and adapts the diagonal Marcinkiewicz interpolation theorem ($1 \le p_0 < p < p_1 < \infty$ on an `SFinite` measure space $(\alpha, \mu)$) from the sibling project (`LpSpaces/LpSpaces/Marcinkiewicz.lean` and `MarcinkiewiczMain.lean`), including the level-set split $f = f_L + f_H$, the weighted high-part layer-cake identity via `Measure.withDensity`, the low-part layer-cake identity via Tonelli's theorem (`lintegral_lintegral_swap`) and `integral_Ioi_rpow_of_lt`, and the combined strong-type $(p, p)$ estimate with explicit constant $(2^p p (A_0^{p_0}/(p - p_0) + A_1^{p_1}/(p_1 - p)))^{1/p}$.

2. **Wrote `docs/proposals/LP-MARCINKIEWICZ.md`** with the three note names (`Lp-Subset-Weak-Lp`, `Lp-Norm-Distribution-Function`, `Marcinkiewicz-Interpolation`), readable mathematical statements, references to `FollandRealAnalysis` (Chapter 6, §§6.4–6.5, Proposition 6.24 and Theorem 6.28, pp. 197–205), and exact Lean signatures matching `lean/AnalysisBase/Lp/Marcinkiewicz.lean` character for character.

## Observations and Surprises

- **`MeasureTheory.wnorm` and `MemWLp` at Mathlib `v4.35.0`:** The task description mentions `MeasureTheory.wnorm` and `MemWLp`, which originate in Carleson and are not yet present in Mathlib at the pinned `v4.35.0` commit (`56a005855ea1`). To avoid introducing unapproved public definitions in `Spec/`, all three public theorem signatures are written directly in terms of Mathlib primitives (`μ {x | t < ‖f x‖ₑ}`, `⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)`, `MemLp`, `eLpNorm`, `AEStronglyMeasurable`), while the helper definitions (`distribFun`, `eLpNormWeak`, `HasWeakType`, `SublinearOn`, `marcinkiewiczSplitLow`, `marcinkiewiczSplitHigh`) are marked `private`.
- **`MemLp` definition in Mathlib `v4.35.0`:** In Mathlib `v4.35.0`, `MemLp f p μ` is defined directly as `eLpNorm f p μ < ∞` (since `eLpNorm` is defined to be `∞` when `¬ AEStronglyMeasurable f μ`), rather than as a two-field structure `⟨AEStronglyMeasurable, eLpNorm_lt_top⟩`. Similarly, `eLpNorm_eq_lintegral_rpow_enorm_toReal` takes `(hf : AEStronglyMeasurable f μ)` as an explicit argument.

## Verification

- `lake build AnalysisBase.Lp.Marcinkiewicz check_axioms` succeeded with zero warnings/errors.
- `lake exe check_axioms AnalysisBase.Lp.Marcinkiewicz` passed (`OK`).
- `python3 tools/mfg.py check` passed.
