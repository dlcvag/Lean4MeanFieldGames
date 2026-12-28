# ABSORPTION-INEQUALITIES report

Done by Claude on the shared branch `feat/sonnet-lp-1`. The module `AnalysisBase.Lp.Absorption`
builds with no errors or warnings (except Mathlib's module-system note), no `sorry`. Axioms of all
six theorems: `propext`, `Classical.choice`, `Quot.sound`. Not run: `lake exe check_axioms`,
`mfg.py check` (told not to).

Proved: `le_of_le_mul_rpow_add`, `le_of_le_add_sum_mul_rpow`, `hessian_bound_of_absorption` (and
`'` with existential `C`), `gradient_bound_of_absorption` (and `'`).

Searched Mathlib and `lean/` first: Mathlib has Young's inequality (`Real.young_inequality`) but no
absorption lemma; `lean/AnalysisBase/Lp/RegularityInequalities.lean` has other results of the book
but not these. The proofs use a case split instead of Young.

Finding: Theorem 3.23 as printed ends with `‖u‖_∞^(2/(2-γ))`. Combining Prop. 3.22 with Prop. 3.20
gives `U^(1/2) * U^(γ/(2(2-γ))) = U^(1/(2-γ))`, so the book's exponent is not what the proof gives
(it is weaker for `U ≥ 1` and false-as-derived for `U < 1`). Proved the sharp one, plus the book's
for `U ≥ 1`. The book's side remark that `V` is bounded is not needed. Prop. 3.22's exponent
`γ/(2-γ)` is correct.

No new definitions. Unused hypothesis `1 < γ` kept (named `_hγ1`) to match the book's range; the
proofs only need `0 < γ < 2`. `0 ≤ θ` was dropped from the absorption lemmas (only `θ < 1` is used).
