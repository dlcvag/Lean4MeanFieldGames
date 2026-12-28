# Report for `MONOTONE-BROWDER-MINTY`: The Browder–Minty theorem

## Summary of work

1. **Proposals (`docs/proposals/MONOTONE-BROWDER-MINTY.md`)**:
   - Proposed readable statements, sources with numbering, printed page numbers, and canonical bibliography keys (`brezisFunctionalAnalysisSobolev2010`, `evansPartialDifferentialEquations2010`), and exact Lean signatures in namespace `AnalysisBase.Monotone` for all three required results:
     1. `Browder-Minty-Surjective` (`AnalysisBase.Monotone.browder_minty_surjective`)
     2. `Strictly-Monotone-Injective` (`AnalysisBase.Monotone.strictly_monotone_injective`)
     3. `Strongly-Monotone-Inverse-Lipschitz` (`AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz`)
   - Reused `IsMonotoneOperator`, `IsHemicontinuousOperator`, and `IsCoerciveOperator` from `lean/AnalysisBase/Spec/Monotone/Basic.lean` via `lean/AnalysisBase/Monotone/VariationalInequality.lean`, and introduced no new definitions.

2. **Proofs (`lean/AnalysisBase/Monotone/BrowderMinty.lean`)**:
   - `browder_minty_surjective`: proved from `exists_strong_vi` on `K = Set.univ` applied to the shifted operator `B v = A v - f`. Because `IsCoerciveOperator` uses the difference pairing `(A v - A v₀) (v - v₀) / ‖v‖`, shifting `A` by `f` leaves both monotonicity and coercivity invariant, and hemicontinuity follows by subtracting a constant functional. Testing the resulting variational inequality `0 ≤ (A u - f) (v - u)` at `v = u + w` and `v = u - w` yields `A u = f`.
   - `strictly_monotone_injective`: proved by contradiction from `0 < (A u - A v) (u - v)` for `u ≠ v`.
   - `strongly_monotone_inverse_lipschitz`: proved on a complete real inner product space `H` for `A : H → H` strongly monotone with constant `c > 0` (`c : ℝ≥0`) and `L`-Lipschitz (`LipschitzWith L A`). Injectivity and the lower bound `c * ‖u - v‖ ≤ ‖A u - A v‖` follow from Cauchy–Schwarz (`real_inner_le_norm`); surjectivity follows by applying Banach's contraction mapping theorem (`ContractingWith.fixedPoint`) to `T u = u - ρ • (A u - f)` with `ρ = c / (L^2 + c^2)`; and the two-sided inverse `B = (Equiv.ofBijective A hbij).symm` satisfies `LipschitzWith c⁻¹ B`.

## Verification

- `lake build AnalysisBase.Monotone.BrowderMinty check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Monotone.BrowderMinty`: passed.
- `python3 tools/mfg.py check`: passed.

## Uncertainties and surprises

- None. Because `IsCoerciveOperator` in `AnalysisBase.Spec.Monotone.Basic` subtracts `A v₀` in the numerator `(A v - A v₀) (v - v₀) / ‖v‖`, the coercivity of the shifted operator `v ↦ A v - f` is immediate by syntactic equality of differences (`sub_sub_sub_cancel_right`), making the reduction of `browder_minty_surjective` to `exists_strong_vi` especially direct.
