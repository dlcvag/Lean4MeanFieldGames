# Report: FRIEDMAN-POSITIVE-OPERATORS

## Summary of what was stated and proved

All three requested results from Friedman, *Foundations of Modern Analysis* (`friedmanFoundationsModernAnalysis1982`, Dover 1982), Section 6.6 (printed pp. 221–223), were stated in `docs/proposals/FRIEDMAN-POSITIVE-OPERATORS.md` and proved in `lean/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean` with exact matching Lean signatures, no `sorry`, and no extra axioms:

1. **`exists_real_polynomial_tendsto_sum_sq`** (Lemma 6.6.1, pp. 221–222; proposed note `Positive-Operator-Series-Of-Squares`):
   For any bounded positive operator `A : H →L[𝕜] H` (`A.IsPositive`) on a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`), there exists a sequence of real polynomials `p : ℕ → ℝ[X]` such that `∑ n ∈ Finset.range N, (aeval A ((p n).map (algebraMap ℝ 𝕜)) ^ 2) x` converges to `A x` as `N → ∞` for every `x ∈ H`. Proved via Friedman's polynomial iteration $q_0(X) = \|A\|^{-1} X$, $q_{n+1} = q_n - q_n^2$, $p_n = \sqrt{\|A\|}\, q_n$ for $A \ne 0$ (and $p_n = 0$ for $A = 0$).
2. **`isPositive_mul_of_commute`** (Corollary 6.6.2, p. 222; proposed note `Positive-Product-Of-Commuting-Positive`):
   For commuting bounded positive operators `A, B : H →L[𝕜] H` (`A.IsPositive`, `B.IsPositive`, `Commute A B`), the product `A * B` is positive (`(A * B).IsPositive`). Proved from `exists_real_polynomial_tendsto_sum_sq` by passing to the limit in $\operatorname{re}\langle B A_n^2 x, x \rangle = \operatorname{re}\langle B A_n x, A_n x \rangle \ge 0$.
3. **`exists_isSelfAdjoint_tendsto_of_monotone_commute`** (Corollary 6.6.3, p. 223; proposed note `Vigier-Monotone-Self-Adjoint-Convergence`):
   Vigier's theorem for a monotone-increasing sequence `A : ℕ → H →L[𝕜] H` (`Monotone A`) of pairwise commuting bounded self-adjoint operators (`∀ n, IsSelfAdjoint (A n)`, `∀ m n, Commute (A m) (A n)`) bounded above (`∀ n, A n ≤ B`) by a commuting bounded self-adjoint operator `B` (`IsSelfAdjoint B`, `∀ n, Commute B (A n)`), asserting the existence of a bounded self-adjoint operator `L : H →L[𝕜] H` such that `∀ x : H, Tendsto (fun n => A n x) atTop (𝓝 (L x))`. Proved via `isPositive_mul_of_commute` applied to $T_n = B - A_n$ and Mathlib's Banach–Steinhaus pointwise limit constructor `continuousLinearMapOfTendsto`.

## What Mathlib and the library already had

- **Positivity and Loewner order (`Mathlib/Analysis/InnerProductSpace/Positive.lean`)**:
  Mathlib provides `ContinuousLinearMap.IsPositive` over `[RCLike 𝕜]`, characterized for complete `H` by `ContinuousLinearMap.isPositive_def'` (`IsSelfAdjoint T ∧ ∀ x, 0 ≤ T.reApplyInnerSelf x`), conjugation `ContinuousLinearMap.IsPositive.adjoint_conj`, and the Loewner partial order `instLoewnerPartialOrder` (`f ≤ g ↔ (g - f).IsPositive`).
- **C*-algebra product of commuting positive elements (`Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Instances.lean`, `Mathlib/Analysis/InnerProductSpace/StarOrder.lean`)**:
  Mathlib has `Commute.mul_nonneg` for unital/non-unital C*-algebras with `[StarOrderedRing A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]`. However, `Mathlib.Analysis.InnerProductSpace.StarOrder` instantiates `StarOrderedRing (H →L[𝕜] H)` only for `𝕜 = ℂ` (noting that the real continuous functional calculus instance on `H →L[𝕜] H` is currently only registered for `ℂ`). Thus `isPositive_mul_of_commute` over `[RCLike 𝕜]` is new for real Hilbert spaces (`𝕜 = ℝ`) as well as providing the direct `ContinuousLinearMap.IsPositive` interface.
- **Banach–Steinhaus pointwise operator limit (`Mathlib/Analysis/LocallyConvex/Barrelled.lean`)**:
  Mathlib provides `continuousLinearMapOfTendsto`, which constructs the continuous linear limit operator `L : H →L[𝕜] H` from pointwise convergence `A n x → g x`.
- **Neither Mathlib nor `lean/`** contained Friedman's Lemma 6.6.1 (`exists_real_polynomial_tendsto_sum_sq`) or Vigier's theorem (`exists_isSelfAdjoint_tendsto_of_monotone_commute`).

## What is left

Nothing from the task packet was left out; all three results are stated and proved.

## New public definitions

None (`friedmanIterPoly` is `private` to `PositiveOperators.lean`). No owner approval for new definitions is required.

## Notes and design points for review

- **Explicit self-adjointness hypotheses in Corollary 6.6.3**: Mathlib defines `f ≤ g` on `H →L[𝕜] H` as `(g - f).IsPositive`, without requiring `f` or `g` individually to be self-adjoint (for instance, `i • 1 ≤ i • 1` holds on a complex Hilbert space). Keeping Friedman's explicit hypotheses `∀ n, IsSelfAdjoint (A n)` and `IsSelfAdjoint B` avoids that trap and ensures the strong limit `L` is self-adjoint.
- **Commutativity in Vigier's theorem**: Vigier's theorem is also true without pairwise commutativity (via generalized Cauchy–Schwarz for positive forms and Rayleigh operator-norm bounds). We stated Friedman's exact commuting version in `exists_isSelfAdjoint_tendsto_of_monotone_commute` to match Corollary 6.6.3 and the task specification without altering the source's hypotheses.
