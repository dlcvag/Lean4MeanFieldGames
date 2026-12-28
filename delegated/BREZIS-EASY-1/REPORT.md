# BREZIS-EASY-1 report

All eight results are proved; no `sorry`, no `axiom`. Each file compiles with `lake env lean`
without errors or warnings, and `#print axioms` (on scratch copies) shows only `propext`,
`Classical.choice`, `Quot.sound`. Namespace `AnalysisBase.FunctionalAnalysis`. Book pages were
checked in the PDF (offset 15) for 1.5, 4.25, 6.2 and 6.5.

| Brezis | Declaration | File |
|---|---|---|
| Cor 1.3 | `exists_dual_norm_eq_and_apply_eq_norm_sq` | HahnBanachBasics |
| Cor 1.4 | `isGreatest_abs_apply_closedUnitBall_dual` | HahnBanachBasics |
| Prop 1.5 | `isClosed_hyperplane_iff_continuous` | HahnBanachBasics |
| Prop 3.4 | `hasBasis_nhds_weakSpace` (helper `hasBasis_nhds_weakBilin`) | WeakNeighborhoods |
| Prop 3.12 | `hasBasis_nhds_weakDual` | WeakNeighborhoods |
| Thm 4.25 | `isCompact_closure_of_bounded_equicontinuous` | AscoliArzela |
| Cor 6.2 | `isCompact_closure_image_closedBall_of_tendsto_finiteRank` (helper `isCompactOperator_of_finiteDimensional_range`) | CompactOperatorBasics |
| Thm 6.5 | `isCompact_closedBall_iff_finiteDimensional` | CompactOperatorBasics |

Left out: nothing.

## Differences from the book's wording
- Cor 1.4: stated as `IsGreatest` of the set of values `|f x|`, `‖f‖ ≤ 1`, which says the
  supremum equals `‖x‖` and is attained, without a junk-valued `⨆`.
- Prop 1.5: the book assumes `f` not identically zero; the Lean statement drops this (it is
  true also for `f = 0`: both sides hold), so it is slightly stronger.
- Prop 3.4 and 3.12: the weak and weak-* spaces are Mathlib's `WeakSpace ℝ E` and
  `WeakDual ℝ E`; the basis is indexed by pairs (finite set, `ε > 0`), the sets are the book's.
- Thm 4.25: `C(K)` is `C(K, ℝ)` with sup norm (Mathlib's compact-space metric); "uniformly
  equicontinuous" is written out as the book's (21).
- Cor 6.2: the book has `E`, `F` Banach and `T ∈ K(E,F)`, meaning `T(B_E)` has compact closure.
  The Lean statement has `F` Banach (`CompleteSpace F`, needed) and `E` merely normed (more
  general), and concludes with the closure statement itself; finite rank is
  `FiniteDimensional ℝ (range)`; the convergence is `‖Tn n - T‖ → 0`.
- Thm 6.5: the book states only the implication "compact ball implies finite-dimensional"
  (the converse is standard, Heine-Borel); the Lean statement is the iff.

## Mathlib already had
Cor 1.3/1.4: `exists_dual_vector''`. Prop 1.5: `LinearMap.continuous_iff_isClosed_ker`. Prop 3.4/3.12:
`LinearMap.weakBilin_withSeminorms`, `WithSeminorms.hasBasis_ball`. Thm 4.25:
`BoundedContinuousFunction.arzela_ascoli₂`. Cor 6.2: `isCompactOperator_of_tendsto`. Thm 6.5:
`FiniteDimensional.of_isCompact_closedBall₀`. The proofs here are short adaptations to the
book's form, none copied from Mathlib.
