# FRIEDMAN-ADJOINT Report

## 1. Summary of Results Stated and Proved

Implemented `lean/AnalysisBase/FunctionalAnalysis/AdjointComplements.lean` (266 lines, `namespace AnalysisBase.FunctionalAnalysis`) and wrote `docs/proposals/FRIEDMAN-ADJOINT.md` covering the genuinely missing results from Section 4.13 of Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982; printed pp. 172–173, PDF p. 90, 0-indexed page 89):

1. **Theorem 4.13.3 (printed p. 172)** — `AnalysisBase.FunctionalAnalysis.second_adjoint_extends` (proposed note `Second-Adjoint-Extends-Operator`):
   - **Proved** over `𝕜` with `[RCLike 𝕜]` (`ℝ` or `ℂ`, matching Friedman's Chapter 4 standing convention on printed pp. 124 and 168) for arbitrary normed linear spaces `X` and `Y` (neither assumed complete) and `T : X →L[𝕜] Y`.
   - Shows that the second Banach adjoint `T** = (T.precomp 𝕜).precomp 𝕜` extends `T` along the canonical bidual embeddings `κ_X = NormedSpace.inclusionInDoubleDual 𝕜 X` and `κ_Y = NormedSpace.inclusionInDoubleDual 𝕜 Y` (`T** ∘L κ_X = κ_Y ∘L T`), and that when `X` is reflexive (`Function.Surjective κ_X`, without assuming `Y` reflexive), every `Φ ∈ X**` comes from a unique `x : X` satisfying `κ_X x = Φ` and `T** Φ = κ_Y (T x)`, with `Set.range T** = κ_Y '' Set.range T`.

2. **Theorem 4.13.4 (printed p. 173)** — `AnalysisBase.FunctionalAnalysis.bounded_inverse_iff_adjoint_bounded_inverse` (proposed note `Bounded-Inverse-Iff-Adjoint-Bounded-Inverse`):
   - **Proved** over `𝕜` with `[RCLike 𝕜]` for a Banach space `X` (`[CompleteSpace X]`), a normed linear space `Y` (completeness of `Y` is **not** assumed, matching Friedman's exact hypotheses), and `T : X →L[𝕜] Y`.
   - Shows that `T` admits a bounded two-sided linear inverse `S : Y →L[𝕜] X` (`S ∘L T = id_X` and `T ∘L S = id_Y`) if and only if `T* = T.precomp 𝕜` admits a bounded two-sided linear inverse `R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y` (`R ∘L T* = id_{Y*}` and `T* ∘L R = id_{X*}`), and characterizes `S.precomp 𝕜` as the unique bounded two-sided inverse of `T*` (`(T*)⁻¹ = (T⁻¹)*`).
   - Following Friedman's proof on printed p. 173, the converse uses `R* = R.precomp 𝕜` and Theorem 4.13.3 (`second_adjoint_extends`) to deduce the lower bound `‖x‖ ≤ ‖R*‖ * ‖T x‖` directly (without needing completeness of `Y` or the Open Mapping Theorem), hence injectivity and anti-Lipschitz closedness of `T.range` from `[CompleteSpace X]`, surjectivity of `T` by Hahn–Banach separation on the quotient `Y ⧸ T.range` (`exists_dual_vector`), and continuity of the inverse via `LinearMap.mkContinuous`.

## 2. What Mathlib or the Library Already Had (Dropped Result)

- **Theorem 4.13.5 (printed p. 173, $\overline{R_T} = N_{T^*}^\perp$)** — **Dropped** per the task notes:
  - Already proved on `main` for real normed spaces (`𝕜 = ℝ`) as `AnalysisBase.FunctionalAnalysis.orthogonalBilin_ker_precomp_eq_topologicalClosure_range` in `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:218` (alongside `ker_precomp_eq_orthogonalBilin_range` at `:205` and `annihilator_biorthogonal_closure` in `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean:234`).
- **Earlier results in Friedman Section 4.13 (outside this packet, checked during search):**
  -Note on `paper_registry/inventory/Friedman1982-classified.csv` rows 159–162: the inventory listed `ContinuousLinearMap.dualMap` and `ContinuousLinearEquiv.dualMap`, which do not exist under those names in pinned Mathlib `v4.35.0` (`LinearMap.dualMap` is for algebraic duals `Module.Dual`, whereas continuous dual transposes on `StrongDual` use `ContinuousLinearMap.precomp`). Neither Theorem 4.13.3 nor Theorem 4.13.4 was in Mathlib or `lean/`.

## 3. What Is Left Undone

Nothing from the task is left undone: Theorems 4.13.3 and 4.13.4 are stated and proved with zero `sorry`s, and Theorem 4.13.5 is dropped as already covered in `ClosedRange.lean`.

## 4. New Public Definitions Requiring Owner Approval

**None.** All public declarations in `AdjointComplements.lean` are theorems (`second_adjoint_extends` and `bounded_inverse_iff_adjoint_bounded_inverse`) stated entirely in terms of existing Mathlib definitions; the three helper lemmas (`precomp_comp_strongDual`, `precomp_id_strongDual`, `exists_strongDual_eq_zero_on_of_notMem`) are `private`.

## 5. Points of Uncertainty / Notes for the Owner

1. **Scalar field on dropped Theorem 4.13.5 (`ℝ` vs `RCLike 𝕜`) and standalone vault note:**
   `AnalysisBase.FunctionalAnalysis.orthogonalBilin_ker_precomp_eq_topologicalClosure_range` in `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:218` is stated over `ℝ` (following Brezis Chapters 1–10) and was not given its own proposed note in `docs/proposals/FA-CLOSED-RANGE.md` (where it served as a stepping stone to `closed_range_theorem`). We dropped Theorem 4.13.5 here as instructed in `TASK.md` to avoid creating a duplicate range-closure/annihilator theorem in a second module. If full complex-scalar coverage (`RCLike 𝕜`) or a standalone vault note for $\overline{R_T} = N_{T^*}^\perp$ is desired later, generalizing `orthogonalBilin_ker_precomp_eq_topologicalClosure_range` in `ClosedRange.lean` from `ℝ` to `RCLike 𝕜` would keep a single canonical declaration.
2. **Encoding of bounded inverses in Theorem 4.13.4:**
   We encoded "has a bounded inverse on $Y$" as `∃ S : Y →L[𝕜] X, S.comp T = ContinuousLinearMap.id 𝕜 X ∧ T.comp S = ContinuousLinearMap.id 𝕜 Y` (matching the right-inverse convention in `OpenMappingCorollaries.lean`) rather than `ContinuousLinearMap.IsInvertible` + `ContinuousLinearMap.inverse`, so that `(T⁻¹)* = (T*)⁻¹` is stated without `ContinuousLinearMap.inverse`'s junk value `0` outside invertible maps and without introducing extra upstream definitions beyond `ContinuousLinearMap`, `comp`, `id`, `precomp`, and `StrongDual`.

## 6. Verification

- `lake build AnalysisBase.FunctionalAnalysis.AdjointComplements check_axioms` — passed (0 errors, 0 linter warnings).
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.AdjointComplements` — `check_axioms: OK (6 declarations)`.
- `python3 tools/mfg.py check` — passed.
