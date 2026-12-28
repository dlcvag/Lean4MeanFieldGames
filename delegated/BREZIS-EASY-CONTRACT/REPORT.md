# Report: `BREZIS-EASY-CONTRACT`

## Summary

Created the public contracts (17 vault notes and 8 challenge `.lean`/`.json` pairs) for the seventeen Brezis results from `BREZIS-EASY-1`, `BREZIS-EASY-2`, and `BREZIS-EASY-3` whose Lean signatures depend only on Mathlib, and left out the 3 modules (5 notes) whose signatures reference definitions (`conv`, `IsSolution`, `numericalRange`) currently living outside `Spec/` and `Interface/`. No files under `lean/` were modified.

## Notes and challenges written

1. `Challenges/AnalysisBase/FunctionalAnalysis/HahnBanachBasics.{lean,json}` (`solution_module`: `AnalysisBase.FunctionalAnalysis.HahnBanachBasics`)
   - `vault/AnalysisBase/FunctionalAnalysis/Norming-Functional.md` -> `AnalysisBase.FunctionalAnalysis.exists_dual_norm_eq_and_apply_eq_norm_sq` (Brezis, Corollary 1.3, printed p. 3)
   - `vault/AnalysisBase/FunctionalAnalysis/Norm-As-Maximum-Over-Dual-Ball.md` -> `AnalysisBase.FunctionalAnalysis.isGreatest_abs_apply_closedUnitBall_dual` (Brezis, Corollary 1.4, printed p. 4)
   - `vault/AnalysisBase/FunctionalAnalysis/Closed-Hyperplane-Iff-Continuous.md` -> `AnalysisBase.FunctionalAnalysis.isClosed_hyperplane_iff_continuous` (Brezis, Proposition 1.5, printed p. 5)
2. `Challenges/AnalysisBase/FunctionalAnalysis/WeakNeighborhoods.{lean,json}` (`solution_module`: `AnalysisBase.FunctionalAnalysis.WeakNeighborhoods`)
   - `vault/AnalysisBase/FunctionalAnalysis/Weak-Neighborhood-Basis.md` -> `AnalysisBase.FunctionalAnalysis.hasBasis_nhds_weakSpace` (Brezis, Proposition 3.4, printed p. 57)
   - `vault/AnalysisBase/FunctionalAnalysis/Weak-Star-Neighborhood-Basis.md` -> `AnalysisBase.FunctionalAnalysis.hasBasis_nhds_weakDual` (Brezis, Proposition 3.12, printed p. 63)
3. `Challenges/AnalysisBase/FunctionalAnalysis/AscoliArzela.{lean,json}` (`solution_module`: `AnalysisBase.FunctionalAnalysis.AscoliArzela`)
   - `vault/AnalysisBase/FunctionalAnalysis/Ascoli-Arzela.md` -> `AnalysisBase.FunctionalAnalysis.isCompact_closure_of_bounded_equicontinuous` (Brezis, Theorem 4.25, printed p. 111)
4. `Challenges/AnalysisBase/FunctionalAnalysis/CompactOperatorBasics.{lean,json}` (`solution_module`: `AnalysisBase.FunctionalAnalysis.CompactOperatorBasics`)
   - `vault/AnalysisBase/FunctionalAnalysis/Limit-Of-Finite-Rank-Is-Compact.md` -> `AnalysisBase.FunctionalAnalysis.isCompact_closure_image_closedBall_of_tendsto_finiteRank` (Brezis, Corollary 6.2, printed p. 157)
   - `vault/AnalysisBase/FunctionalAnalysis/Riesz-Compact-Ball-Theorem.md` -> `AnalysisBase.FunctionalAnalysis.isCompact_closedBall_iff_finiteDimensional` (Brezis, Theorem 6.5, printed p. 160)
5. `Challenges/AnalysisBase/FunctionalAnalysis/ComplexHilbert.{lean,json}` (`solution_module`: `AnalysisBase.FunctionalAnalysis.ComplexHilbert`)
   - `vault/AnalysisBase/FunctionalAnalysis/Projection-Onto-Convex-Set-Complex.md` -> `AnalysisBase.FunctionalAnalysis.exists_unique_norm_sub_eq_iInf_complex` (Brezis, Proposition 11.26, printed pp. 364--365)
   - `vault/AnalysisBase/FunctionalAnalysis/Lax-Milgram-Complex-Coercive-Modulus.md` -> `AnalysisBase.FunctionalAnalysis.bijective_of_norm_inner_ge` (Brezis, Proposition 11.29, printed p. 365)
6. `Challenges/AnalysisBase/FunctionalAnalysis/SpectrumBasics.{lean,json}` (`solution_module`: `AnalysisBase.FunctionalAnalysis.SpectrumBasics`)
   - `vault/AnalysisBase/FunctionalAnalysis/Spectral-Mapping-Eigenvalues.md` -> `AnalysisBase.FunctionalAnalysis.eigenvalues_aeval_eq` (Brezis, Proposition 11.32, equation (21), printed p. 367; records the non-constant degree requirement `0 < Q.natDegree` and shift counterexample for constant `Q`)
   - `vault/AnalysisBase/FunctionalAnalysis/Spectral-Mapping-Spectrum.md` -> `AnalysisBase.FunctionalAnalysis.spectrum_aeval_eq` (Brezis, Proposition 11.32, equation (22), printed p. 367)
   - `vault/AnalysisBase/FunctionalAnalysis/Isometry-Eigenvalues-On-Circle.md` -> `AnalysisBase.FunctionalAnalysis.eigenvalues_subset_sphere_of_isometry` (Brezis, Proposition 11.37, first assertion, printed p. 370)
   - `vault/AnalysisBase/FunctionalAnalysis/Unitary-Spectrum-On-Circle.md` -> `AnalysisBase.FunctionalAnalysis.spectrum_subset_sphere_of_unitary` (Brezis, Proposition 11.37, second assertion, printed p. 370)
   - `vault/AnalysisBase/FunctionalAnalysis/Isometry-Spectrum-Closed-Disc.md` -> `AnalysisBase.FunctionalAnalysis.spectrum_eq_closedBall_of_isometry` (Brezis, Proposition 11.37, third assertion, printed p. 370)
7. `Challenges/AnalysisBase/FunctionalAnalysis/HilbertBasisCountable.{lean,json}` (`solution_module`: `AnalysisBase.FunctionalAnalysis.HilbertBasisCountable`)
   - `vault/AnalysisBase/FunctionalAnalysis/Hilbert-Basis-Countable.md` -> `AnalysisBase.FunctionalAnalysis.exists_countable_orthonormal_basis` (Brezis, Theorem 5.11, printed p. 143)
8. `Challenges/AnalysisBase/FunctionalAnalysis/CompactNormal.{lean,json}` (`solution_module`: `AnalysisBase.FunctionalAnalysis.CompactNormal`)
   - `vault/AnalysisBase/FunctionalAnalysis/Compact-Normal-Hilbert-Basis.md` -> `AnalysisBase.FunctionalAnalysis.exists_countable_hilbertBasis_eigenvectors` (Brezis, Proposition 11.36, printed p. 369)

## Results omitted (definitions outside `Spec/` and `Interface/`)

Per the task instructions, challenges may import only Mathlib, `Spec/`, and `Interface/`, and definitions may not be moved or copied here. The following three modules and five candidate notes were left out so their local definitions can be moved to `Spec/` (with definition notes) first:

1. **`lean/AnalysisBase/Lp/ConvolutionDerivatives.lean`** — defines `AnalysisBase.Lp.conv` (line 30) outside `Spec/`.
   - Omitted challenge: `Challenges/AnalysisBase/Lp/ConvolutionDerivatives.{lean,json}`
   - Omitted notes:
     - `vault/AnalysisBase/Lp/Convolution-Smooth.md` (`AnalysisBase.Lp.contDiff_conv`, Brezis Proposition 4.20, printed p. 107)
     - `vault/AnalysisBase/Lp/Convolution-Derivative-Formula.md` (`AnalysisBase.Lp.fderiv_conv_apply` and `AnalysisBase.Lp.iteratedFDeriv_conv`, Brezis Proposition 4.20, printed p. 107)
2. **`lean/AnalysisBase/FunctionalAnalysis/GlobalCauchyLipschitz.lean`** — defines `AnalysisBase.FunctionalAnalysis.IsSolution` (line 176) outside `Spec/`.
   - Omitted challenge: `Challenges/AnalysisBase/FunctionalAnalysis/GlobalCauchyLipschitz.{lean,json}`
   - Omitted note:
     - `vault/AnalysisBase/FunctionalAnalysis/Cauchy-Lipschitz-Picard-Global.md` (`AnalysisBase.FunctionalAnalysis.exists_unique_solution_of_lipschitz`, Brezis Theorem 7.3, printed p. 183)
3. **`lean/AnalysisBase/FunctionalAnalysis/NumericalRange.lean`** — defines `AnalysisBase.FunctionalAnalysis.numericalRange` (line 41) outside `Spec/`.
   - Omitted challenge: `Challenges/AnalysisBase/FunctionalAnalysis/NumericalRange.{lean,json}`
   - Omitted notes:
     - `vault/AnalysisBase/FunctionalAnalysis/Numerical-Range-Resolvent-Bound.md` (`AnalysisBase.FunctionalAnalysis.exists_inverse_norm_le_of_infDist_pos`, Brezis Proposition 11.33, printed pp. 367--368)
     - `vault/AnalysisBase/FunctionalAnalysis/Spectrum-In-Closure-Numerical-Range.md` (`AnalysisBase.FunctionalAnalysis.not_bijective_subset_closure_numericalRange` and `AnalysisBase.FunctionalAnalysis.spectrum_subset_closure_numericalRange`, Brezis Proposition 11.33, printed pp. 367--368)
   - Fidelity point to carry over once `numericalRange` is in `Spec/`: `NumericalRange.lean` proves Proposition 11.33 without its final clause, the convexity of the numerical range $W(T)$ (Toeplitz--Hausdorff, proved separately in `BREZIS-COMPLEMENTS-2`).

## Challenge modules built

Built sequentially, one at a time, with `lake build <module>` (without compiling `lean/` or running `mfg.py check` / `mfg.py refresh`):

- `Challenges.AnalysisBase.FunctionalAnalysis.HahnBanachBasics`
- `Challenges.AnalysisBase.FunctionalAnalysis.WeakNeighborhoods`
- `Challenges.AnalysisBase.FunctionalAnalysis.AscoliArzela`
- `Challenges.AnalysisBase.FunctionalAnalysis.CompactOperatorBasics`
- `Challenges.AnalysisBase.FunctionalAnalysis.ComplexHilbert`
- `Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics`
- `Challenges.AnalysisBase.FunctionalAnalysis.HilbertBasisCountable`
- `Challenges.AnalysisBase.FunctionalAnalysis.CompactNormal`

All 8 compiled cleanly, and all 17 target signatures were verified token-for-token against their solution modules along with `book.check_statement`, `mfg.import_problems`, and `mfg.source_problems`.

## Uncertainties and surprises

1. **Two public theorems in `CompactNormal.lean`.** `CompactNormal.lean` exports both `exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_normal` (dropping separability) and `exists_countable_hilbertBasis_eigenvectors` (Brezis Proposition 11.36's exact statement with `[TopologicalSpace.SeparableSpace H]` and `[Countable ι]`), while `packet.toml` allocates a single note `Compact-Normal-Hilbert-Basis.md`. Following the one-theorem-per-note convention across `vault/AnalysisBase/FunctionalAnalysis/`, the note and challenge target `exists_countable_hilbertBasis_eigenvectors` and mention the unseparable theorem in `Fidelity`.
2. **`coherence.py` check on notes without `task`.** `TASK.md` specifies `no task field` in the front matter of these proof-first notes, and `tasks/` is outside `allowed_paths`. Note that `tools/coherence.py` lines 251--252 currently check `if not task: problems.append("a stated target has no task")` inside `elif challenge or task:` even when `evidence == "proof checked"`; landing proof-first notes that carry `challenge` without `task` will require either restricting that check to `if evidence == "stated" and not task:` or adding task records on `main`.
