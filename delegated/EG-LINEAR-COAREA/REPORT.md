# Report: `EG-LINEAR-COAREA`

## Summary

Stated and proved Evans–Gariepy Lemma 3.4 (Section 3.4.1, printed p. 126, PDF p. 141) — both part
(i) (Lebesgue measurability of the linear coarea slice-measure map) and part (ii) (the coarea
formula for linear maps) — in `lean/AnalysisBase/Lp/LinearCoarea.lean` (`namespace AnalysisBase.Lp`),
and wrote the corresponding note proposals and exact Lean signatures in
`docs/proposals/EG-LINEAR-COAREA.md`.

## What was stated and proved

In `lean/AnalysisBase/Lp/LinearCoarea.lean`:

1. **`aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton`** (proposed note
   `Linear-Coarea-Slice-Measurable`; Lemma 3.4(i), printed p. 126):
   For a linear map `L : E →ₗ[ℝ] F` between finite-dimensional real inner product spaces (equipped
   with their Borel `σ`-algebras and canonical Lebesgue `volume`) with `finrank ℝ F ≤ finrank ℝ E`,
   and a `volume`-null-measurable set `A ⊆ E` (`NullMeasurableSet A volume`), the slice-measure map
   `fun y : F => μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y})` is `AEMeasurable … volume`.
2. **`lintegral_euclideanHausdorffMeasure_inter_preimage_singleton`** (proposed note
   `Linear-Coarea-Formula`; Lemma 3.4(ii), printed p. 126):
   Under the same hypotheses,
   `∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y}) ∂volume = ENNReal.ofReal (Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))) * volume A`.
3. **`lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_polar`** (proposed note
   `Linear-Coarea-Formula-Polar`; Lemma 3.4(ii) with Definition 3.4(ii), printed pp. 111, 126):
   Direct polar-factorization form with factor `ENNReal.ofReal |LinearMap.det S|` whenever
   `L = S ∘ₗ adjoint O` with `adjoint O ∘ₗ O = LinearMap.id` and `S.IsSymmetric` (matching
   `AnalysisBase.Lp.JacobianAdjoint` and `AnalysisBase.Lp.LinearJacobian`).
4. **`aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace`** and
   **`lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace`** (proposed notes
   `Linear-Coarea-Slice-Measurable-Euclidean` and `Linear-Coarea-Formula-Euclidean`):
   Explicit specializations to `L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)` with
   `m ≤ n` and `μHE[n - m]`.

### Proof outline

Using `exists_polar_decomposition_of_finrank_ge` (`AnalysisBase.Lp.PolarDecomposition`), write
`L = S ∘ₗ adjoint O` with `S : F →ₗ[ℝ] F` symmetric and `O : F →ₗ[ℝ] E` satisfying
`adjoint O ∘ₗ O = LinearMap.id`.
- **Rank-deficient case (`LinearMap.det S = 0`):** `LinearMap.range S < ⊤`, so
  `volume (LinearMap.range S : Set F) = 0` (`Measure.addHaar_submodule`). Since `Set.range L` lies
  in `LinearMap.range S`, `A ∩ L ⁻¹' {y} = ∅` for `volume`-a.e. `y : F`, making the slice function
  `volume`-a.e. zero (hence `AEMeasurable`) with integral `0 = ENNReal.ofReal |0| * volume A`
  (including when `volume A = ⊤`).
- **Surjective case (`LinearMap.det S ≠ 0`):** Letting `K := LinearMap.ker (adjoint O)`, the map
  `(y, w) ↦ O y + w` gives a `LinearIsometryEquiv` `WithLp 2 (F × K) ≃ₗᵢ[ℝ] E`, hence a
  `MeasurePreserving` equivalence `e : F × K ≃ᵐ E` for `volume.prod volume` and `volume` with
  `finrank ℝ K = finrank ℝ E - finrank ℝ F`. For each `y : F`, `w ↦ O y + w` is an isometry from
  `K` onto `(adjoint O) ⁻¹' {y}` sending `Prod.mk y ⁻¹' (e ⁻¹' A)` onto `A ∩ (adjoint O) ⁻¹' {y}`,
  so `Isometry.euclideanHausdorffMeasure_image` and
  `InnerProductSpace.euclideanHausdorffMeasure_eq_volume` identify the `μHE` slice measure with
  `volume (Prod.mk y ⁻¹' (e ⁻¹' A))`. Null-measurability of `e ⁻¹' A` and `Measure.prod_apply₀`
  give `AEMeasurable` and the integral `volume A` for `adjoint O`; composing with the invertible
  linear map `S` via `LinearMap.quasiMeasurePreserving` and
  `Measure.map_linearMap_addHaar_eq_smul_addHaar` yields `AEMeasurable` and the factor
  `|LinearMap.det S| = Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))` (by
  `abs_det_sq_eq_det_comp_adjoint`).

## What Mathlib and the library already had

- **Mathlib:**
  - `MeasureTheory.Measure.euclideanHausdorffMeasure` (`μHE[d]`,
    `Mathlib/Geometry/Euclidean/Volume/Measure.lean`), normalized so that
    `μHE[d] = volume` on `EuclideanSpace ℝ (Fin d)` (`EuclideanSpace.euclideanHausdorffMeasure_eq_volume`,
    `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`), together with
    `Isometry.euclideanHausdorffMeasure_image` and affine cross-section slicing
    `AffineSubspace.euclideanHausdorffMeasure_eq_lintegral` (for Borel sets along a single affine
    subspace, without a linear map `L` or coarea Jacobian).
  - `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`
    (`Mathlib/Analysis/InnerProductSpace/NormDet.lean`, Evans–Gariepy Lemma 3.1, the linear *area*
    formula for `dim U ≤ dim V`), but no linear *coarea* formula.
  - `Measure.prod_apply₀`, `measurable_measure_prodMk_left`, `Measure.addHaar_submodule`,
    `Measure.map_linearMap_addHaar_eq_smul_addHaar`, `LinearMap.quasiMeasurePreserving`,
    `LinearIsometryEquiv.measurePreserving`, and `WithLp.volume_preserving_symm_measurableEquiv_toLp_prod`.
- **Lean4MFG library (`lean/AnalysisBase/`):**
  - `exists_polar_decomposition_of_finrank_ge` (`AnalysisBase.Lp.PolarDecomposition`),
    `abs_det_sq_eq_det_comp_adjoint` (`AnalysisBase.Lp.JacobianAdjoint`), and
    `exists_polar_decomposition_abs_det_sq_of_finrank_ge` (`AnalysisBase.Lp.LinearJacobian`).
  - `bv_coarea_formula` (`AnalysisBase.BoundedVariation.Coarea`, Evans–Gariepy Theorem 5.9, the
    scalar BV coarea formula using perimeters).
  - Neither Mathlib, TauCeti, nor `lean/` had Lemma 3.4 (the linear coarea formula).

## What is left out

Nothing from this task was left out.

## New definitions requiring owner approval

**None.** All statements are expressed using existing Mathlib declarations
(`MeasureTheory.Measure.euclideanHausdorffMeasure`, `MeasureTheory.NullMeasurableSet`,
`MeasureTheory.AEMeasurable`, `MeasureTheory.lintegral`, `MeasureTheory.volume`, `Real.sqrt`,
`LinearMap.det`, `LinearMap.adjoint`).

## Mathematical fidelity notes and uncertainties

1. **`μHE[d]` vs `μH[d]`:** Mathlib's `μH[d]` (`HausdorffBasics.lean` covers only `s = 0`, `s > n`,
   and vanishing content, where constant factors cancel) omits Evans–Gariepy's ball-volume factor
   `α(d) / 2^d`, so the linear coarea identity with `μH[n - m]` would be false for `n - m ≥ 2`.
   Mathlib's `μHE[d]` scales `μH[d]` by `addHaarScalarFactor volume μH[d]` so that `μHE[d] = volume`
   on `ℝ^d`, matching Evans–Gariepy's `H^d` (Theorem 2.5, p. 91) on every subset of Euclidean space
   and matching Mathlib's formalization of Lemma 3.1 (`NormDet.lean`).
2. **`AEMeasurable` vs Borel `Measurable`:** As explained in `docs/proposals/EG-LINEAR-COAREA.md`,
   Borel `Measurable` for the slice map fails in general when `0 < rank L < m` even for Borel `A`
   (analytic non-Borel projections inside `range L`), whereas Evans–Gariepy's `ℒᵐ`-measurability is
   completed Lebesgue measurability (`AEMeasurable … volume`), which holds unconditionally for all
   `NullMeasurableSet A volume`.
3. **No open mathematical uncertainties:** All dimension endpoints (`0 ≤ m ≤ n`, including `m = 0`
   and `m = n`), rank-deficient maps (`rank L < m`), and infinite-measure sets (`volume A = ⊤`) are
   covered without extra hypotheses.

## Verification

- `lake build AnalysisBase.Lp.LinearCoarea check_axioms`: passed (`Build completed successfully`,
  zero warnings in `LinearCoarea.lean` apart from the standard `imports Mathlib` module-system
  notice).
- `lake exe check_axioms AnalysisBase.Lp.LinearCoarea`: `check_axioms: OK (35 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6852 declarations in 273 modules)`,
  `check_axioms: OK (6852 declarations)`, `coherence: 430 notes, 0 problems`).
- Verified character-for-character agreement between all five public theorem signatures in
  `lean/AnalysisBase/Lp/LinearCoarea.lean` and `docs/proposals/EG-LINEAR-COAREA.md`.
