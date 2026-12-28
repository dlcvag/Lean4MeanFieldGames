# Fidelity comparison: Linear-Coarea-Slice-Measurable-Euclidean

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Evans–Gariepy Theorem 3.10 (§3.4.2 pp.134–135) and the measurable slices in its coarea integral: n≥m, L:Rⁿ→Rᵐ linear, A Lebesgue measurable, y↦Hⁿ⁻ᵐ(A∩L⁻¹{y}) Lebesgue measurable up to a null set. No surjectivity or finite-volume hypothesis. Completion-measurability, not necessarily Borel measurability, is what the source integral requires. Singular L is handled by its null image; surjective L by orthogonal coordinates and Fubini.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| n : ℕ | standing | Ambient dimension. |
| m : ℕ | standing | Target dimension. |
| hmn : m ≤ n | standing | Standing assumption of Evans–Gariepy §3.4. |
| L : ℝⁿ →ₗ[ℝ] ℝᵐ | source | Arbitrary linear map in Lemma 3.4; not assumed onto. |
| A : Set ℝⁿ | source | Arbitrary source-measurable set. |
| hA : NullMeasurableSet A volume | source | Lebesgue completion measurability, not only Borel measurability. |
| y : ℝᵐ in the slice function | source | All codomain fiber labels. |

## Comparison and checks

After the initial coarea reconstruction, the precise citation was checked: Evans–Gariepy Lemma 3.4(i), printed p.126, explicitly states this measurability claim, under §3.4's standing n≥m. Its proof separates rank-deficient maps (zero slices off a null image), projection (Fubini), and the surjective polar-decomposition case. Thus this is not merely an inference that an integral ought to have a measurable integrand.

Note → Lean: `AnalysisBase/Lp/LinearCoarea.lean:256` and `Challenges/AnalysisBase/Lp/LinearCoarea.lean:53` have the same binders and conclusion. `AEMeasurable (fun y => μHE[n-m] (A ∩ L ⁻¹' {y})) volume` is exactly Lebesgue-measurability modulo null sets for the ENNReal-valued slice size. Natural subtraction agrees with n−m because hmn is present. The ambient/codomain are `EuclideanSpace ℝ (Fin n/m)` with standard volume. No project-defined bundle or opaque predicate is used.

Definition check: Mathlib's `Geometry/Euclidean/Volume/Measure.lean:68` normalizes `μHE[k]` by its Haar scalar factor so it equals Lebesgue measure on k-dimensional Euclidean spaces. This is the source's Euclidean Hausdorff normalization. `NullMeasurableSet` includes the completed Lebesgue measurable sets, and `AEMeasurable` supplies a Borel measurable representative equal a.e.; it does not improperly demand the raw slice function be Borel everywhere.

Constants/witnesses: a measurable representative and its exceptional null set may depend on L,A,n,m. Neither the source nor Lean asks for a common exceptional set for all A or L. There are no uniform numerical constants or finite-measure assumptions.

Independent check: in orthogonal coordinates a surjective L is an invertible codomain linear map after projection. Fubini gives the slice-measurability statement for completed measurable A, and linear changes of variables preserve null sets. If rank L<m, the function is zero outside the null subspace range L, regardless of values on that subspace. The dimensions m=0 or m=n work: for m=0 the codomain is one point; for an invertible square L the fibers are singletons and μHE[0] counts them.

Vacuity/junk: projections and every Borel box give nonzero slices. No integral, derivative or division fallback occurs in this conclusion. Rank deficiency makes slices zero almost everywhere for the mathematically correct reason, not a false hypothesis. The conclusion is the complete measurability part of the cited linear lemma. No L¹ compactness, L∞ duality or support-density trap is involved.

Verdict: PASS

## Mechanical checks

`python3 tools/mfg.py coherence` printed no warning for this target, including no argument-free `Prop` warning. Its two errors are stale generated book editions; its task warnings are unrelated. No book, note, declaration or record was changed. This audit does not claim a fresh build or kernel replay.
