# Report: `PHO-P-HARMONIC-BASICS`

Clean room: I did not consult na0b/phigherorder-lean in any form.

## Summary of what was stated and proved

All definitions and all five requested result groups were stated and proved with zero `sorry` in `lean/PDEBase/Elliptic/PHarmonic.lean` (861 lines, max 100 columns; namespace `PDEBase.Elliptic`), with full note proposals and exact verbatim Lean signatures in `docs/proposals/PHO-P-HARMONIC-BASICS.md`:

0. **Definitions, weak-gradient uniqueness, and flux integrability:**
   - `HasWeakGradOn` (weak gradient via `AnalysisBase.Sobolev.OpenWeak.HasWeakDerivOn` composed with the Riesz identification `InnerProductSpace.toDual ℝ E`), plus `HasWeakGradOn.locallyIntegrableOn_grad`, `HasWeakGradOn.unique`, `HasWeakGradOn.unique_restrict`, and `hasWeakGradOn_of_contDiffOn` (`C¹` functions have classical `∇ u` as weak gradient).
   - `IsPHarmonic` (structure pairing `hasWeakGrad : HasWeakGradOn Ω u g`, `locallyIntegrableOn_norm_rpow : LocallyIntegrableOn (fun x => ‖g x‖ ^ p) Ω volume`, and `integral_pFlux_inner_gradient_eq_zero`, intentionally without assuming continuity of `u`) and existential `IsPHarmonicFun` (`∃ g, IsPHarmonic p Ω u g`), plus `IsPHarmonic.isPHarmonicFun`, `IsPHarmonic.weakGrad_unique`, `IsPHarmonic.locallyIntegrableOn_pFlux` (`1 < p`), and `IsPHarmonic.integrableOn_inner_pFlux_gradient` (`1 < p`, confirming non-vacuity of the integral for every `IsTestOn Ω φ`).
   - **Justification for `OpenWeak.HasWeakDerivOn` over TauCeti's `W1p`:** `OpenWeak` defines weak derivatives directly against `IsTestOn U φ` (`ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U`) on arbitrary open subsets of any finite-dimensional real normed space, matching the library's existing weak PDE modules (`OpenClassicalWeak.lean`, `DiffeoPullbackWeak.lean`). Using it keeps `PHarmonic.lean` purely inside `PDEBase` with zero TauCeti dependency, avoids duplicating an interface wrapper in `PDEBase.Interface`, and avoids restricting `p` until continuity of `pFlux` at `0` is needed.
1. **Non-vacuity:** `isPHarmonic_affine`, `isPHarmonicFun_affine` (`x ↦ ⟪a, x⟫ + b` has weak gradient `fun _ => a` on every open set `Ω`), and `isPHarmonic_const`.
2. **Locality:** `IsPHarmonic.mono`, `IsPHarmonicFun.mono` (restriction to `Ω' ⊆ Ω` with `Ω` open), `IsPHarmonic.congr`, `IsPHarmonicFun.congr` (invariance under a.e. modifications of `u` and `g` on `Ω`), and `IsPHarmonic.congr_eqOn`, `IsPHarmonicFun.congr_eqOn`.
3. **Gluing:** `IsPHarmonic.iUnion_of_monotone` (increasing open union `⋃ k, Ω k`), `IsPHarmonic.iUnion` (arbitrary open cover `⋃ i, Ω i` with common weak gradient for `1 < p`, via a Mathlib `SmoothPartitionOfUnity` subordinate to a finite subcover of `tsupport φ`), and `IsPHarmonicFun.iUnion` (arbitrary open cover for `IsPHarmonicFun` with `1 < p`, pasting local weak gradients over a countable subcover `TopologicalSpace.isOpen_iUnion_countable` using `HasWeakGradOn.unique` on pairwise intersections).
4. **Invariances:** `pFlux_smul`, `pFlux_linearIsometryEquiv`, `IsPHarmonic.affine_value`, `IsPHarmonicFun.affine_value` (`x ↦ a * u x + b` with weak gradient `a • g`), unified `IsPHarmonic.comp_similarity` (`x ↦ x₀ + r • L x` with `r ≠ 0`, `L : E ≃ₗᵢ[ℝ] E`), and corollaries `comp_add_left`, `comp_dilation`, `comp_linearIsometryEquiv` (and `IsPHarmonicFun` versions).
5. **Classical `C¹` and `C²` cases:** `IsPHarmonic.ae_eq_gradient_of_contDiffOn`, `IsPHarmonic.of_contDiffOn_one`, the integration-by-parts identity `setIntegral_inner_gradient_eq_neg_divergence` (on arbitrary finite-dimensional `E` via `stdOrthonormalBasis ℝ E` and `AnalysisBase.Domains.divergence`), `isPHarmonic_of_contDiffOn_two_divergence_eq_zero`, and `isPHarmonicFun_of_contDiffOn_two_divergence_eq_zero`.

## Generalizations beyond the brief

- **Ambient space:** Everything is formulated for an arbitrary finite-dimensional real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]`) rather than `EuclideanSpace ℝ (Fin n)`.
- **Exponent `p`:** Definitions, uniqueness, affine functions, locality, monotone gluing, affine value scaling, similarity invariance, and the `C¹` and `C²` theorems (away from `∇ u = 0`) hold for arbitrary `p : ℝ`. The genuine `1 < p` hypothesis is kept in `locallyIntegrableOn_pFlux`, `integrableOn_inner_pFlux_gradient`, `IsPHarmonic.iUnion`, and `IsPHarmonicFun.iUnion` where `‖ξ‖ ^ (p - 1) ≤ 1 + ‖ξ‖ ^ p` and continuity of `pFlux` at `0` are used.
- **Gluing & similarities:** Arbitrary open-cover gluing is proved for both `IsPHarmonic` (common `g`) and `IsPHarmonicFun` (pasting local weak gradients), and `comp_similarity` handles all nonzero `r : ℝ` (including `r < 0`, e.g. reflections) together with `L : E ≃ₗᵢ[ℝ] E`.

## What Mathlib, TauCeti, and the library already had

- **Library:**
  - `lean/AnalysisBase/Sobolev/OpenWeak.lean`: `IsTestOn`, `HasWeakDerivOn`, `HasWeakDerivOn.unique`, `HasWeakDerivOn.mono`, `HasWeakDerivOn.congr`, `HasWeakDerivOn.add`, `HasWeakDerivOn.smul`, `hasWeakDerivOn_of_contDiffOn`, `integrableOn_mul_of_support`, and test-function support lemmas.
  - `lean/AnalysisBase/Sobolev/OpenClassicalWeak.lean`: `integrableOn_bilinear_fderiv_left_of_contDiffOn`, `integrableOn_bilinear_fderiv_right_of_contDiffOn`, `setIntegral_inner_fderiv_left_eq_neg_right_of_contDiffOn`, `isTestOn_comp_affineInv`, `fderiv_eq_fderiv_comp_affineInv`, `gradient_eq_adjoint_gradient_comp_affineInv`, `hasCompactSupport_gradient`, `integral_gradient_eq_zero_of_hasCompactSupport`.
  - `lean/AnalysisBase/Domains/CollarRamp.lean`: `AnalysisBase.Domains.divergence`, `divergence_eq_sum`.
  - `lean/PDEBase/Elliptic/PLaplaceFlux.lean`: `pFlux`, `norm_pFlux`, `continuous_pFlux`, `contDiffAt_pFlux`.
- **Mathlib:** `SmoothPartitionOfUnity.exists_isSubordinate`, `IsCompact.elim_finite_subcover`, `TopologicalSpace.isOpen_iUnion_countable`, `Set.Countable.exists_eq_range`, `LinearIsometryEquiv.measurePreserving`, `Measure.map_addHaar_smul`, `measurePreserving_add_left`, `OrthonormalBasis.sum_inner_mul_inner`, `exists_compact_subset`, `ContinuousLinearMap.locallyIntegrableOn_comp`, `InnerProductSpace.toDual`.
- **TauCeti:** Not imported or needed.

## What is left

Nothing — all requested items are stated and proved with zero `sorry`.

## New definitions needing owner approval

All three reside in `lean/PDEBase/Elliptic/PHarmonic.lean` (none under `Spec/`):
- `PDEBase.Elliptic.HasWeakGradOn`
- `PDEBase.Elliptic.IsPHarmonic`
- `PDEBase.Elliptic.IsPHarmonicFun`

(Private helper definitions `toDualCLM`, `fromDualCLM`, `similarityEquiv`, `similarityHomeomorph` are `private` implementation helpers.)

## Allowed files intentionally not touched

- `bibliography/proposed.bib`: already contains both `lindqvistNotesStationaryPLaplace2019` and `heinonenNonlinearPotentialTheory2006`.
- `lean/PDEBase/Interface/PHarmonicSobolev.lean` and `docs/SPEC_CHANGES.md`: omitted per `TASK.md` ("Don't create a file for a result you leave out") because `OpenWeak.HasWeakDerivOn` was chosen and no TauCeti interface or spec change is needed.

## Verification

- `python3 tools/mfg.py with-slot --light --purpose "Build PHarmonic and check_axioms" -- sh -c 'lake build PDEBase.Elliptic.PHarmonic check_axioms && lake exe check_axioms PDEBase.Elliptic.PHarmonic'`:
  - `Build completed successfully (9065 jobs).` (zero errors, zero warnings on `lean/PDEBase/Elliptic/PHarmonic.lean` other than the standard `consider adding module` notice).
  - `check_axioms: OK (398 declarations)`.
- `python3 tools/mfg.py fix`: `Nothing to fix.`
- `python3 tools/mfg.py preflight`: `Pre-flight: no problems found.`
- Verbatim signature and hygiene check: all 45 declaration/context blocks in `docs/proposals/PHO-P-HARMONIC-BASICS.md` match `lean/PDEBase/Elliptic/PHarmonic.lean` byte-for-byte; 861 lines total, max column 100; zero `sorry`, extra axioms, metaprogramming, `TauCeti`, or `vendor`.
- Full `python3 tools/mfg.py check` was intentionally not run on this delegated branch prior to landing, following `AGENTS.md` ("Don't run a full `mfg.py check` on a branch before landing it on this machine").
