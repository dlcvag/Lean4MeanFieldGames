# CONVEX-BICONJUGATION Report

## Summary

Proved all six target theorems in `lean/AnalysisBase/Convex/Biconjugation.lean` with exact challenge signatures from `Challenges/AnalysisBase/Convex/Biconjugation.lean`:

1. `AnalysisBase.Convex.exists_affine_minorant`: proved from `affine_minorant_representation` evaluated at a point in the effective domain of `f`.
2. `AnalysisBase.Convex.affine_minorant_representation`: proved by showing that the real epigraph of a proper convex lower semicontinuous function is closed (`isClosed_epigraph_of_lsc`) and convex (`convex_epigraph_of_convexOn`), applying `AnalysisBase.Convex.eq_iSup_affine_minorants` from `AnalysisBase.Convex.Duality`, and reindexing `c ↦ -c`.
3. `AnalysisBase.Convex.conjugate_proper`: proved that `conjugate f` never takes `⊥` for proper `f` (`conjugate_ne_bot`) and is finite at the slope of any continuous affine minorant provided by `exists_affine_minorant`.
4. `AnalysisBase.Convex.fenchel_moreau`: proved for general real normed spaces (without completeness or reflexivity) by matching the inner supremum over `c : ℝ` in `affine_minorant_representation` with `(p x : EReal) - conjugate f p` via `minorant_iff_conjugate_le`.
5. `AnalysisBase.Convex.biconjugate_greatest_minorant`: proved that for any proper `f` admitting a continuous affine minorant, the restricted biconjugate `b x = conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x)` is proper, convex on `{x | b x < ⊤}`, lower semicontinuous, minorizes `f`, and dominates every proper convex lower semicontinuous minorant `k ≤ f` by `fenchel_moreau` and `conjugate_antitone`.
6. `AnalysisBase.Convex.inverse_subgradient`: proved `p ∈ subdifferential f x ↔ NormedSpace.inclusionInDoubleDual ℝ E x ∈ subdifferential (conjugate f) p` via the Fenchel equality characterization `mem_subdifferential_iff_fenchel_eq`, `conjugate_proper`, and `fenchel_moreau`.

## Private Helpers Included

Since `AnalysisBase.Convex.Conjugate` and `AnalysisBase.Convex.Interfaces` have not yet landed on `main` in this clone, private helper lemmas (`convexOn_of_convex_epigraph`, `convex_epigraph_of_convexOn`, `isClosed_epigraph_of_lsc`, `conjugate_ne_bot`, `minorant_iff_conjugate_le`, `conjugate_antitone`, `sub_conjugate_le`, `mem_subdifferential_iff_fenchel_eq`) were proved locally in `lean/AnalysisBase/Convex/Biconjugation.lean`.

## Verification

- `lake build AnalysisBase.Convex.Biconjugation Challenges.AnalysisBase.Convex.Biconjugation check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Convex/Biconjugation.json`
- `lake exe check_axioms AnalysisBase.Convex.Biconjugation`
