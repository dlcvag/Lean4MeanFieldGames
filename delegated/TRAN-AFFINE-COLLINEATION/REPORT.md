# Report: `TRAN-AFFINE-COLLINEATION`

## Summary

Formalized Lemma C.9 (the fundamental theorem of affine geometry on `ℝᵐ`) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`appendix-L-characterization.tex`,
lines 301–308) in `lean/AnalysisBase/Convex/AffineCollineation.lean`, together with its
proposal in `docs/proposals/TRAN-AFFINE-COLLINEATION.md`.

## Files Created

- `docs/proposals/TRAN-AFFINE-COLLINEATION.md`: proposed note names, readable statements, and
  exact Lean signatures.
- `lean/AnalysisBase/Convex/AffineCollineation.lean` (namespace `AnalysisBase.Convex`):
  - `exists_affineEquiv_of_injective_image_line`: for any finite-dimensional real vector space `V`
    with `2 ≤ Module.finrank ℝ V`, an injective `G : V → V` mapping every straight line
    `line[ℝ, x, y]` (`x ≠ y`) onto a straight line `line[ℝ, a, b]` (`a ≠ b`) agrees with an
    `AffineEquiv` `A : V ≃ᵃ[ℝ] V`.
  - `exists_affineEquiv_euclidean_of_injective_image_line`: specialization to
    `EuclideanSpace ℝ (Fin m)` for `2 ≤ m`.
  - `exists_isUnit_matrix_of_injective_image_line`: matrix form `G x = G 0 + B x` with
    `B : Matrix (Fin m) (Fin m) ℝ` and `IsUnit B.det` on `EuclideanSpace ℝ (Fin m)` (`2 ≤ m`).

## Existing Library / Mathlib Reuse

- Mathlib does not contain the fundamental theorem of affine or projective geometry (searched for
  `collineation` and affine geometry theorems across Mathlib).
- Reused Mathlib's `Real.ringHom_apply` (`Mathlib/Algebra/Order/Archimedean/Real/Hom.lean`) for
  uniqueness of ring endomorphisms of `ℝ`, `line[ℝ, x, y]` (`affineSpan ℝ {x, y}`),
  `LinearMap.injective_iff_surjective`, `AffineEquiv`, and `LinearMap.toMatrix'`.

## Hypotheses and Necessity of Full-Line Images

- Our proof requires that the image of each line is a **whole** straight line
  (`G '' (line[ℝ, x, y] : Set V) = (line[ℝ, a, b] : Set V)`), not merely that it lies inside a
  line. The weaker hypothesis ("the image of every line is contained in a line") is false even for
  injective maps on `ℝ²`: because `|ℝ²| = |ℝ|`, there exists an injective map `ℝ² → ℝ × {0} ⊂ ℝ²`,
  which sends every line into the x-axis without being affine.
- Both `2 ≤ m` and `Function.Injective G` are necessary: in dimension 1 every bijection `ℝ → ℝ`
  maps the unique line `ℝ` onto itself without being affine.

## Proof Source and Notes

- Tran states Lemma C.9 without proof (`appendix-L-characterization.tex`, lines 309–310).
- We followed the classical proof of the fundamental theorem of affine geometry (Berger,
  *Geometry I*, Theorem 2.6.3; Artin, *Geometric Algebra*, Chapter II, §10): shift to
  `F x = G x - G 0`, show `F` maps `W ⊔ span{v}` onto `F '' W ⊔ span{F v}`, use disjointness of
  parallelogram sides in `span{F x, F y}` to prove additivity for independent pairs and extend to
  all pairs via `2 ≤ finrank ℝ V`, obtain `F (t • x) = σ t • F x` for a ring endomorphism
  `σ : ℝ →+* ℝ`, conclude `σ = id` via `Real.ringHom_apply`, and upgrade the injective linear
  endomorphism on a finite-dimensional space to a `LinearEquiv` / `AffineEquiv`.

## Definitions, Misprints, and Remaining Items

- No new public definitions were introduced.
- No misprints were found in Lemma C.9 (`appendix-L-characterization.tex`, lines 301–308).
- Nothing is left unproved.

## Verification

- `lake build AnalysisBase.Convex.AffineCollineation check_axioms`: succeeded with zero warnings
  (besides the standard `import Mathlib` module-system notice).
- `lake exe check_axioms AnalysisBase.Convex.AffineCollineation`:
  `check_axioms: OK (28 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
