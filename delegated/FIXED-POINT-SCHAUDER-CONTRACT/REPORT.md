# Report: FIXED-POINT-SCHAUDER-CONTRACT

## Notes and Challenges Written

Wrote all four vault notes under `vault/AnalysisBase/FixedPoints/` and both challenge modules:

- [Schauder-Projection.md](~/WorkLocal/lean4mfg/delegated/FIXED-POINT-SCHAUDER-CONTRACT/vault/AnalysisBase/FixedPoints/Schauder-Projection.md) → `AnalysisBase.FixedPoints.schauder_projection`
- [Schauder-Fixed-Point.md](~/WorkLocal/lean4mfg/delegated/FIXED-POINT-SCHAUDER-CONTRACT/vault/AnalysisBase/FixedPoints/Schauder-Fixed-Point.md) → `AnalysisBase.FixedPoints.schauder_fixed_point`
- [Schaefer-Fixed-Point.md](~/WorkLocal/lean4mfg/delegated/FIXED-POINT-SCHAUDER-CONTRACT/vault/AnalysisBase/FixedPoints/Schaefer-Fixed-Point.md) → `AnalysisBase.FixedPoints.schaefer_fixed_point`
- [Schaefer-Fixed-Point-Convex.md](~/WorkLocal/lean4mfg/delegated/FIXED-POINT-SCHAUDER-CONTRACT/vault/AnalysisBase/FixedPoints/Schaefer-Fixed-Point-Convex.md) → `AnalysisBase.FixedPoints.schaefer_fixed_point_convex`
- [Schauder.lean](~/WorkLocal/lean4mfg/delegated/FIXED-POINT-SCHAUDER-CONTRACT/Challenges/AnalysisBase/FixedPoints/Schauder.lean) & [Schauder.json](~/WorkLocal/lean4mfg/delegated/FIXED-POINT-SCHAUDER-CONTRACT/Challenges/AnalysisBase/FixedPoints/Schauder.json) (`schauder_projection`, `schauder_fixed_point`)
- [Schaefer.lean](~/WorkLocal/lean4mfg/delegated/FIXED-POINT-SCHAUDER-CONTRACT/Challenges/AnalysisBase/FixedPoints/Schaefer.lean) & [Schaefer.json](~/WorkLocal/lean4mfg/delegated/FIXED-POINT-SCHAUDER-CONTRACT/Challenges/AnalysisBase/FixedPoints/Schaefer.json) (`schaefer_fixed_point_convex`, `schaefer_fixed_point`)

## Results Left Out / Blocked Definitions

None. All four theorems are stated purely in terms of Mathlib types and predicates.

## Additional Public Declarations Without Note Names

`lean/AnalysisBase/FixedPoints/Schaefer.lean` also proves `AnalysisBase.FixedPoints.isCompact_closure_image_of_isBounded_iff_subseq` (characterizing nonlinear compact mappings via convergent subsequences of bounded sequences; suggested note name if desired: `Nonlinear-Compact-Map-Sequential-Characterization`). No note file was invented for it.

## Build Verification

- `lake build Challenges.AnalysisBase.FixedPoints.Schauder`: succeeded (9050 jobs, only expected `sorry` warnings and standard `imports Mathlib` notice).
- `lake build Challenges.AnalysisBase.FixedPoints.Schaefer`: succeeded (9050 jobs, only expected `sorry` warnings and standard `imports Mathlib` notice).

## Vacuity, Fidelity, and Uncertainties

- **Vacuity & Fidelity:** All four statements are non-vacuous and faithfully formalize Evans (2010), Section 9.2.2, Theorems 3–4 and the convex-set Schaefer theorem (pp. 538–540), with the two edge-case hypotheses (`K.Nonempty` in `schauder_fixed_point` and `IsClosed K` in `schaefer_fixed_point_convex`) made explicit.
- **Sources:** `evansPartialDifferentialEquations2010` is present in `bibliography/`.
- **Uncertainties:** None.
