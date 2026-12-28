# Report: CYLINDER-LATTICE-CONTRACT

## Notes and Challenges Written

Wrote all four vault notes under `vault/AnalysisBase/Sobolev/` and the matching challenge module:

- [Cylinder-Time-Positive-Part.md](~/WorkLocal/lean4mfg/delegated/CYLINDER-LATTICE-CONTRACT/vault/AnalysisBase/Sobolev/Cylinder-Time-Positive-Part.md) → `AnalysisBase.Sobolev.cylinder_time_positive_part`
- [Cylinder-Space-Positive-Part.md](~/WorkLocal/lean4mfg/delegated/CYLINDER-LATTICE-CONTRACT/vault/AnalysisBase/Sobolev/Cylinder-Space-Positive-Part.md) → `AnalysisBase.Sobolev.cylinder_space_positive_part`
- [Cylinder-Weak-Derivative-Zero-On-Zero-Set.md](~/WorkLocal/lean4mfg/delegated/CYLINDER-LATTICE-CONTRACT/vault/AnalysisBase/Sobolev/Cylinder-Weak-Derivative-Zero-On-Zero-Set.md) → `AnalysisBase.Sobolev.cylinder_weak_derivative_zero_on_zero_set`
- [Cylinder-Sobolev-Max.md](~/WorkLocal/lean4mfg/delegated/CYLINDER-LATTICE-CONTRACT/vault/AnalysisBase/Sobolev/Cylinder-Sobolev-Max.md) → `AnalysisBase.Sobolev.cylinder_sobolev_max`
- [CylinderLattice.lean](~/WorkLocal/lean4mfg/delegated/CYLINDER-LATTICE-CONTRACT/Challenges/AnalysisBase/Sobolev/CylinderLattice.lean) and [CylinderLattice.json](~/WorkLocal/lean4mfg/delegated/CYLINDER-LATTICE-CONTRACT/Challenges/AnalysisBase/Sobolev/CylinderLattice.json) (all four targets).

## Results Left Out / Blocked Definitions

None. Every signature uses only `AnalysisBase.Spec.Sobolev.Cylinder` (`Cylinder.HasWeakTimeDeriv`, `Cylinder.HasWeakSpaceDeriv`, `Cylinder.cylinderMeasure`, `Cylinder.SobolevGraph`) and Mathlib, so no definition blocked the challenge.

## Additional Public Declarations Without Note Names

`lean/AnalysisBase/Sobolev/CylinderLattice.lean` also declares several public helper/auxiliary results that were not in the task's note list (no files were invented for them):
- `hasWeakTimeDeriv_comp_smooth_zero` / `hasWeakSpaceDeriv_comp_smooth_zero` (smooth chain rules with $\Phi(0) = 0$ — suggested names: `Cylinder-Time-Smooth-Chain-Rule-Zero`, `Cylinder-Space-Smooth-Chain-Rule-Zero`)
- `hasWeakTimeDeriv_posPart` / `hasWeakSpaceDeriv_posPart` (positive-part lemmas subsumed by `cylinder_time_positive_part` and `cylinder_space_positive_part`)
- `cylinderSobolevPosPart` (helper definition used in `cylinder_sobolev_max`)
- `sliceTrace_comp_continuous` and `negative_part_sobolev` (trace composition and negative-part Sobolev membership — suggested names: `Cylinder-Slice-Trace-Comp-Continuous`, `Cylinder-Negative-Part-Sobolev`)

## Build Verification

- `lake build Challenges.AnalysisBase.Sobolev.CylinderLattice`: succeeded (9055 jobs, only the four expected `sorry` warnings and the standard `imports Mathlib` notice).

## Vacuity, Fidelity, and Uncertainties

- **Vacuity:** None of the four statements is vacuous for $T > 0$ (`HasWeakTimeDeriv` and `HasWeakSpaceDeriv` bundle $L^1(\mu_{d,T})$ integrability and test-function pairings). For $T \le 0$, $\mu_{d,T} = 0$ and the statements hold trivially, consistent with other cylinder Sobolev theorems where `T : ℝ` is unrestricted.
- **Sources:** Both `evansgariepy2015` and `brezisFunctionalAnalysisSobolev2010` are present in `bibliography/mfgv10_nn.bib`.
- **Uncertainties:** None.
