# Report: TORUS-CUBE-BRIDGE-CONTRACT

## Files written

### Definition note (`vault/AnalysisBase/Domains/`)
- `vault/AnalysisBase/Domains/Cube-To-Torus-Transfer.md` — `AnalysisBase.Domains.cubeToTorus` (`type: "definition"`, no `challenge`)

### Theorem notes with challenge (`vault/AnalysisBase/Domains/`, `Challenges.AnalysisBase.Domains.CubeTorus`)
- `vault/AnalysisBase/Domains/Cube-Test-To-Smooth-Periodic.md` — `AnalysisBase.Domains.exists_smoothPeriodic_of_cube`
- `vault/AnalysisBase/Domains/Smooth-Periodic-Cube-Smoothness.md` — `AnalysisBase.Domains.SmoothPeriodic.cube_smooth`
- `vault/AnalysisBase/Domains/Smooth-Periodic-Cube-Periodicity.md` — `AnalysisBase.Domains.SmoothPeriodic.cube_periodic`
- `vault/AnalysisBase/Domains/Smooth-Periodic-Cube-Derivatives.md` — `AnalysisBase.Domains.SmoothPeriodic.cube_partialDeriv`

### Theorem notes without challenge (blocked by `cubeToTorus` outside `Spec/` and `Interface/`)
- `vault/AnalysisBase/Domains/Cube-Torus-Extended-Lp-Norm.md` — `AnalysisBase.Domains.cubeToTorus_eLpNorm`
- `vault/AnalysisBase/Domains/Cube-Torus-AE-Strong-Measurability.md` — `AnalysisBase.Domains.cubeToTorus_aestronglyMeasurable_iff`
- `vault/AnalysisBase/Domains/Cube-Torus-Lp-Membership.md` — `AnalysisBase.Domains.cubeToTorus_memLp_iff`
- `vault/AnalysisBase/Domains/Cube-Torus-Integrability.md` — `AnalysisBase.Domains.cubeToTorus_integrable_iff`
- `vault/AnalysisBase/Domains/Cube-Torus-Bochner-Integral.md` — `AnalysisBase.Domains.cubeToTorus_integral`
- `vault/AnalysisBase/Domains/Cube-Torus-AE-Predicates.md` — `AnalysisBase.Domains.cubeToTorus_ae_iff`
- `vault/AnalysisBase/Domains/Cube-Torus-AE-Equality.md` — `AnalysisBase.Domains.cubeToTorus_ae_eq_iff`
- `vault/AnalysisBase/Domains/Cube-Torus-Composition.md` — `AnalysisBase.Domains.cubeToTorus_comp`
- `vault/AnalysisBase/Domains/Cube-Torus-Pointwise-Product.md` — `AnalysisBase.Domains.cubeToTorus_mul`
- `vault/AnalysisBase/Domains/Cube-Torus-Quotient-Round-Trip.md` — `AnalysisBase.Domains.cubeToTorus_quotient`
- `vault/AnalysisBase/Domains/Cube-Torus-Periodic-Round-Trip.md` — `AnalysisBase.Domains.cubeToTorus_lift`
- `vault/AnalysisBase/Sobolev/Cube-Torus-Weak-Derivative-Equivalence.md` — `AnalysisBase.Sobolev.Torus.hasWeakDeriv_cubeToTorus_iff`
- `vault/AnalysisBase/Sobolev/Cube-To-Torus-Sobolev-Element.md` — `AnalysisBase.Sobolev.Torus.exists_w1p_of_cube`
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Periodic-Cube-Representatives.md` — `AnalysisBase.Sobolev.Torus.exists_periodic_cube_representatives`

### Challenge files
- `Challenges/AnalysisBase/Domains/CubeTorus.lean` — declares the 4 unblocked `SmoothPeriodic` theorems (`exists_smoothPeriodic_of_cube`, `SmoothPeriodic.cube_smooth`, `SmoothPeriodic.cube_periodic`, `SmoothPeriodic.cube_partialDeriv`), importing `Mathlib` and `AnalysisBase.Spec.Domains.Torus`.
- `Challenges/AnalysisBase/Domains/CubeTorus.json` — configuration targeting `AnalysisBase.Domains.CubeTorus` for those 4 theorems.

## Blocking definitions and left-out challenge targets

- **Blocking definition:** `AnalysisBase.Domains.cubeToTorus` is defined in `lean/AnalysisBase/Domains/CubeTorus.lean`, which is outside `Spec/` and `Interface/`.
- **Left out of `Challenges/AnalysisBase/Domains/CubeTorus.lean`:** 11 theorems (`cubeToTorus_eLpNorm`, `cubeToTorus_aestronglyMeasurable_iff`, `cubeToTorus_memLp_iff`, `cubeToTorus_integrable_iff`, `cubeToTorus_integral`, `cubeToTorus_ae_iff`, `cubeToTorus_ae_eq_iff`, `cubeToTorus_comp`, `cubeToTorus_mul`, `cubeToTorus_quotient`, `cubeToTorus_lift`), because their signatures reference `cubeToTorus`.
- **Not created: `Challenges/AnalysisBase/Sobolev/TorusCube.lean` and `.json`:** all 3 public theorems in `lean/AnalysisBase/Sobolev/TorusCube.lean` (`hasWeakDeriv_cubeToTorus_iff`, `exists_w1p_of_cube`, `exists_periodic_cube_representatives`) reference `cubeToTorus`, so no theorem in `TorusCube.lean` can be placed in a standalone challenge until `cubeToTorus` is moved into `AnalysisBase.Spec.Domains`.
- **Unlisted headline results:** None.
- **Missing bibliography keys:** None (`brezisFunctionalAnalysisSobolev2010` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- `lake build Challenges.AnalysisBase.Domains.CubeTorus` — succeeded (only expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All 19 declarations in `CubeTorus.lean` and `TorusCube.lean` match `docs/proposals/TORUS-CUBE-BRIDGE.md`.
- Note on `cubeToTorus_integral`: holds unconditionally for Mathlib's totalized Bochner integral (both sides vanish together when non-integrable, as guaranteed by `cubeToTorus_integrable_iff`), which is explicitly noted in the Fidelity section.
- All weak-derivative and Sobolev statements explicitly enforce integrability / `MemLp` and test against smooth periodic functions, so none is vacuous.
- No uncertainties.
