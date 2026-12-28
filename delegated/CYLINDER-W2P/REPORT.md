# Report: CYLINDER-W2P

Branch: `work/CYLINDER-W2P`
Worker: `antigravity`
Created / modified files:
- `lean/AnalysisBase/Sobolev/CylinderW2p.lean` (1,187 lines; 94 public declarations across `AnalysisBase.Sobolev.CylinderW2p`, `SpaceW2p`, and `ParabolicW2p`)
- `docs/proposals/CYLINDER-W2P.md`
- `delegated/CYLINDER-W2P/REPORT.md`

(Optional files `lean/AnalysisBase/Sobolev/CylinderW2pParabolic.lean` and `bibliography/proposed.bib` were not created or modified: everything fits cleanly in 1,187 lines `< 1,500`, and all cited keys already exist in `bibliography/mfgv10_nn.bib`.)

## What was stated and proved

All four deliverables requested in `delegated/CYLINDER-W2P/TASK.md` are implemented in `lean/AnalysisBase/Sobolev/CylinderW2p.lean` under namespace `AnalysisBase.Sobolev.CylinderW2p` and cataloged with byte-for-byte verbatim Lean signatures in `docs/proposals/CYLINDER-W2P.md`:

1. **Weak spatial Hessian and limit closure:**
   - `HasWeakSpaceHessian`, `hasWeakSpaceHessian_congr`, `hasWeakSpaceHessian_unique`, and `hasWeakSpaceHessian_symm` (Schwarz symmetry `h i j =ᵐ h j i` proved directly against separated smooth periodic functions via `C1PeriodicTest.separated`, `TorusW2p.smoothPartialDeriv`, `TorusW2p.smoothSecondDerivToTorus_comm`, and `ae_eq_zero_of_integral_separated_contDiff_smoothPeriodic`, with no slice argument).
   - Filter-general weak and strong `CylinderLp` limit closure for every `1 ≤ p ≤ ∞` and `[NeBot l]`: `hasWeakSpaceDeriv_of_weak_limit`, `hasWeakTimeDeriv_of_weak_limit`, `hasWeakSpaceHessian_of_weak_limit`, `hasWeakSpaceHessian_of_strong_limit`, `hasWeakTimeDeriv_of_strong_limit`.

2. **Spatial second-order space `SpaceW2p d T p` (`Lᵖ(0, T; W^{2,p}(𝕋ᵈ))`, `1 ≤ p ≤ ∞`):**
   - Ambient product `SpaceW2pJet d T p`, closed consistency submodule `weakSpaceHessianGraph d T p`, space `SpaceW2p d T p := ↥(weakSpaceHessianGraph d T p)`, membership equivalence `mem_weakSpaceHessianGraph_iff` (`↔ HasWeakSpaceHessian`), `weakSpaceHessianGraph_isClosed`, and `CompleteSpace (SpaceW2p d T p)` (`spaceW2p_complete`).
   - In `SpaceW2p`: continuous linear maps `value`, `gradient`, `hessian`, `laplacian`, weak-derivative accessors (`hasWeakSpaceHessian`, `hasWeakSpaceDeriv_gradient`, `hasWeakSpaceDeriv_hessian`), Schwarz symmetry `hessian_comm`, norm bounds (`norm_value_le`, `norm_gradient_le`, `norm_hessian_le`, `norm_laplacian_le`), exact max norm `norm_eq`, `value_injective`, constructor `ofWeakSpaceHessian` with `value_ofWeakSpaceHessian` / `gradient_ofWeakSpaceHessian` / `hessian_ofWeakSpaceHessian`, separability (`separableSpace` for `p ≠ ⊤`), and for `1 < p < ∞` `reflexive`, `separableSpace_dual`, `exists_subseq_weakly_tendsto`, and `exists_of_bounded_weak_limit`.

3. **Parabolic space `ParabolicW2p d T p` (`W^{1,p}(0, T; Lᵖ(𝕋ᵈ)) ∩ Lᵖ(0, T; W^{2,p}(𝕋ᵈ))`, `1 ≤ p ≤ ∞`):**
   - Ambient product `ParabolicAmbient d T p := SobolevGraph d T p × SpaceW2p d T p`, closed value-matching submodule `parabolicGraph d T p`, space `ParabolicW2p d T p := ↥(parabolicGraph d T p)`, `mem_parabolicGraph_iff`, automatic spatial-gradient agreement `mem_parabolicGraph_gradient_eq` (from `HasWeakSpaceDeriv.unique`), full characterization `mem_parabolicGraph_iff_hasWeak`, `parabolicGraph_isClosed`, and `CompleteSpace (ParabolicW2p d T p)` (`parabolicW2p_complete`).
   - In `ParabolicW2p`: continuous inclusions `toSobolevGraph` and `toSpaceW2p`; coordinate CLMs `value`, `timeDerivative`, `gradient`, `hessian`, `laplacian`; composed slice trace `sliceTrace` (via `CylinderTraceTheorem.sliceTrace` for `0 < T` and `s ∈ Icc 0 T`); compatibility lemmas (`value_eq_spaceW2p_value`, `gradient_eq_spaceDerivativeMap`, `hasWeakTimeDeriv`, `hasWeakSpaceHessian`, `hessian_comm`); norm bounds and exact max norm `norm_eq`; `value_injective`; `ofWeakParabolic` and its coordinate identities; joint weak/strong limit closure (`hasWeakParabolic_of_weak_limit`, `hasWeakParabolic_of_strong_limit`); separability for `p ≠ ⊤`; and for `1 < p < ∞` `reflexive`, `separableSpace_dual`, `exists_subseq_weakly_tendsto`, and `exists_of_bounded_weak_limit`.

4. **Separated `C¹`-in-time, smooth-periodic-in-space functions:**
   - `hasWeakSpaceHessian_separated` and `hasWeakTimeDeriv_separated` (all `T : ℝ`, `ContDiff ℝ 1 H`, `ψ : SmoothPeriodic d`).
   - `SpaceW2p.ofSeparated` and `ParabolicW2p.ofSeparated` together with their `value`, `timeDerivative`, `gradient`, `hessian`, `laplacian`, and `sliceTrace` (`sliceTrace_ofSeparated`) identifications.

## Design choices and generalizations

- **Why `SpaceW2pJet` directly rather than an intermediate `SpaceW1p`:** Defining `SpaceW2p` directly inside `SpaceW2pJet d T p = (CylinderLp × (Fin d → CylinderLp)) × (Fin d → Fin d → CylinderLp)` avoids introducing an unrequested intermediate `SpaceW1p` public type while still yielding exact membership `↔ HasWeakSpaceHessian` and an immediate exact max norm `norm_eq`.
- **Why `ParabolicAmbient = SobolevGraph × SpaceW2p` rather than a single jet:** Constructing `ParabolicW2p` as the value-matching closed subspace of `SobolevGraph d T p × SpaceW2p d T p` reuses `SobolevGraph`'s existing time-derivative graph, `valueMap_injective`, `sobolevGraph_reflexive`, `sobolevGraph_separableDual`, and `CylinderTraceTheorem.sliceTrace` directly by composition, automatically enforces spatial gradient consistency via `HasWeakSpaceDeriv.unique` (`mem_parabolicGraph_gradient_eq`), and yields the exact max norm `norm_eq` cleanly across all dimensions `d : ℕ` (including `d = 0`). Because everything compiled in 1,187 lines, a separate `CylinderW2pParabolic.lean` file was not needed.
- **All-`T` generalization for separated functions:** Unlike `CylinderGreen.hasWeakTimeDeriv_c1` (which requires `0 ≤ T`), `hasWeakTimeDeriv_separated` holds for all `T : ℝ` because `cylinderMeasure d T = 0` when `T < 0`.
- **Filter generality:** All weak and strong limit closure theorems are stated over any `[NeBot l]` filter `l : Filter ι` and any exponent `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`).
- **Scope omission (per `TASK.md`):** Identifying `SpaceW2p` / `ParabolicW2p` with Bochner or slicewise Sobolev spaces belongs to `CYLINDER-SLICEWISE-SOBOLEV` and is intentionally left out.

## What Mathlib, TauCeti, or the library already had

- **Existing library APIs reused:**
  - `AnalysisBase.Sobolev.Cylinder`: `cylinderMeasure`, `CylinderLp`, `C1PeriodicTest` (`separated`, `separated_toCylinder`, `separated_timeDeriv`, `separated_spaceDeriv`, `toCylinder_memLp_top`, `timeDeriv_memLp_top`, `spaceDeriv_memLp_top`), `ae_eq_zero_of_integral_separated_contDiff_smoothPeriodic`, `HasWeakTimeDeriv`, `hasWeakTimeDeriv_congr`, `HasWeakSpaceDeriv`, `hasWeakSpaceDeriv_congr`, `HasWeakSpaceDeriv.unique`, `integrable_mul_test`, `testPairing`, `testPairing_apply`, `Jet`, `weakGraph`, `mem_weakGraph_iff`, `SobolevGraph`, `valueMap`, `timeDerivativeMap`, `spaceDerivativeMap`, `valueMap_injective`, `sobolevGraph_reflexive`, `sobolevGraph_separableDual`.
  - `AnalysisBase.Sobolev.CylinderGreen`: `hasWeakSpaceDeriv_c1`, `hasWeakTimeDeriv_c1`, `c1SobolevGraph`.
  - `AnalysisBase.Sobolev.CylinderTrace` & `AnalysisBase.Sobolev.CylinderTraceTheorem`: `SpatialLp`, `SobolevGraph.hasWeakTimeDeriv`, `SobolevGraph.hasWeakSpaceDeriv`, `sliceTrace`, `sliceTrace_c1`.
  - `AnalysisBase.Sobolev.TorusW2p`: `smoothPartialDeriv`, `smoothSecondDerivToTorus`, `smoothSecondDerivToTorus_comm`, `smoothLaplacianToTorus`.
  - `AnalysisBase.FunctionalAnalysis.Reflexive` & `AnalysisBase.Lp.Reflexive`: `reflexive_prod`, `reflexive_pi`, `reflexive_of_isClosed`, `exists_subseq_weakly_tendsto`, `reflexive_lp`, `separableSpace_dual_lp`.
- **Intentional import avoidance:** `CylinderPoincare` and `CylinderSmoothing` were not imported, avoiding the duplicate `ae_hasWeakDeriv_of_hasWeakSpaceDeriv` collision noted in `TASK.md`.

## References checked

- `evansPartialDifferentialEquations2010` (`literature/books/foundations/Evans2010.pdf`, printed = PDF − 15): verified Section 5.9.2 "Spaces involving time", printed pp. 301–304 (PDF pp. 316–319).
- `GilTru` (`literature/books/foundations/GilbargTrudinger2001.pdf`, printed = PDF − 12): verified Section 7.5 "The $W^{k,p}$ Spaces", printed pp. 153 ff. (PDF pp. 165 ff.).
- `Kr2008`: key is already present in `bibliography/mfgv10_nn.bib`; no PDF file is present in `literature/`, so no page or theorem numbers are claimed.
- `bibliography/proposed.bib` was not needed or edited.

## New public definitions needing owner approval

All helper lemmas and consistency maps are `private`. The new public definitions and abbreviations in `AnalysisBase.Sobolev.CylinderW2p` are:

- `HasWeakSpaceHessian`
- `SpaceW2pJet`
- `weakSpaceHessianGraph`
- `SpaceW2p`
- `SpaceW2p.value`, `SpaceW2p.gradient`, `SpaceW2p.hessian`, `SpaceW2p.laplacian`
- `SpaceW2p.ofWeakSpaceHessian`, `SpaceW2p.ofSeparated`
- `ParabolicAmbient`
- `parabolicGraph`
- `ParabolicW2p`
- `ParabolicW2p.toSobolevGraph`, `ParabolicW2p.toSpaceW2p`
- `ParabolicW2p.value`, `ParabolicW2p.timeDerivative`, `ParabolicW2p.gradient`, `ParabolicW2p.hessian`, `ParabolicW2p.laplacian`, `ParabolicW2p.sliceTrace`
- `ParabolicW2p.ofWeakParabolic`, `ParabolicW2p.ofSeparated`

## What is left and uncertainties

- **What is left:** Nothing within `CYLINDER-W2P` (Bochner/slicewise equivalence is the separate task `CYLINDER-SLICEWISE-SOBOLEV`).
- **Uncertainties:** None.

## Verification

Full `mfg.py check` was intentionally not run per `TASK.md`. After the final edit to `lean/AnalysisBase/Sobolev/CylinderW2p.lean`, the following checks all ran and passed:

- `wc -l lean/AnalysisBase/Sobolev/CylinderW2p.lean` → `1187`
- `python3 tools/mfg.py preflight` → exit `0` (`Pre-flight: no problems found.`, with the non-failing `> 1000` line-count reminder at `1187` lines)
- `python3 tools/mfg.py with-slot --light --purpose "Build and axiom-check CylinderW2p" -- sh -c 'lake build AnalysisBase.Sobolev.CylinderW2p check_axioms && lake exe check_axioms AnalysisBase.Sobolev.CylinderW2p'` → `Build completed successfully (9077 jobs).` (no errors, only the standard Mathlib `module` suggestion warning) and `check_axioms: OK (1036 declarations)`
- Read-only static checks (`mfg.source_problems`, `mfg.import_problems`, `mfg.structure_problems`) → `source: []`, `import: []`, `structure: []`
- Forbidden-token / metaprogramming grep on `lean/AnalysisBase/Sobolev/CylinderW2p.lean` → `CLEAN`
- Programmatic verification of `docs/proposals/CYLINDER-W2P.md` against `lean/AnalysisBase/Sobolev/CylinderW2p.lean` → exact byte-for-byte signature match across all 94 public declarations.
