# Report: CYLINDER-SLICEWISE-SOBOLEV

## Status

Completed in full (Results 1–8, including Result 4a and optional Result 8), built cleanly with
zero `sorry` and standard axioms only (`check_axioms: OK (1224 declarations)`), preflight passing,
and proposal signatures verified byte-for-byte against the Lean sources.

## Files modified or added

All files stay within `delegated/CYLINDER-SLICEWISE-SOBOLEV/packet.toml`'s `allowed_paths`
(`lean/AnalysisBase/Sobolev/CylinderSlicewise.lean` is 912 lines, well under 1,400 lines, so
`lean/AnalysisBase/Sobolev/CylinderSlicewiseW2p.lean` was not created):

- `lean/AnalysisBase/Interface/Lp/Iterated.lean` (new, 53 lines): thin restatements in namespace
  `AnalysisBase.Lp` of `MeasureTheory.AEStronglyMeasurable.eLpNorm_prod_right`
  (`aestronglyMeasurable_eLpNorm_prod_right`) and `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm`
  (`eLpNorm_prod_eq_eLpNorm_eLpNorm`) from pinned TauCeti revision
  `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`. The TauCeti `.olean` was already built in the
  shared store.
- `lean/AnalysisBase/Sobolev/CylinderSlicewise.lean` (new, 912 lines): Results 1–8 in namespace
  `AnalysisBase.Sobolev.CylinderSlicewise`.
- `docs/SPEC_CHANGES.md` (edited, appended one dated entry for `Interface/Lp/Iterated.lean`).
- `docs/proposals/CYLINDER-SLICEWISE-SOBOLEV.md` (new): proof-first proposal with proposed note
  names, proof sketches referencing `evansPartialDifferentialEquations2010` (§5.9.2) and `GilTru`
  (§§7.2–7.3, 7.5) as context, new-definition table, and exact matching Lean signatures.
- `delegated/CYLINDER-SLICEWISE-SOBOLEV/REPORT.md` (this report).

## What was stated and proved

1. **Result 4(a) — Interface (`AnalysisBase.Lp`):** `aestronglyMeasurable_eLpNorm_prod_right` and
   `eLpNorm_prod_eq_eLpNorm_eLpNorm`.
2. **Result 1 — Torus weak derivatives against `C¹` periodic tests:**
   `hasWeakDeriv_integral_c1_cell` and `hasWeakDeriv_integral_c1_torus`, proved by mollifying the
   `L¹` representatives of `f` and `g` via `TorusDensity.smoothConvolution` with
   `TorusMollifier.torusMollifier d ε`, commuting with `partialDeriv i` via
   `TorusMollifier.partialDeriv_smoothConvolution_of_hasWeakDeriv`, applying
   `CylinderGreen.periodic_cell_integration_by_parts_c1`, and passing `ε → 0⁺` via
   `Torus.testPairing (p := 1)` and `TorusMollifier.tendsto_mollify_Lp`.
3. **Result 2 — Cylinder spatial derivative ↔ slicewise:** `hasWeakSpaceDeriv_iff_ae_hasWeakDeriv`,
   combining `AnalysisBase.Sobolev.ae_hasWeakDeriv_of_hasWeakSpaceDeriv` (`CylinderSmoothing.lean`)
   with `cylinder_fubini`, `CylinderGreen.spaceDeriv_c1_lift`, and `hasWeakDeriv_integral_c1_cell`.
4. **Result 3 — Cylinder weak spatial Hessian ↔ slicewise:**
   `hasWeakSpaceHessian_iff_ae_hasWeakHessian`, deduced from Result 2 and `ae_all_iff`.
5. **Result 4(b) — Iterated cylinder `eLpNorm` and `MemLp` + `HasWeakSpaceDeriv`:**
   `eLpNorm_cylinder_eq_iterated`, `memLp_cylinder_iff_slicewise`, and
   `memLp_hasWeakSpaceDeriv_iff_slicewise` (matching the task's suggested signature).
6. **Result 5 — First-order spatial Sobolev space `SpaceW1p d T p = Lᵖ(0, T; W^{1,p}(𝕋ᵈ))`:**
   `SpaceW1pJet`, `weakSpaceGradientGraph`, `SpaceW1p`, `mem_weakSpaceGradientGraph_iff`,
   `weakSpaceGradientGraph_isClosed`, `spaceW1p_complete`, `SpaceW1p.value`, `SpaceW1p.gradient`,
   `SpaceW1p.hasWeakSpaceDeriv`, `SpaceW1p.norm_eq`, `SpaceW1p.norm_value_le`,
   `SpaceW1p.norm_gradient_le`, `SpaceW1p.value_injective`, `SpaceW1p.ofWeakSpaceGradient` (with
   `value_ofWeakSpaceGradient`, `gradient_ofWeakSpaceGradient`), `SpaceW1p.ofSobolevGraph` (with
   `value_ofSobolevGraph`, `gradient_ofSobolevGraph`, `norm_ofSobolevGraph_le`),
   `SpaceW1p.separableSpace` (`p ≠ ⊤`), `SpaceW1p.reflexive` (`1 < p < ∞`), and
   `SpaceW2p.toSpaceW1p` (with `value_toSpaceW1p`, `gradient_toSpaceW1p`, `norm_toSpaceW1p_le`).
7. **Result 6 — `SpaceW1p` slice by slice:** `exists_spaceW1p_value_ae_eq_iff_slicewise`,
   `SpaceW1p.slicewise`, and `SpaceW1p.ae_exists_torusW1p_slice` (producing a.e. `Torus.W1p d p`
   slices via `Torus.ofWeakGradient`).
8. **Result 7 — Second order (`CylinderW2p.SpaceW2p d T p`) slice by slice:**
   `memLp_hasWeakSpaceHessian_iff_slicewise` (7a), `exists_spaceW2p_value_ae_eq_iff_slicewise` (7b),
   `SpaceW2p.slicewise`, and `SpaceW2p.ae_exists_torusW2p_slice` (producing a.e. `TorusW2p.W2p d p`
   slices via `TorusW2p.ofWeakHessian`).
9. **Result 8 (optional) — Parabolic image slice by slice:** `ParabolicW2p.slicewise` and
   `exists_parabolicW2p_toSobolevGraph_eq_iff_slicewise`.

## Generalizations and Mathlib/library reuse

- **Exponents, dimension, and time interval:** All weak-derivative and `SpaceW1p`/`SpaceW2p`
  theorems hold for every `1 ≤ p ≤ ∞` (including `p = ∞`), every `d : ℕ` (including `d = 0`), and
  every `T : ℝ` (for `T ≤ 0`, `Ioo 0 T = ∅`, so `volume.restrict (Ioo 0 T) = 0` and
  `cylinderMeasure d T = 0`). Furthermore, `eLpNorm_cylinder_eq_iterated` and
  `memLp_cylinder_iff_slicewise` require no `[Fact (1 ≤ p)]` hypothesis and hold for every
  `p : ℝ≥0∞` (including `p = 0`).
- **Mathlib / TauCeti / Library reuse:**
  - `TauCeti/MeasureTheory/Function/Lp/Iterated.lean` (`TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm` and
    `MeasureTheory.AEStronglyMeasurable.eLpNorm_prod_right`) already proved the exact iterated
    `eLpNorm` identity for all `p : ℝ≥0∞` including `p = ∞` with `[SFinite ν]`.
  - `AnalysisBase.Sobolev.CylinderSmoothing.ae_hasWeakDeriv_of_hasWeakSpaceDeriv` gave the forward
    direction of Result 2 directly.
  - `TorusMollifier.torusMollifier`, `smoothConvolutionLp`, `tendsto_mollify_Lp`,
    `partialDeriv_smoothConvolution_of_hasWeakDeriv`, `CylinderGreen.periodic_cell_integration_by_parts_c1`,
    and `CylinderGreen.spaceDeriv_c1_lift` supplied all mollification and `C¹` periodic test tools
    needed for Results 1–2.
  - **No import collision:** Importing `AnalysisBase.Sobolev.CylinderSmoothing` together with
    `AnalysisBase.Sobolev.CylinderW2p` caused **no** declaration clash (`CylinderW2p` has no
    duplicate copy of `ae_hasWeakDeriv_of_hasWeakSpaceDeriv`, and keeping `CylinderW2p` and
    `TorusW2p` qualified avoids any collision between `CylinderSlicewise.SpaceW2p` / `ParabolicW2p`
    and `CylinderW2p.SpaceW2p` / `ParabolicW2p`).

## Deferred Bochner-space identification (notes for the follow-up task)

Per the task specification, identifying `SpaceW1p d T p` / `SpaceW2p d T p` with Bochner
`Lp (Torus.W1p d p) p (volume.restrict (Ioo 0 T))` spaces is left to a separate task. Useful facts
for that task:

- **Separable finite exponents (`1 ≤ p < ∞`):** `Torus.W1p d p` and `TorusW2p.W2p d p` are
  separable Banach spaces (`Lp.SecondCountableTopology`), and `Torus.testPairing` against a
  countable dense family of smooth periodic functions (or the countable family `B` used inside
  `ae_hasWeakDeriv_of_hasWeakSpaceDeriv`, or `HasCompactSupport`/`SmoothPeriodic` Fourier modes)
  separates points of `SpatialLp d p`. By Pettis's measurability theorem, weak measurability of
  `t ↦ Torus.ofWeakGradient ...` against those pairings follows immediately from
  `AEStronglyMeasurable.integral_prod_right'` on the cylinder functions.
- **Non-separable endpoint (`p = ∞`):** `L^∞(torusMeasure d)` and `Torus.W1p d ⊤` are not
  separable (for `d ≥ 1`), so Bochner `AEStronglyMeasurable (Ioo 0 T → L^∞(𝕋ᵈ))` requires
  essential separability of the range on `(0, T)`. Simple travelling-step functions such as a
  smoothed/continuous shift family indexed by `t` fail Bochner strong measurability in `L^∞(𝕋ᵈ)`
  while belonging to `SpaceW1p d T ⊤` / `SpaceW2p d T ⊤`, so at `p = ∞` the Bochner space is
  strictly smaller than the product-measure Sobolev space.
- Notice `MemLp` in Mathlib `v4.35.0` is `def MemLp f p μ := eLpNorm f p μ < ∞` directly.

## New public definitions requiring owner approval

`lean/AnalysisBase/Interface/Lp/Iterated.lean` introduces no new definitions. In
`lean/AnalysisBase/Sobolev/CylinderSlicewise.lean`, all helper lemmas are `private`; the new public
definitions/abbreviations requiring owner approval are:

- `AnalysisBase.Sobolev.CylinderSlicewise.SpaceW1pJet`
- `AnalysisBase.Sobolev.CylinderSlicewise.weakSpaceGradientGraph`
- `AnalysisBase.Sobolev.CylinderSlicewise.SpaceW1p`
- `AnalysisBase.Sobolev.CylinderSlicewise.SpaceW1p.value`
- `AnalysisBase.Sobolev.CylinderSlicewise.SpaceW1p.gradient`
- `AnalysisBase.Sobolev.CylinderSlicewise.SpaceW1p.ofWeakSpaceGradient`
- `AnalysisBase.Sobolev.CylinderSlicewise.SpaceW1p.ofSobolevGraph`
- `AnalysisBase.Sobolev.CylinderSlicewise.SpaceW2p.toSpaceW1p`

## Verification

- `python3 tools/mfg.py fix --dry-run`: `Nothing to fix.`
- `python3 tools/mfg.py preflight`: `Pre-flight: no problems found. This doesn't compile anything: mfg.py check does.`
- `python3 tools/mfg.py with-slot --light --purpose "Build CylinderSlicewise and check_axioms" -- lake build AnalysisBase.Interface.Lp.Iterated AnalysisBase.Sobolev.CylinderSlicewise check_axioms`: `Build completed successfully (9087 jobs).`
- `python3 tools/mfg.py with-slot --light --purpose "Check axioms for CylinderSlicewise and Iterated" -- lake exe check_axioms AnalysisBase.Interface.Lp.Iterated AnalysisBase.Sobolev.CylinderSlicewise`: `check_axioms: OK (1224 declarations)`
- Proposal signature verification script against `docs/proposals/CYLINDER-SLICEWISE-SOBOLEV.md`: `Found 13 Lean signature code blocks in proposal. ALL signature blocks match Lean source byte-for-byte!`

## Uncertainty

None.
