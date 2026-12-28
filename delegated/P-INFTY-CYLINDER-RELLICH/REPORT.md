# P-INFTY-CYLINDER-RELLICH report

Implemented on `work/P-INFTY-CYLINDER-RELLICH`, verified before reading task files.

## Step 1: pure extraction

Moved the following declarations from `CylinderRellich.lean` to `CylinderSmoothing.lean`,
in namespace `AnalysisBase.Sobolev`, without changing their statements or proof bodies.
They are public and have docstrings so the finite and endpoint proofs can share them:

- `ae_integral_smoothPeriodic_of_hasWeakSpaceDeriv`,
  `ae_hasWeakDeriv_of_hasWeakSpaceDeriv` (needed for endpoint spatial slices);
- `timeBump`, `timeKernel`, `continuous_timeKernel`, `timeKernel_nonneg`,
  `timeKernel_support`, `integral_timeKernel`;
- `timeSmooth`, `aestronglyMeasurable_timeSmooth`, `timeSmooth_congr_ae`,
  `norm_timeSmooth_canonicalRep_sub_le`;
- `exists_torus_kernel`, `integrable_continuous_mul_cylinder`;
- `spaceTimeSmooth`, `aestronglyMeasurable_spaceTimeSmooth`,
  `spaceTimeSmooth_eq_torus_integral`, `integral_norm_le_of_cylinderLp`.

After the extraction, `CylinderRellich.lean` had 943 lines and `CylinderSmoothing.lean`
had 387. The required build of both modules passed before any endpoint proof was written.
An initial extraction build found a missing unnamed-section `end` and an overlong new
docstring; both were fixed before the successful build. No challenge statement changed
in this step.

## Endpoint proof and adaptations

The endpoint uses route (a) throughout. All statements below are in namespace
`AnalysisBase.Sobolev`.

| Declaration | Implementation and provenance |
|---|---|
| `ae_memLp_slice_top` (private) | New essential-supremum slice bound from Mathlib Fubini and `ae_le_eLpNormEssSup`; replaces the finite-power calculation in `ae_memLp_slice_of_memLp`. |
| `eLpNorm_timeSmooth_sub_le_top` | Adapts the original `eLpNorm_timeSmooth_sub_le` (old line 607). The moved pointwise canonical-representative estimate and the global derivative bound give the factor `2 * θ * T`. |
| `eLpNorm_cylinder_space_translate_sub_le_top` | Adapts the slice construction in `cylinder_spatial_translation_power` and the finite `eLpNorm_cylinder_space_translate_sub_le` (old lines 342 and 394). Uses the existing `norm_torusTranslate_value_sub_le_top` from `TorusLipschitz.lean` on almost every slice. |
| `eLpNorm_spaceTimeSmooth_sub_le_top` | Adapts the original `eLpNorm_spaceTimeSmooth_sub_le` (old line 802), retaining the measurable representatives and averaged pointwise error. Uses the existing all-exponent `AnalysisBase.Lp.eLpNorm_lintegral_le` from `MinkowskiIntegralTop.lean` instead of power estimates. |
| `exists_finite_net_spaceTimeSmooth` | After the successful pure-move build, moved this helper from `CylinderRellich` (old line 933) into `CylinderSmoothing`, made it public, and removed its finite-exponent assumption. Its discretization argument is unchanged; Mathlib `eLpNorm_le_of_ae_enorm_bound` replaces the final power calculation and covers infinity. Both proofs use the same net lemma. |
| `totallyBounded_valueMap_image_top` | Adapts the original `totallyBounded_valueMap_image` (old line 1092), using the three endpoint error bounds and the shared net. The same kernel radii, graph-norm bounds, and triangle estimate give total boundedness. |

The endpoint-specific declarations are in `CylinderRellichEndpoint.lean`; the shared net
is in `CylinderSmoothing.lean`. No jointly Lipschitz cylinder representative was introduced.
`TorusLipschitz.torus_rellich_compact_top` was inspected as the analogous torus result;
no code was imported or adapted from an external repository.

`cylinder_rellich_compact` now dispatches with `eq_or_ne p ⊤`. Its finite branch retains
the existing proof. `cylinder_rellich_subsequence` uses the resulting all-exponent compactness.
The only change inside `cylinder_rellich_strong_weak_limit` is removal of the now-unused
`hp_top` argument at its call to `cylinder_rellich_compact`; its own signature is unchanged.

Final file lengths: `CylinderRellich.lean` 791, `CylinderSmoothing.lean` 536,
`CylinderRellichEndpoint.lean` 386. All are under 1,000 lines.

## Challenge and note changes

- The challenge removes only `(hp : p ≠ ⊤)` from `cylinder_rellich_subsequence`, with
  matching docstrings and module text. No other target statement or definition changed.
  A comment-stripped text comparison checked this exact edit.
- `CylinderRellich.json` and `Cylinder-Rellich-Strong-Weak-Limit.md` are untouched.
- The subsequence note's summary and Statement now include infinity. Its Fidelity section
  names Brezis 9.16 and Evans §5.7 for the endpoint and Brezis 4.26 for the smoothing route,
  explicitly distinguishing the endpoint adaptation from the source's Morrey argument.
  Existing bibliography keys are retained.
- The dated SPEC_CHANGES entry records the stronger statement, R12/W8, the finding folder,
  the route, and no approval.
- The note's generated block is intentionally untouched, as required by the generated-data
  policy. It still displays the old finite-exponent signature and awaits regeneration by
  the project record/export workflow. `refresh` was prohibited for this packet.

No audits or approval records were made. The changed note needs fresh audits before landing.
There is no unresolved mathematical obstruction or uncertainty in the implemented route.

## Source verification

The clone has no `literature/` folder. The books were read from the main checkout's
`literature/books/foundations/` directory, without modifying it. The PDF skill was used
to inspect the formulas visually:

- Brezis (2011), Theorem 9.16, printed p. 285 (PDF p. 300): compactness into continuous
  functions for the supercritical case, including infinity; its proof uses Corollary 9.14
  and Ascoli.
- Evans (2010), §5.7, printed p. 289 (PDF p. 304): the remark explicitly includes infinity
  through Morrey and Arzelà–Ascoli.
- Brezis, Theorem 4.26, printed pp. 111–113 (PDF pp. 126–128): finite-exponent compactness
  by uniformly small smoothing errors and finite coverings of the smoothed family.
  Route (a) adapts this proof structure to the cylinder and essential-supremum estimates;
  it is not a direct application of the finite-exponent theorem or the Morrey proof.

Two incidental source misprints were found and are recorded here because the packet does
not permit editing `paper_registry/misprints/`:

- Evans (2010), printed p. 289, proof paragraph after (6): the Arzelà–Ascoli cross-reference
  prints §C.7; it should be §C.8. Printed p. 718 (PDF p. 727) confirms the location, and the
  endpoint remark on p. 289 itself cites C.8 correctly.
- Brezis (2011), printed p. 285, footnote 16: the regularity exponent prints
  `[m − (n/p)]` although the ambient dimension is named `N`; it should use `N`.
  This is unrelated to the endpoint case proved here.

Neither changes the formal statement or proof. No source statement or proof text was copied
into the repository. The plan's other work items and general instructions outside this packet
were treated as context only; no out-of-scope action was taken.

## Validation

- `python3 tools/mfg.py seed-build`: copied the main checkout's compiled Lean.
- `python3 tools/mfg.py with-slot --purpose P-INFTY-CYLINDER-RELLICH -- lake build
  AnalysisBase.Sobolev.CylinderSmoothing AnalysisBase.Sobolev.CylinderRellich`:
  `Build completed successfully (9071 jobs).`

The sandbox could not write the shared build lock; `with-slot` reported this and used
its built-in fallback. `python3 tools/mfg.py slot` reported the shared slot free.
All Lean commands are serialized in this clone and invoked through the required wrapper.

The generalized net and finite-exponent module built successfully. The first endpoint build
found two elaboration errors (the `MemLp.enorm_toLp` name and multiplication orientation in
an ENNReal bound), both corrected using existing Mathlib lemmas. The endpoint then built
successfully (`9073 jobs`). An unused tactic was removed before final validation. The first
preflight found a 101-column challenge docstring; wrapping it resolved the finding.

The final commands, each through `with-slot --purpose P-INFTY-CYLINDER-RELLICH`, were:

```bash
lake build AnalysisBase.Sobolev.CylinderSmoothing AnalysisBase.Sobolev.CylinderRellichEndpoint AnalysisBase.Sobolev.CylinderRellich Challenges.AnalysisBase.Sobolev.CylinderRellich check_challenge check_axioms
lake exe check_challenge Challenges/AnalysisBase/Sobolev/CylinderRellich.json
lake exe check_axioms AnalysisBase.Sobolev.CylinderRellich
```

Final output:

```text
Build completed successfully (9081 jobs).
PASS AnalysisBase.Sobolev.cylinder_rellich_subsequence
PASS AnalysisBase.Sobolev.cylinder_rellich_strong_weak_limit
check_axioms: OK (789 declarations)
```

The final build reports only the existing Mathlib module-system import warnings and the two
expected `sorry` warnings in the independent challenge. There are no admissions in production.

`python3 tools/mfg.py preflight` passed:

```text
Pre-flight: no problems found. This doesn't compile anything: `mfg.py check` does.
```

`git diff --check` passed. Read-only checks additionally verified:

- all 18 extracted declarations preserve their statements and proof bodies, apart from
  visibility, docstrings and whitespace;
- the challenge's only non-comment edit is removal of the requested binder;
- the strong-weak theorem's only edit is its compactness call;
- only the seven authorized paths are changed;
- all three production files have lines at most 100 columns and contain no forbidden constructs.

No full `mfg.py check`, kernel replay, landing, or audit was run. The requested build,
challenge comparison, axiom check, and preflight are complete and passing.

## Commit and handoff

`git add` of the seven authorized paths was attempted. The sandbox refused it:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

All work is left uncommitted on `work/P-INFTY-CYLINDER-RELLICH`. Suggested commit subject:
`feat(sobolev): include infinity in cylinder Rellich compactness`, with trailer `Agent: codex`.
Nothing was pushed or landed. No review, audit, refutation, queue, budget, store, or replay-cache
records were changed. The remaining project workflow is to commit these authorized files,
regenerate the note's generated block, obtain the required independent audits, and land through
the normal gates.
