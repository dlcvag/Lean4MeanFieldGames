# TORUS-SOBOLEV-STATEMENTS report

Date: 4 November 2026. Agent: Codex.
Branch: `work/TORUS-SOBOLEV-STATEMENTS`.
Baseline: `4ae3d023340951e2fb90843327c9cdf8c24f59e2`.

## Completed work

The first command was `git branch --show-current`; it printed the required branch.
The initial working tree was clean. Read `AGENTS.md`, the delegated task, relevant
`plan.md` rules, `docs/TORUS_SOBOLEV.md`, and `docs/TORUS_MODEL.md` before preparing
`docs/proposals/TORUS-SOBOLEV-STATEMENTS.md`.

The proposal classifies every public theorem/lemma in the eight requested torus
modules: 170 theorems/lemmas, plus the Sobolev completeness instance. It contains
54 proposed note groups and retains the two already existing Young note groups.
It displays 86 exact existing declaration headers: 83 newly proposed theorem
signatures, the completeness instance, and the two existing Young theorems.
The other 85 public theorems have explicit reasons to remain internal or definition
behavior without standalone theorem notes. Related behavior laws share a note group.
Private helpers and local instances are also explicitly excluded from book promotion.
Cylinder modules and stationary-paper promotion are outside this task.

Every proposed group has a readable statement, a note identifier, source/fidelity
information, and the exact existing signature(s), with namespace and needed context.
The proposal records semantic definition dependencies, endpoint restrictions, norm
conventions, and the separation between genuine integrability theorems and identities
of totalized integrals. It flags the future independent-challenge import work; the
verification imports are not offered as challenge imports.

Three parallel read-only reviews covered domain/weak-derivative statements,
smoothing/Young statements, and lattice/Poincaré statements. I reviewed the Sobolev
graph/density modules and assembled the proposal. The reviewers also checked the
finished prose. This is internal quality control, not a recorded cross-family fidelity
audit or approval.

Only these repository files were written:

- `docs/proposals/TORUS-SOBOLEV-STATEMENTS.md`
- `delegated/TORUS-SOBOLEV-STATEMENTS/REPORT.md`

No Lean, challenge, definition note, bibliography, review, ledger, generated book,
pin, or shared Mathlib-store file was edited. No push or landing was performed.

## Source verification

Read the supplied PDFs from the main checkout at
`literature/books/foundations/`.
Each file's SHA-256 matched its existing paper-registry record:

| Book | Existing key | SHA-256 |
|---|---|---|
| Brezis 2011 | `brezisFunctionalAnalysisSobolev2010` | `1575d1bf37916451e25dcec1d683ba20818466b93bec56ec751eb7dbc647e21f` |
| Evans, 2nd ed., 2010 | `evansPartialDifferentialEquations2010` | `88d510234ece42191db68d3c78dfe3a2b98b247366bfbb09c549403b7a53d652` |
| Evans–Gariepy, revised ed., 2015 | `evansgariepy2015` | `97ae1246fec02b56b53f5e56af16cc4b8a760851d38b40a8facf8210cf14bbbc` |

Used the PDF skill for read-only extraction/rendering, with all scratch output outside
the repository. Verified relevant numbers and printed pages, and checked formulas and
endpoints visually. The proposal gives precise references wherever identified and
explicitly calls project-specific statements local adaptations. It does not invent
numbers for torus/representation theorems absent from the books. No source prose beyond
short result statements was copied; readable statements are written for the actual Lean.

## Compilation and checks

Pin: Lean `v4.35.0`, Mathlib `v4.35.0`, revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

Disposable verification directory:

`/var/folders/01/lmz3fhm960n0nq5l4gj5dbgw06flwd/T/torus-statements-p07_2acm`

Copied this clone's `lean/`, `tools/`, Lake configuration/manifest and Lean pin there,
linked its packages directory to the same read-only shared store, and seeded only the
disposable build cache from the main checkout. Lake then checked the target modules.
Every copied Lean source file was compared byte-for-byte with this clone after validation.
No build output was created in this task repository.

Commands and outcomes:

1. `python3 tools/mfg.py doctor` in the task checkout: **passed**.
2. In the disposable directory, the targeted build below: **passed**, 9064 jobs
   checked/replayed. Existing Mathlib module-system import warnings were informational.
3. `lake env lean AllSignatures.lean` in that directory: **passed**, exit 0, empty final
   log. This verifies all 86 displayed declaration types using their existing constants.
4. Structural checks: **passed**. All 170 public theorem/lemma source lines are covered;
   every displayed header matches its source; all 86 displayed headers match the compiled
   manifest; all three cited keys resolve; all 54 proposed note-group names are free of
   case-insensitive vault collisions; only the two retained Young note names already exist.
5. `git diff --check` and an explicit trailing-whitespace scan of both new files: **passed**.
   Final scope checks are recorded below.

```bash
lake build AnalysisBase.Domains.TorusModel AnalysisBase.Domains.TorusWeakDerivative \
  AnalysisBase.Domains.TorusSmoothing AnalysisBase.Domains.PeriodicConvolution \
  AnalysisBase.Sobolev.Torus AnalysisBase.Sobolev.TorusDensity \
  AnalysisBase.Sobolev.TorusLattice AnalysisBase.Sobolev.TorusPoincare
```

`AllSignatures.lean` contains no `sorry` or new mathematical proofs. It abstracts each
source header into its full dependent function type and checks `@Existing.declaration`
against that type. The TorusBump theorem retains its implicit section variable `d`.
The Young headers use their exact source-local notation, including the surrounding
`quotPrecheck` setting. The anonymous completeness instance was resolved through the
compiled namespace to its actual generated name, shown below.

The initial scratch harness exposed three transcription-context issues: greedy attribute
stripping swallowed some binders; Young's local notation needed its source `quotPrecheck`
setting; and the anonymous instance's generated name was longer than a conventional guess.
The harness was fixed, without altering source headers or Lean files, and the final full
86-signature compilation passed. These were harness issues, not missing proofs.

Final verification-file SHA-256:
`193a62bddf01ca0264309eea35255d5848c93b576983367949a3c6a762f1cf91`.
The final prose corrections leave that successfully compiled file byte-identical.
The scratch log is `signature-check.log`; the extracted inventory is `inventory.json`.
Scratch files are temporary evidence, not repository deliverables.

The full mutating `mfg.py check` and tooling unit suite were not rerun: this task changes
only two Markdown documents, and the required evidence is the selected-module build,
all displayed signature checks, source comparison, and file-scope checks. No claim of a
new whole-project gate pass or new mathematical audit is made.

## Complete signature-check manifest

Every declaration in the following list was compiled; the proposal contains its full
source header. Prefixes are shown explicitly where a file's namespace differs from its
module name.

### `AnalysisBase.Domains.TorusModel`

- `AnalysisBase.Domains.translate_eLpNorm`
- `AnalysisBase.Domains.torusTranslate_isometry`
- `AnalysisBase.Domains.periodic_ibp_1d`
- `AnalysisBase.Domains.periodic_ibp_line`
- `AnalysisBase.Domains.torusTranslate_continuous`
- `AnalysisBase.Domains.integral_lift`
- `AnalysisBase.Domains.fourier_lift`
- `AnalysisBase.Domains.quotient_eLpNorm`
- `AnalysisBase.Domains.torusQuotient_measurePreserving`
- `AnalysisBase.Domains.integral_partialDeriv_eq_zero`
- `AnalysisBase.Domains.periodic_cell_integration_by_parts`
- `AnalysisBase.Domains.lift_ae_eq_iff`

### `AnalysisBase.Domains.TorusWeakDerivative`

- `AnalysisBase.Domains.hasWeakDeriv_congr`
- `AnalysisBase.Domains.HasWeakDeriv.integral_eq`
- `AnalysisBase.Domains.SmoothPeriodic.hasWeakDeriv`
- `AnalysisBase.Domains.TorusBump.ae_eq_of_integral_smoothPeriodic_eq`
- `AnalysisBase.Domains.HasWeakDeriv.unique`
- `AnalysisBase.Domains.HasWeakDerivLp.unique`

### `AnalysisBase.Domains.TorusSmoothing`

- `AnalysisBase.Domains.cellKernel_convolution_lift`
- `AnalysisBase.Domains.smoothPeriodic_convolution`
- `AnalysisBase.Domains.cellKernel_smoothing`
- `AnalysisBase.Domains.integrable_torusAverage`
- `AnalysisBase.Domains.torusAverage_tendsto`
- `AnalysisBase.Domains.torusDistanceKernel_properties`
- `AnalysisBase.Domains.torusDistanceAverage_tendsto`

### `AnalysisBase.Domains.PeriodicConvolution`

- `AnalysisBase.Domains.young_periodic`
- `AnalysisBase.Domains.young_periodic_L1`

### `AnalysisBase.Sobolev.Torus`

- `AnalysisBase.Sobolev.Torus.mem_weakGradientGraph_iff`
- `AnalysisBase.Sobolev.Torus.weakGradientGraph_closed`
- `AnalysisBase.Sobolev.Torus.instCompleteSpaceSubtypeAmbientMemSubmoduleRealW1p`
- `AnalysisBase.Sobolev.Torus.hasWeakDeriv`
- `AnalysisBase.Sobolev.Torus.value_injective`
- `AnalysisBase.Sobolev.Torus.value_ofSmooth`
- `AnalysisBase.Sobolev.Torus.gradient_ofSmooth`
- `AnalysisBase.Sobolev.Torus.norm_value_le`
- `AnalysisBase.Sobolev.Torus.norm_gradient_le`
- `AnalysisBase.Sobolev.Torus.norm_eq`
- `AnalysisBase.Sobolev.Torus.memLp_gradientField`
- `AnalysisBase.Sobolev.Torus.norm_gradient_le_gradientLp`
- `AnalysisBase.Sobolev.Torus.integral_gradient_eq_zero`
- `AnalysisBase.Sobolev.Torus.value_const`
- `AnalysisBase.Sobolev.Torus.value_const_eq`
- `AnalysisBase.Sobolev.Torus.gradient_const`
- `AnalysisBase.Sobolev.Torus.norm_const`
- `AnalysisBase.Sobolev.Torus.reflexive`
- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_weak_limit`
- `AnalysisBase.Sobolev.Torus.separableSpace`
- `AnalysisBase.Sobolev.Torus.separableSpace_dual`
- `AnalysisBase.Sobolev.Torus.exists_subseq_weakly_tendsto`
- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_integral_eq`
- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_translate`
- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_torusTranslate`
- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_torusAverage`

### `AnalysisBase.Sobolev.TorusDensity`

- `AnalysisBase.Sobolev.TorusDensity.integrable_convolution_prod`
- `AnalysisBase.Sobolev.TorusDensity.torusAverage_ae_eq_convolution`
- `AnalysisBase.Sobolev.TorusDensity.continuous_convolution`
- `AnalysisBase.Sobolev.TorusDensity.torusDistanceConvolution_tendsto`
- `AnalysisBase.Sobolev.TorusDensity.contDiff_convolution_lift`
- `AnalysisBase.Sobolev.TorusDensity.torusAverage_ae_eq_smoothConvolution`
- `AnalysisBase.Sobolev.TorusDensity.torusSmoothKernel_properties`
- `AnalysisBase.Sobolev.TorusDensity.torusSmoothAverage_tendsto`
- `AnalysisBase.Sobolev.TorusDensity.value_ofSmooth_smoothConvolution`
- `AnalysisBase.Sobolev.TorusDensity.gradient_ofSmooth_smoothConvolution`
- `AnalysisBase.Sobolev.TorusDensity.smoothApproximation_tendsto`
- `AnalysisBase.Sobolev.TorusDensity.denseRange_ofSmooth`
- `AnalysisBase.Sobolev.TorusDensity.exists_smooth_norm_sub_lt`

### `AnalysisBase.Sobolev.TorusLattice`

- `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_comp_smooth`
- `AnalysisBase.Sobolev.TorusLattice.value_compSmooth`
- `AnalysisBase.Sobolev.TorusLattice.gradient_compSmooth`
- `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_posPart`
- `AnalysisBase.Sobolev.TorusLattice.value_posPart`
- `AnalysisBase.Sobolev.TorusLattice.gradient_posPart`
- `AnalysisBase.Sobolev.TorusLattice.value_abs`
- `AnalysisBase.Sobolev.TorusLattice.gradient_abs`
- `AnalysisBase.Sobolev.TorusLattice.value_inf`
- `AnalysisBase.Sobolev.TorusLattice.gradient_inf`
- `AnalysisBase.Sobolev.TorusLattice.posPart_sub_neg_posPart`
- `AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_on_zero`

### `AnalysisBase.Sobolev.TorusPoincare`

- `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_one`
- `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_power`
- `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare`
- `AnalysisBase.Sobolev.TorusPoincare.mean_apply`
- `AnalysisBase.Sobolev.TorusPoincare.centeredValue_ae_eq`
- `AnalysisBase.Sobolev.TorusPoincare.poincare`
- `AnalysisBase.Sobolev.TorusPoincare.poincare_gradientLp`
- `AnalysisBase.Sobolev.TorusPoincare.poincare_eLpNorm`

## Uncertainties and surprises

The remaining decisions concern editorial granularity and later promotion, not uncompiled
proposed signatures. Some representation and behavior groups could be merged into existing
definition notes. For local bridges, explicit kernels, Fourier compatibility and exact
Poincaré constants, no identical numbered textbook theorem was identified; the proposal
states that limitation rather than supplying a guessed citation. Definition closure and
independent challenge extraction still require later work under the normal review process.

The task's premise is only partly current: both periodic Young theorems already have
notes, challenges and proved/approved ledger entries. The earlier model report's missing
average/convolution identification is now supplied by `TorusDensity`. Completeness is an
anonymous instance rather than a named theorem. The interval helper
`eLpNorm_sub_mean_le_deriv` exposes a private abbreviation and is properly kept internal.
The current graph norm is a maximum norm, so it is not the standard Hilbert norm at p=2.

The textbook OCR can change mathematical scope: Evans's approximation results include
p=1, and his general Poincaré theorem includes p=∞, despite some OCR-rendered strict
inequalities. Page images were used to resolve these. The present Lean Poincaré theorem
still excludes infinity except for its separate one-dimensional smooth result.

## Repository text that looks like instructions outside this task

The historical model/Sobolev reports recommend finishing further Lean theorems,
promoting or relocating definitions, and updating `NOTICE.md` for provenance.
Those are outside the two-file packet. They were treated as historical source data;
none was followed. No other suspicious instruction was encountered in the mathematical
sources. This report explicitly alerts the person to those out-of-scope recommendations.

## Commit and final scope

The requested staging command was attempted for only the two allowed files:

```bash
git add -- docs/proposals/TORUS-SOBOLEV-STATEMENTS.md \
  delegated/TORUS-SOBOLEV-STATEMENTS/REPORT.md
```

It exited 128: `Unable to create .../.git/index.lock: Operation not permitted`.
The sandbox blocks `.git` writes, so the finished work is **uncommitted and unstaged**
on `work/TORUS-SOBOLEV-STATEMENTS`. No commit or push was performed. A suitable later
commit subject is `docs(sobolev): propose existing torus theorem statements`, with
trailer `Agent: codex`.

The final Git status contains exactly the two allowed new Markdown files. Both files
passed the whitespace scan; `git diff --check` passed, the tracked diff is empty, and
the staged diff is empty. The branch and baseline commit are unchanged.
