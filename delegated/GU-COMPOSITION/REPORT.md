# GU-COMPOSITION report

Date: 4 November 2026. Branch: `work/GU-COMPOSITION`.
Base commit: `cbf335d517a8d71730a2354e16439a8dcb999903`.
Lean and Mathlib: `v4.35.0`.

## Deliverables

Implemented the six planned statements, with independent challenges, JSON target lists,
and one vault note per theorem:

- M1: `AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density`.
- M2: `AnalysisBase.Lp.aestronglyMeasurable_gradient_sections`.
- M3: `AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean`.
- L1: `AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth`.
- L2: `AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth`.
- L3: `AnalysisBase.Lp.integrable_mfg_segment_majorant`.

All signatures preserve every binder and hypothesis from sections 5 and 8 of
`~/WorkLocal/lean4mfg/delegated/GU-EARLY-PLAN/docs/GU_EARLY_PLAN.md`,
changing only its scratch namespace to `AnalysisBase.Lp`. No existing challenge,
`Spec`, or `Interface` was changed. Every note has `review: "agent"`; no approval
or formal fidelity-audit record was created. The six completed theorem notes leave
`task` empty: the packet-level task has no individual note/challenge association,
so linking each note to it would violate the bidirectional task-coherence check.

## Proofs and fidelity

M1 derives the relative NNReal measure's finiteness on compact sets and full support
inside the proof. Every nonempty relative neighborhood contains a positive-length
right interval, also at zero. Fubini gives almost every parameter section; density
and almost-everywhere continuity recover every section.

M2 uses directional difference quotients along Euclidean coordinate vectors and
`HasGradientAt` evidence, then assembles their measurable limits. It does not use
a zero value for an undefined derivative. M3 applies the existing
`AnalysisBase.Lp.aestronglyMeasurable_nemytskii` coordinatewise.

L1–L3 reuse Mathlib's `MemLp.norm_rpow_div`, domination, scalar multiplication,
and Holder products. Private helpers prove the real exponent identities and
construct the needed Holder instances internally. There are no imports or private
copies from another pending packet, and no cross-paper imports.

The plan's owner points 1–2 are followed: use its explicit relative product
measurability convention and retain density zero. No finite-measure assumption,
`gamma >= 2` restriction, or gradient-measurability premise was added. L3 proves
integrability of the displayed candidate majorant; the separate pointwise segment
domination and dominated-convergence application remain downstream, exactly as
its signature specifies. No false or vacuous planned statement was found.

Sources in the notes use the existing key
`gomesExistenceStructureFirstOrder2026` and the plan's `main.tex` references:
206 for M1; 206, 1477 and 1497 for M2; 1477–1497 for M3; 616 and 1472–1475
for L1; 615 and 1477–1479 for L2; 1497 for L3. The plan provides no book
reference or book line numbers for these six deliverables, so none was invented.

The reference plan also directs future G1/G2 work to expose cylinder definitions
through `Spec`/`Interface`. That instruction concerns another packet; it was
treated as out-of-scope data and not acted on.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- Source, import, structure, dependency, and registry scans: passed.
- The required combined build of both production modules, both challenge modules,
  `check_challenge`, and `check_axioms`: passed.
- Composition challenge comparison: all three targets passed.
- Composition axiom check: passed (12 declarations).
- Growth challenge comparison: all three targets passed.
- Growth axiom check: passed (7 declarations).
- Full-project kernel replay: passed (1,223 declarations in 50 modules).
- Full-project axiom check: passed (1,223 declarations).
- Both generated book PDFs built in the validation snapshot.
- `python3 tools/mfg.py check`: exit 1, with exactly six coherence failures:
  `a stated target has no task`, one for each new theorem. Every mathematical
  verification stage passed. The metadata blocker is explained below.
- `python3 -m unittest discover -s tests`: 361 tests, 359 passed, 2 failed.
  Both failures reproduce unchanged in a clean archive of the base commit (see below).

The exact successful Lean commands were:

```bash
lake build AnalysisBase.Lp.CaratheodoryComposition \
  Challenges.AnalysisBase.Lp.CaratheodoryComposition \
  AnalysisBase.Lp.GrowthExponents Challenges.AnalysisBase.Lp.GrowthExponents \
  check_challenge check_axioms
lake exe check_challenge Challenges/AnalysisBase/Lp/CaratheodoryComposition.json
lake exe check_axioms AnalysisBase.Lp.CaratheodoryComposition
lake exe check_challenge Challenges/AnalysisBase/Lp/GrowthExponents.json
lake exe check_axioms AnalysisBase.Lp.GrowthExponents
```

The build's remaining warnings are the repository's existing `import Mathlib`
module advisory, the intentionally unproved challenge targets, and two unused
`hC` binders retained verbatim from the planned contracts. No library proof
contains `sorry`.

The repository-wide `mfg.py check` refreshes all notes, the ledger, and generated
book files. To preserve the task's explicit file allowlist, it is run in a
throwaway snapshot under `/private/tmp`, containing the same source tree and
using the existing read-only Mathlib store. Its independent build cache was seeded
from the main checkout with `mfg.seed_build`; Lake validates source/dependency
hashes, and the check replays the declarations through the kernel. Only the six
allowed notes' generated sections were copied back. The validation tree is
`/private/tmp/GU-COMPOSITION-check-bjuupzpc`; the final command log is
`/tmp/GU-COMPOSITION-full-check-final.log`.

## Integration blockers outside this packet's allowlist

The coherence check requires `task` even when it has just classified a theorem as
`proof checked` (`tools/coherence.py:197–198`). This conflicts with the rule in
`plan.md` that an already proved result needs no task. The existing
`tasks/GU-COMPOSITION.toml` has empty `note` and `challenge` fields; linking all
six notes to it instead produces mismatched task back-references. Consequently,
no truthful note-only change can satisfy the current checker. Integration needs
an authorized tooling correction consistent with the plan, or six individual task
records and the corresponding packet migration. Neither `tools/` nor `tasks/`
is in this task's file allowlist, so neither was changed.

The two Python test failures are unrelated baseline packet inconsistencies:

1. `test_coherence.DelegationTests.test_packets_only_allow_paths_outside_the_trusted_layers`
   rejects the already existing allowed path
   `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`.
2. `test_landing.PacketMigrationTests.test_every_note_of_a_delegated_challenge_is_covered`
   finds `PERIODIC-YOUNG-L1` missing from the task list of
   `delegated/SPEC-SOBOLEV-BV/packet.toml`.

Both exact tests failed with the same messages in the untouched base-commit
archive `/private/tmp/GU-COMPOSITION-baseline-6mv2w86o`; the reproduction log is
`/tmp/GU-COMPOSITION-baseline-tests.log`. These files and tests were left unchanged.

All six mathematical deliverables are complete. Full gate success remains
blocked by the task metadata/tooling issue above, not by a proof or contract failure.

## Git status

The final scope check confirmed exactly the thirteen authorized files are changed,
with no trailing whitespace and no Lean line exceeding 100 columns. The sandbox exposes
this clone's `.git` as read-only, so the work is left uncommitted for
`commit-worker GU-COMPOSITION`. Nothing has been pushed or landed on `main`.
