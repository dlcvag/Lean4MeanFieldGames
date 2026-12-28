# GU-GAMMA-POWER report

Date: 4 November 2026. Branch verified before reading or changing files:
`work/GU-GAMMA-POWER`.

## Deliverables

All four P1–P4 statements from `GU_EARLY_PLAN.md`, section 6, are stated as
independent challenges and proved in `AnalysisBase.Convex.GammaPower`:

- `continuous_norm_rpow_smul`
- `norm_norm_rpow_smul`
- `inner_norm_rpow_smul_sub_nonneg`
- `inner_norm_rpow_smul_sub_lower_bound`

Every binder and hypothesis is preserved, with only the requested namespace
change from `GUPlan.Monotone` to `AnalysisBase.Convex`. The JSON lists all four
targets and the project's three permitted axioms. The challenge imports only
Mathlib; the production module also imports only Mathlib. Its two auxiliary
lemmas are private. There are no new persistent definitions or pending-packet
dependencies. The production file is 130 lines, with no lines over 100 columns.

The four theorem notes follow the template and have `review: "agent"`, the
canonical key `gomesExistenceStructureFirstOrder2026`, precise readable
statements, proof ideas, source correspondence, and the Lean names. This
metadata is not a recorded fidelity approval.

## Proofs and reuse

Mathlib and the existing `lean/AnalysisBase/` code were searched first. The
proofs reuse Mathlib's norm, real-power, inner-product, continuity, conjugate
exponent, and Young-inequality APIs.

- P2 follows from `norm_smul` and `Real.rpow_add_one'`, whose side condition
  handles zero as well as positive norms.
- P1 uses P2 to reduce continuity at zero to the positive power `γ - 1`.
  Away from zero, continuity of the scalar factor and scalar multiplication
  applies directly.
- P3 bounds the crossed inner products by Cauchy–Schwarz. The remaining
  expression is bounded below by
  `(‖x‖^(γ-1) - ‖y‖^(γ-1)) * (‖x‖ - ‖y‖)`, which is nonnegative by
  monotonicity of positive powers.
- P4 expands the pairing, bounds both crossed terms by Cauchy–Schwarz, and
  uses scaled Young inequalities to absorb each into `¼‖x‖^γ`. The sum of
  the two nonnegative remainder constants is chosen before either vector.

The private scaled-Young helper adapts the existing proof in
`lean/Papers/FerreiraGomesUcer2025/PilotReprove.lean`, lines 81–99, accepting
a supplied conjugate-exponent pair. No paper module is imported into
AnalysisBase. No private copy of a result from a pending packet was needed.

## Fidelity and the owner's points

Owner point 5 is followed exactly: the combined power-vector expression is
zero at the origin and continuous for every `γ > 1`. In particular, no
`γ ≥ 2` assumption is added when the isolated scalar factor would be singular
in conventional notation. The proofs explicitly cover zero and `γ = 2`.

For P4, the fixed coefficient `1/2` and homogeneous remainder `C‖y‖^γ` are
the plan's recommended form. The paper specializes to bounded terminal data
and uses unspecified constants. The note explains this difference and the
constant enlargement discussed in owner point 3. None of the four planned
statements was false or vacuous, and no correction or weakening was needed.

The cited `main.tex` lines are 1548 for P1, 1516–1517 for P2, 1516–1519 for
P3, and 1542–1544 for P4. The source SHA-256 was verified as
`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
The plan supplies no separate book citation or book line references for
P1–P4; none were invented.

A second agent performed a read-only comparison of the signatures, proofs,
notes, and source passages, finding no discrepancies or zero-case issues.
This was an internal review, not an independent-family fidelity audit; no
approval or audit record was created.

The planning document also describes future Spec/Interface promotion for
G1/G2. Those directions lie outside this packet and were treated as planning
data, not acted on. No existing challenge, Spec, Interface, bibliography,
toolchain, shared Mathlib store, ledger, or review record was changed.

## Validation

Completed checks:

- `python3 tools/mfg.py doctor`: passed.
- Source, import-layering, structure, dependency, and registry checks: passed.
- `lake build AnalysisBase.Convex.GammaPower Challenges.AnalysisBase.Convex.GammaPower
  check_challenge check_axioms`: passed. Only the expected challenge `sorry`
  warnings and the repository's existing Mathlib module-system advisory appeared.
- `lake exe check_challenge Challenges/AnalysisBase/Convex/GammaPower.json`:
  all four declarations passed.
- `lake exe check_axioms AnalysisBase.Convex.GammaPower`: passed,
  checking 13 declarations, including generated proof declarations.

The full `python3 tools/mfg.py check` ran in the temporary snapshot
`/private/tmp/gu-gamma-check-9v7irb7j`, because it regenerates the entire vault,
book, and ledger, outside this task's allowed paths. That snapshot contains
the same Lean, challenges, notes, tools, pins, and Git history, with the same
read-only Mathlib store. Generated output outside the eight allowed paths
was not copied back. The four allowed notes receive their generated formal
status sections from this snapshot.

The initial cold full build was interrupted and restarted with copied existing
project build artifacts. Lake validates their source and dependency traces;
the full check still performs its exports, challenge comparisons, axiom checks,
and kernel replay. Neither the original build cache nor the shared Mathlib
store was changed by this copying.

`python3 -m unittest discover -s tests` ran 361 tests: 359 passed and two
failed. Both failures were reproduced unchanged in a clean `git archive HEAD`
snapshot at `/private/tmp/gu-gamma-baseline-jwprq1w1`:

1. `test_coherence.DelegationTests.test_packets_only_allow_paths_outside_the_trusted_layers`
   rejects an existing packet's allowed path
   `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`.
2. `test_landing.PacketMigrationTests.test_every_note_of_a_delegated_challenge_is_covered`
   finds `PERIODIC-YOUNG-L1` absent from the task list of the existing
   `delegated/SPEC-SOBOLEV-BV/packet.toml`.

These are baseline delegation-data/test inconsistencies outside this packet's
authorized files. The baseline failure log is
`/private/tmp/gu-gamma-baseline-tests.log`.

The completed full check passed every challenge comparison, the axiom check
for all 1,225 production declarations, and kernel replay of all 1,225
declarations in 49 modules (340 seconds for replay). It exited 1 on eight
coherence errors: each of the four notes points to the grouped
`GU-GAMMA-POWER` task, whose existing `note` and `challenge` fields are empty.
The checker expects a separate matching task record for each theorem.

This cannot be repaired within the eight-file allowlist: task records and
the packet's task list are outside it. Removing the notes' task links was
also checked and rejected by the current coherence implementation, even
for proved results, as "a stated target has no task". The notes retain the
accurate packet link. Integration needs per-result task metadata and updated
packet coverage; no such files were changed here. The full repository gate
therefore remains blocked by task metadata, not by any of the four proofs.

The first book rendering also found that the converter requires `$$` display
math rather than `\[` delimiters. All four notes now use the supported
format. A subsequent full-check attempt was stopped once the immutable-scope
task-metadata blocker was confirmed; no Lean source had changed since the
successful challenge, axiom, and replay checks. The final
`python3 tools/mfg.py refresh` uses those current exports to regenerate and
verify the corrected book rendering. Both `book_of_results.pdf` and
`status_edition.pdf` compiled successfully. Refresh then reported exactly the
same eight task-metadata coherence errors, with no rendering errors. The log
is `/private/tmp/gu-gamma-final-refresh.log`. The four generated note sections
identify the results as proved with wording under review; only those four
notes were copied back from the regenerated output.

Final checks confirmed that the Lean and JSON files exactly match the
validated snapshot, all challenge configurations passed, and exactly the
eight authorized files are changed, with clean whitespace.

## Commit and scope

Only the eight authorized files are changed. Staging that explicit list failed:

```text
fatal: Unable to create '.../GU-GAMMA-POWER/.git/index.lock': Operation not permitted
```

The sandbox therefore leaves the work uncommitted on `work/GU-GAMMA-POWER`.
Nothing was pushed or landed. Suggested commit subject:
`feat(convex): prove gamma-power map estimates`, with trailer `Agent: codex`.
