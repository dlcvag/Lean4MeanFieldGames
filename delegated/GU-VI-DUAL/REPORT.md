# GU-VI-DUAL report

Date: 4 November 2026. Branch verified before other work: `work/GU-VI-DUAL`.
Base commit: `3aff41492b142f237e18102684c3046218464884`.

## Deliverables

All three requested theorems are stated and proved, with independent challenges, JSON target
lists and one theorem note each:

- `AnalysisBase.Monotone.exists_strong_vi_affine` (V1).
- `AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound` (V2).
- `AnalysisBase.Lp.norm_inner_lpPairing_le` (B1).

Every binder and hypothesis from the supplied plan is preserved, with the requested namespace
changes. No corrected statement, counterexample, additional premise or weakened conclusion was
needed. B2 and all cylinder work remain outside this packet. Only the ten allowed source/report
paths are changed; the challenges are new files, not changes to existing contracts.

## Proofs and provenance

- V1 applies the existing `AnalysisBase.Monotone.exists_strong_vi` to
  `x ↦ A (z₀ + i x)`, using reference point zero. Its explicit injectivity hypothesis is
  retained even though the coordinate proof does not require it.
- V2 adapts the existing
  `Papers.FerreiraGomesUcer2025.PilotReprove.coercive_of_power_lower_bound` argument, with
  an eventual radius condition and `|C|` internally to handle arbitrary real `C`. Mathlib
  supplies divergence of the norm and positive real powers. There is no paper import.
- B1 follows the existing scalar `AnalysisBase.Lp.norm_lpPairing_le` argument, using
  Mathlib's bilinear Hölder map, the Bochner integral bound and `norm_innerSL_le`.

Mathlib and the existing AnalysisBase code were searched first. No pending packet is imported,
and no private copy of a pending result was needed. Production code has no admissions or new
axioms. Notes use `review: "agent"`; no approval or recorded independent audit was performed.
Their `task` fields are empty: the shared packet task has no individual note/challenge, and
linking each theorem to it fails coherence. Proved-result notes do not require a task under
section 4 of `plan.md`; the existing packet still records the delegated assignment. The
current coherence implementation nevertheless requires per-note task records; see the
unresolved integration issue below. The notes' generated sections were produced by the
tools in the validation copy and copied back only for these three allowed notes.

## Source and fidelity

Read `GU_EARLY_PLAN.md` from the absolute path specified by the task, including its points for
the owner. The source key `gomesExistenceStructureFirstOrder2026` exists in the canonical
bibliography. The source `main.tex` SHA-256 matches the plan:
`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.

- V1: paper lines 1130–1140, 1168–1184, 1456, 1545 and 1550.
- V2: paper lines 1534–1546.
- B1: paper lines 1472–1485 and 1516–1517.

The plan supplies no separate book line reference for these deliverables; none was invented.
Following owner point 4, the affine origin is admissible and norms/topology are those of the
coordinate space `X`, transported to `z₀ + i(X)`. No topology on `Y` or general equivalence
of coercivity denominators is assumed. Following point 3, constants in an eventual application
may depend on fixed positive regularization; no uniformity as it tends to zero is asserted.
B1 is a genuine bounded functional, with native integrability, including endpoint exponents,
arbitrary measures and possibly incomplete real inner product spaces.

Internal source/signature review found no defects. The notes explain the intended empty-filter
limit when `K` is bounded, and `0 ∈ K` excludes an empty feasible set. The coercivity proof only
divides after the norm is positive; the pairing bound does not rely on a default zero integral.
This internal review is not the project's independent cross-family fidelity audit.

The plan contains future instructions to expose cylinder definitions through `Spec/Interface`
before G1/G2 challenges. Those instructions are outside this task and were treated only as
future-work data. They were not acted on. No other suspicious instruction was found in the
examined source material.

## Validation

Passed in the delegated clone:

```text
python3 tools/mfg.py doctor
lake build AnalysisBase.Monotone.AffineVariationalInequality \
  Challenges.AnalysisBase.Monotone.AffineVariationalInequality \
  AnalysisBase.Lp.VectorPairing Challenges.AnalysisBase.Lp.VectorPairing \
  check_challenge check_axioms
lake exe check_challenge Challenges/AnalysisBase/Monotone/AffineVariationalInequality.json
lake exe check_axioms AnalysisBase.Monotone.AffineVariationalInequality
lake exe check_challenge Challenges/AnalysisBase/Lp/VectorPairing.json
lake exe check_axioms AnalysisBase.Lp.VectorPairing
```

The comparators reported `PASS` for all three targets. The axiom checks reported
`OK (38 declarations)` for the affine module and its production dependency closure and
`OK (1 declarations)` for the vector pairing module. The build emitted the existing
Mathlib module-system warnings, expected challenge admission warnings, and an unused-variable
warning for the deliberately retained `hi` binder. All four new Lean files are below 100
columns per line and below 100 lines. JSON/front matter parsing and whitespace checks passed.

The full `python3 tools/mfg.py check` is run in
`/private/tmp/GU-VI-DUAL-validation-20261104`: it rewrites generated notes, ledger and book
files outside this packet, so running it there preserves the allowed-path restriction in the
delegated clone. All packet Lean sources and challenge configurations were checked byte for
byte against that snapshot. Broad rebuild attempts were interrupted under memory pressure;
the final run uses `LEAN_NUM_THREADS=2 LEAN4MFG_JOBS=1` and the project's `seed_build`
helper to copy existing compiled artifacts from the main checkout, supplemented by this
packet's already checked build artifacts. Lake checks their source hashes, and the gate still
performs kernel replay. No file in the main checkout was changed. A full build readiness check
reported `All targets up-to-date (9152 jobs)`.

The final full-check run exited 1 solely on these three metadata errors:

```text
FAIL: Exists-Strong-Vi-Affine: a stated target has no task
FAIL: IsCoerciveOperator-Of-Rpow-Lower-Bound: a stated target has no task
FAIL: Norm-Inner-LpPairing-Le: a stated target has no task
coherence: 133 notes, 3 problems
```

All proof gates in that run passed: all three new challenges pass, kernel replay reported
`OK (1215 declarations in 50 modules)`, and the global axiom check reported
`OK (1215 declarations)`. Both book editions built successfully in the validation copy.
The final log is `/private/tmp/GU-VI-DUAL-check-20261104.log`.

This is an integration blocker outside the allowed files, not an unproved theorem. In
`tools/coherence.py`, the `if not task` check at line 197 applies even after evidence is set
to `proof checked`. This conflicts with section 4 of `plan.md`, which says proved results
do not need an open task. Using `task: "GU-VI-DUAL"` instead produces two errors per note,
because `tasks/GU-VI-DUAL.toml` has empty `note` and `challenge` fields and cannot point back
to all three notes. No metadata was fabricated to bypass this check.

To make the full gate pass, the owner must either align this check with the documented
proved-result rule, or authorize one task record per note (with corresponding note links and
packet task membership). Neither `tools/coherence.py` nor task/packet files are in this
packet's allowlist, so they
remain unchanged. The requested full `mfg.py check` is therefore **not passing**, despite
all mathematical verification passing.

`python3 -m unittest discover -s tests` ran 361 tests in 936.504 seconds, with two failures and
one cleanup error. Both failures reproduced identically on an untouched `git archive HEAD`
snapshot at `/private/tmp/GU-VI-DUAL-baseline-20261104`:

- `DelegationTests.test_packets_only_allow_paths_outside_the_trusted_layers`: an existing
  packet allows `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`.
- `PacketMigrationTests.test_every_note_of_a_delegated_challenge_is_covered`: the existing
  `SPEC-SOBOLEV-BV` packet does not list task `PERIODIC-YOUNG-L1`.

The error was a temporary-directory cleanup race in
`DispatchTests.test_each_run_counts_as_an_attempt_up_to_the_limit` (`Directory not empty`).
That single test passed when rerun (1.088 seconds). These unrelated tooling/packet issues were
not changed, and the full Python suite is not reported as passing.

## Commit

Work is uncommitted. Staging the ten allowed paths was blocked by the sandbox:

```text
fatal: Unable to create '.../GU-VI-DUAL/.git/index.lock': Operation not permitted
```

No commit or push was made. A person can use `python3 tools/mfg.py commit-worker GU-VI-DUAL`
from the main checkout after inspecting this packet. Suggested commit message:
`feat(monotone): prove affine VI, coercivity and vector pairing bounds`, with trailer
`Agent: codex`.
