# GR-AFFINE-POWER report

Date: 4 November 2026. Initial commit: `05f377e`.
Branch verified before reading the packet: `work/GR-AFFINE-POWER`.

## Deliverables

All six G1/G2 targets from the compiled listing in
`~/WorkLocal/lean4mfg/delegated/GR-VARIATIONAL-PLAN/docs/GR_VARIATIONAL_PLAN.md`
are implemented in namespace `AnalysisBase.Convex`:

- `affine_constraint_conjugate`
- `affine_constraint_proper_closed_convex`
- `conjugate_norm_rpow`
- `conjugate_power_bounds`
- `conjugate_halfLine_power_bounds`
- `conjugate_halfLine_threshold`

The two new challenge modules, their JSON target lists, the two production modules, and
six theorem notes are provided. Every signature matches the plan and the corresponding
challenge byte for byte, retaining all binders and hypotheses. No existing challenge,
`Spec`, or `Interface` file was changed. No new definition or bibliography key was added.
The notes request agent review; no approval or fidelity-audit record was created.

## Proofs and reuse

Mathlib was searched first. The main reused ingredients are
`Real.young_inequality_of_nonneg`, `Real.young_inequality_eq_iff_of_nonneg`,
`ContinuousLinearMap.opNorm_le_of_unit_norm`, real-power and operator-norm identities,
closed-sublevel characterizations of lower semicontinuity, and submodule/linear-map convexity.
Only Mathlib and the existing `AnalysisBase.Spec.Convex.Basic` are imported.

For the affine formula, annihilation makes the supremand constant on the translated
subspace. A non-annihilated vector can be scaled to exceed any real bound. Closedness
uses closed affine-subspace intersections with continuous affine sublevel sets.

The norm-power proof uses Young's inequality and its equality case. It bounds the operator
norm from values on positive and negative scalar multiples of unit vectors; it does not
assume that a dual functional attains its norm. It proves that the conjugate is finite
before using `EReal.toReal`.

Private helpers transfer a finite supremum through a positive affine transformation and
compute the weighted power conjugate. Direct supremum monotonicity gives the full-space
bounds. The half-line proof applies these bounds to the even extension `F z |m|`, and uses
monotonicity and the value at zero for negative dual variables. These elementary private
proofs avoid dependencies on pending generic conjugate-scaling/order-reversal packets.
No code from a pending packet is imported.

## Fidelity and owner points

The plan's recommended statements were retained without correction:

- The half-line growth uses the positive part, not absolute-value growth. For
  `F(m) = m²/2` on `m ≥ 0`, the conjugate is `(max s 0)²/2`, so its negative half-line
  is flat. The threshold theorem records this plateau; no global strict-convexity claim
  is made (owner point 3, paper lines 633, 637, 649–659).
- The affine result works on the actual specified subspace and does not identify its
  annihilator with an unproved weak PDE constraint. The `C¹`/`W¹,∞` density and test-space
  bridge is separate work (owner point 6, paper lines 1222–1233).
- The affine cost is extended-real-valued, and its linear part is explicitly continuous.
  Integrability/boundedness of a concrete boundary functional must be established before
  applying the result (owner point 8, paper lines 607, 935, 1184).
- Closedness of the affine constraint is assumed only for the proper/closed/convex theorem,
  not for its conjugate formula. No relative lower semicontinuity is silently promoted to
  ambient lower semicontinuity (related owner point 4).

The notes cite the plan's verified printed-page references: Brezis §1.4, Example 2, p. 14;
Ekeland–Temam I §4, pp. 17–20; and Proposition I.5.1, p. 21. Each note records its exact
paper line correspondence. Derived comparisons are identified as such.

The packet task is a group record with no single note or challenge. The notes leave the
per-result `task` field empty, avoiding a false link to that group record. The report and packet retain the work association. However, the current coherence
implementation (`tools/coherence.py`, lines 196–198) unconditionally requires a task for
every challenged result, even after its evidence becomes `proof checked`. It also requires
that the task point back to the individual note and challenge (lines 231–235). Thus this
packet needs six per-result task records to satisfy the implemented gate. Creating them
would violate the thirteen-file allowlist, so no task or checker file was changed.

No repository source encountered requested action outside this delegated scope.

## Validation

Passed in the delegated clone:

- `python3 tools/mfg.py doctor`.
- `lake build AnalysisBase.Convex.AffineConstraint Challenges.AnalysisBase.Convex.AffineConstraint AnalysisBase.Convex.PowerConjugate Challenges.AnalysisBase.Convex.PowerConjugate check_challenge check_axioms`.
- `lake exe check_challenge Challenges/AnalysisBase/Convex/AffineConstraint.json`: both targets pass.
- `lake exe check_axioms AnalysisBase.Convex.AffineConstraint`: 9 declarations pass.
- `lake exe check_challenge Challenges/AnalysisBase/Convex/PowerConjugate.json`: all four targets pass.
- `lake exe check_axioms AnalysisBase.Convex.PowerConjugate`: 20 declarations pass.
- Exact plan/challenge/production signature comparison for all six targets; authorized-path,
  whitespace, 100-column Lean, JSON, note-front-matter, and book-statement validation.

`python3 -m unittest discover -s tests`: 361 tests, 359 passed, two failed.
The final `LEAN4MFG_JOBS=1 python3 tools/mfg.py check` run in the isolated checkout
exited 1 **only because the six new notes have no per-result task record**. Its output:

```text
check_replay: OK (1233 declarations in 50 modules), in 11 s
check_axioms: OK (1233 declarations)
coherence: 136 notes, 6 problems
```

Both `book_of_results.pdf` and `status_edition.pdf` built successfully. Every reported
coherence problem is `a stated target has no task`, one for each new note. Satisfying that
gate requires out-of-scope task metadata (or a change to the checker's proved-result policy);
there is no remaining Lean proof or contract failure.

Two failures in the broader tooling tests have been independently reproduced in narrow runs:

- `test_coherence.DelegationTests.test_packets_only_allow_paths_outside_the_trusted_layers`
  rejects the pre-existing `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`
  allowance in `delegated/FGU-AUDIT-FIX/packet.toml`. Its blanket prohibition also conflicts
  with the explicit statement-writing scope of this packet.
- `test_landing.PacketMigrationTests.test_every_note_of_a_delegated_challenge_is_covered`
  finds `PERIODIC-YOUNG-L1` missing from the existing `SPEC-SOBOLEV-BV` packet's task list.

The implicated tests and packet/task records are unchanged and outside the allowed scope.

The project gate was run in an isolated copy under `/private/tmp`, because `mfg.py check` regenerates all notes, book fragments,
the ledger, and PDFs. The six allowed notes' generated sections were copied back, each
reporting `proof checked` and review pending. No out-of-scope generated artifact was changed in the delegated clone.
The final full-check log is `/private/tmp/gr-affine-power-mfg-check-final.log`, and its
isolated checkout is `/private/tmp/gr-affine-power-validation-20261104`.

## Delivery

Only the thirteen packet-authorized files are changed. No push or landing is performed.
Work is **uncommitted**. The attempted `git add` failed with exit 128:

```text
fatal: Unable to create '.../GR-AFFINE-POWER/.git/index.lock': Operation not permitted
```

The sandbox blocks `.git` writes; no escalation or workaround was attempted. A person can
commit the work with `python3 tools/mfg.py commit-worker GR-AFFINE-POWER` from the owner checkout.
Suggested commit:
`feat(convex): prove affine constraints and power conjugates`, with trailer `Agent: codex`.
