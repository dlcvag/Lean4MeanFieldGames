# GU-HAMILTONIAN-BOUNDS report

Date: 4 November 2026. Branch verified first: `work/GU-HAMILTONIAN-BOUNDS`.
Starting commit: `0055b8d4074253ecb814196aaa0f02749a3a442b`.

## Deliverables

All three H1–H3 results are stated and proved in namespace `MFG.Systems`:

- `antitone_convex_of_coupled_monotone`;
- `upper_bound_of_gradient_growth`;
- `lagrangian_lower_bound`.

The challenge contains exactly the signatures in section 7 of the external
`GU-EARLY-PLAN/docs/GU_EARLY_PLAN.md`, renamed into `MFG.Systems`, with every
binder and hypothesis retained. The production signatures match the challenge
textually. The JSON manifest lists all three targets. Each target has its own
vault note with `review: "agent"`, a full readable statement, proof explanation,
source correspondence, and Lean name. The production file has no admissions and
is under 1,000 lines; every Lean line is at most 100 columns.

The notes leave the optional `task` field empty. The existing umbrella task
`GU-HAMILTONIAN-BOUNDS` has empty `note` and `challenge` fields, so linking each
note to it fails the required reciprocal-link checks. Section 4 of `plan.md`
allows proved results without an open task. The umbrella task record is left
unchanged, and this report records the packet correspondence. The implemented
coherence checker nevertheless requires a task for these proved notes; see the
validation blocker below.

## Proofs and reuse

H1 obtains density antitonicity directly, proves momentum convexity at positive
density by restricting to affine lines, and extends the convexity inequality to
density zero by continuity. Mathlib supplies `MonotoneOn.convexOn_of_deriv` and
`le_on_closure`.

H2 uses the mean-value bound on the segment from zero to the momentum, then
scaled Young inequalities for the density and potential terms. The private
`young_epsilon` helper and segment argument adapt the existing code in
`lean/Papers/FerreiraGomesUcer2025/PilotReprove.lean`; there is no paper import.
The Euclidean inner-product bound removes the pilot's dimension factor, and a
second Young estimate handles arbitrary nonnegative potential, including zero.

H3 chooses a small positive scale depending only on the structural parameters,
applies Mathlib's convex secant-slope bound to the Hamiltonian along a ray, and
combines the lower bound at the momentum with the upper bound at its scaled
value. The resulting positive coefficients give the claimed Legendre-energy
bound. Its private scale lemma uses continuity of a positive real power at zero.

Mathlib and existing `AnalysisBase` results were searched first. No dependency
on another pending packet was needed, and no duplicate pending-packet theorem
was introduced. All production imports are Mathlib only.

## Fidelity and owner points

The plan's density-zero and changing-constant recommendations are implemented:
the results include `m = 0`, H2/H3 include `V = 0`, and their positive output
constant is chosen before `H`, `G`, `V`, momentum, and density. The density
argument is real, with assumptions restricted to nonnegative densities. Explicit
`HasGradientAt` hypotheses identify the actual gradient. No statement was
weakened, corrected, or refuted. The required `hβ` binder is retained even where
the proof does not use its strength.

The notes cite the existing bibliography key
`gomesExistenceStructureFirstOrder2026`. Source lines are 539–558 for H1,
614–615 and 626–630 for H2, and 616 plus 626–634 for H3, in the `main.tex`
snapshot identified by the plan. Its SHA-256 was independently checked as
`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
The plan assigns no separate book reference to these results.

As an informal consistency check, the quadratic example
`H(p,m) = ‖p‖² − m`, `G(p,m) = 2p`, with `α = β = C = 2` and `V = 0`,
satisfies the premises. Its coupled expression is
`(m₁ + m₂) ‖p₁ − p₂‖² + (m₁ − m₂)²`, and its Legendre energy is
`‖p‖² + m`. This example is an algebraic check, not an additional Lean theorem.

Internal proof and source comparisons found no discrepancy. They are not a
recorded fidelity audit. No approval, review record, or independent-replay
receipt was created. No apparent instruction outside this task was found in
the examined source material.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- Each of the three complete proofs compiled independently against the pin.
- `lake build MFG.Systems.HamiltonianBounds
  Challenges.MFG.Systems.HamiltonianBounds check_challenge check_axioms`: passed.
- `lake exe check_challenge Challenges/MFG/Systems/HamiltonianBounds.json`:
  all three targets passed.
- `lake exe check_axioms MFG.Systems.HamiltonianBounds`: passed, 23 declarations.
- `python3 tools/mfg.py check`: **exit 1, blocked only at coherence**. The build,
  challenge checks, axiom check, and kernel replay pass. Replay checks 1,235
  declarations in 49 modules, and both book PDFs build in the temporary
  snapshot. The final three coherence errors are `a stated target has no task`,
  one for each new note, even though their exported evidence is `proof checked`
  and their challenge result is `pass`.
- `python3 -m unittest discover -s tests`: 361 tests, 359 passed and two failed.
  Both failures were reproduced after removing this packet's new files from the
  test snapshot; `git status --short` there was empty. The baseline failures are:
  - `test_packets_only_allow_paths_outside_the_trusted_layers`, which rejects
    the existing `FGU-AUDIT-FIX` packet's challenge path;
  - `test_every_note_of_a_delegated_challenge_is_covered`, because the existing
    `SPEC-SOBOLEV-BV` packet does not list task `PERIODIC-YOUNG-L1`.
  Neither test nor the affected packets were changed.

The successful target build reports the repository's Mathlib module-system
warning, the expected three challenge admissions, and the retained unused `hβ`
binder in H3. There are no production admissions.

The full `mfg.py check` runs in an isolated temporary snapshot because it
refreshes the ledger, generated notes, and book output outside this packet's
allowed paths. The snapshot uses the same sources and read-only Mathlib store.
Existing build artifacts were copied with the project's `seed_build` helper;
Lake checks their input hashes and the full gate performs kernel replay.
The first completed gate run exposed six errors from linking the three notes to
the umbrella task: each task-to-note backlink and challenge field is empty.
Leaving the optional note task links empty reduced this to the three errors
above. `tools/coherence.py` adds `a stated target has no task` unconditionally
in its local-challenge branch, including after marking the result `proof checked`.
This conflicts with the plan's explicit statement that a task is never required
for an already proved result. No existing per-result task records name these
notes or this challenge.

**The full gate cannot pass within the seven-file allowance.** Its resolution
requires either separate per-result task records, with packet membership updated,
or a coherence-tool fix allowing proved results without tasks as the plan says.
Those files are outside this task's scope and were not changed. Tool-generated
sections of the three permitted notes were copied back; other generated output
stays in `/private/tmp/GU-HAMILTONIAN-BOUNDS-gates-ao50yvyr`.
The final gate log is `/private/tmp/GU-HAMILTONIAN-BOUNDS-gates-final.log`.
Build concurrency is limited with `LEAN_NUM_THREADS=2`, and the final gate run
uses `LEAN4MFG_JOBS=1`, after overlapping broad runs were interrupted under heavy
system load.

## Scope and handoff

Only the seven authorized files are changed. These are new challenges, so no
existing challenge, `Spec/`, or `Interface/` contract was changed. No push or
landing was attempted.

The work is uncommitted: staging the seven files failed with
`Unable to create .../.git/index.lock: Operation not permitted`. The sandbox
blocks `.git` writes. A person can use the existing
`python3 tools/mfg.py commit-worker GU-HAMILTONIAN-BOUNDS` workflow from the main
checkout. Suggested commit message: `feat(mfg): prove pointwise Hamiltonian bounds`,
with trailer `Agent: codex`.
