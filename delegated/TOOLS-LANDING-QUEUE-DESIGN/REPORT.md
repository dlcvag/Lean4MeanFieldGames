# TOOLS-LANDING-QUEUE-DESIGN report

Date: 20 November 2026.

Completed the design in
`docs/proposals/TOOLS-LANDING-QUEUE-DESIGN.md`. This packet changes only that
proposal and this report. It implements no queue, lock, cache, or CLI behavior.

## Work completed

The proposal specifies immutable landing requests with pinned source commits,
FIFO processing by one runner, durable status/results, explicit refusal and
retry rules, and recovery before and after the local fast-forward. It separates
the shared Lean resource from main-checkout mutation and queue ownership, covers
indirect builders, and describes child-process recovery and lock ordering.

It preserves packet restrictions, review requirements, source scans, challenge
checks, axioms, kernel replay, task transitions before final gates, and the
uncommitted comparison exception. Dirty main pauses without stashing or
discarding edits. Moving main causes a fresh merge of the same pinned source.
Post-landing artifact failures remain successful landings with warnings.

The design includes a source-based account of repeated work, conservative reuse
boundaries, proposed functions/modules to change, rollout requirements, and a
test matrix for a later implementation packet. No push, approval, budget change,
agent dispatch workflow, or automatic task selection is added to the design.

## Checked by reading

The first command was `git branch --show-current`; it printed
`work/TOOLS-LANDING-QUEUE-DESIGN`. The initial working tree was clean. The inspected
source commit was `bd40853bf0bad543e533a017a478b4bb249346b8`.

Read `AGENTS.md`, the task and packet, and `plan.md` sections 3, 4, 6 and 12 for
the relevant evidence, verification, transaction and automation rules. Inspected
`tools/mfg.py`, particularly `land`, `land_on_trial`, `open_trial`, `delegate`,
`collect`, build/export/state acquisition, command routing, record writers,
review callbacks and artifact publication. Also inspected `project.input_hash`
in `tools/project.py` and the relevant existing tests in `tests/test_landing.py`.

Two read-only agent reviews checked the source analysis and draft independently,
covering landing/recovery and locking/cache reuse. Their corrections are included:
explicit lock boundaries, ref-write protection, nonbuilding input mutators,
macOS descendant-process handling, committed packet policy at enqueue, and guards
against copying old output over same-HEAD dirty inputs. These were design reviews,
not project fidelity audits or recorded approvals.

Source files contain generated prompts for delegated work and auditing,
including requests to run fingerprint/audit commands and continue to another
task. Those instructions concern other workflows; they were treated as program
data and were not followed. No unexpected attempt to redirect this task was found.

## Assumptions and remaining uncertainty

The first deployment keeps the existing canonical main checkout and uses one
local macOS/account coordination directory accessible to participating sessions.
All relevant commands must adopt the protocol together. Advisory locks cannot
stop raw Lean invocations, manual Git, or an editor that ignores the protocol.
The proposal explicitly leaves dirty-main resolution to the owner of those edits.

“One Lean slot” is interpreted as one build/check/export pipeline; existing
internal checker workers and Lake parallelism are separate resource settings.
No memory measurements or performance timings were taken. Filesystem durability,
process-group supervision, cancellation, cache integrity, and real Lake artifact
invalidation need the proposed tests before implementation is enabled. A
restricted worker's access to the coordinator must also be arranged at rollout.

No `lake`, `lean`, or `mfg.py` command was executed, and no test suite or checker
test was run. This task's evidence is source inspection and document review;
runtime correctness and performance are not claimed.

## Findings that changed the design

- Export reuse already exists within one process. The cold landing can repeat a
  build invocation, but it does not necessarily repeat the export.
- The persistent export marker lives inside `.lake/build/lean4mfg`, so trial
  seeding can copy it. A matching marker does not populate the same-process
  `EXPORTED` map, and does not certify all gates.
- `collect` is not a landing approval: it checks a different stage of the trial
  and does not close tasks or enforce landing review blockers.
- Some apparently nonbuilding commands reach `ensure_current`; even `audit-next`
  can build/export. Nonbuilding `sync-packages` can change build inputs.
- `sync_generated` does not return Lean build/export state to main. It can also
  fail after integration, where the current outer handler can wrongly say main
  was unchanged. Durable integration intent is therefore essential.

## Delivery and validation

Checked each new document with `git diff --no-index --check /dev/null <path>`;
neither produced whitespace diagnostics (exit 1 reflects the new-file difference).
The final file-scope check showed only the two authorized documents, and the
branch remained `work/TOOLS-LANDING-QUEUE-DESIGN`.

The requested staging attempt failed with exit 128 because the sandbox refused
creation of `.git/index.lock`: `Operation not permitted`. Both documents are left
uncommitted and unstaged. No commit or push was made. The intended commit title
is `docs(tools): design a single landing queue`, with trailer `Agent: codex`.
