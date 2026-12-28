# GU-VI-EXISTENCE-PACKETS report

Date: 20 November 2026. Agent: codex.

## Work completed

Created [`docs/GU_VI_EXISTENCE_PACKETS.md`](../../docs/GU_VI_EXISTENCE_PACKETS.md).
It maps the pinned paper's route to
`TimeDependentMFGChallenge.Theorems.weak_exists`, inventories existing full Lean declaration
names and files, and divides the remaining work into **64 proposed packets**, each with a
target within 50–500 lines, a title, source label, statement in words, dependencies and
library/paper placement. Larger BV and model-conversion steps are split into separate units.

The plan follows the paper's order: preliminary Hamiltonian facts; affine regularization;
HJ/transport consequences; six basic estimates; the alternative lower bounds; derivative
and shifted cross estimates; BV/weak extraction; Minty with both endpoint defects; the
two-limit/truncation argument; and the conditional fifth bound for the same solution.
It includes the final raw-coordinate challenge bridges. It excludes Section 3.3's unused
additional estimates and the later VI-to-MFG, maximality and uniqueness arguments.

## Evidence checked by reading

- The first command was `git branch --show-current`; it returned
  `work/GU-VI-EXISTENCE-PACKETS`. The initial working tree was clean.
- Read `AGENTS.md`, this task's `TASK.md`, relevant authoritative `plan.md` rules, the paper
  registry/inventory, dependency graph, early and stage-4 GU plans, and BV plan.
- Read the pinned arXiv v1 source at the task's absolute path. Its 3,866-line content hashes
  to `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, exactly the registry pin.
  Corrected the older documents' line references against this source's labels.
- Read the independent challenge, its solution predicates and hypotheses, and the paper
  production-file inventory. The existence target has `sorry`; the package currently has
  only the production Spec definitions, with no operator or existence proof module.
- Inspected the relevant Monotone, Lp, FunctionalAnalysis, Sobolev cylinder/torus,
  BoundedVariation and MFG source declarations. Three parallel read-only reviews checked
  proof order, theorem names/file locations, limitations and the final packet decomposition.
- The inspected local `main` and starting task commit both equal
  `7716aef16dcb2a45f5f508f7109d8c14bf8042a8`. This is a local snapshot, not a claim about a remote.

Existing declaration/proof bodies are source evidence only. No claim of a fresh successful
compile, challenge check, or current fidelity review is made.

## Assumptions and unresolved work

Packet sizes are estimates of total Lean implementation, including support lemmas; no proof
length or elaboration can be certified without implementation. All packet statements are
proposals in words, **not compiled Lean signatures**. No code blocks purporting to elaborate
were added. Proposed filenames are organizational suggestions, not newly created modules.

The hardest remaining points are measurable BV slice construction, the periodic-cylinder
trace/Green and terminal-trace Poincaré theorems, derivative-measure closure with weak Lα
spatial gradients, and the signed-measure/ambient-volume challenge bridges. A detailed
statement pass and eventual compilation may expose further small adapters. Search results
establish what was found in this checkout, not a proof that no other upstream theorem exists.

The plan preserves the paper's exact route: it does not substitute the abstract reflexive
vanishing-regularization theorem or replace the BV trace-Poincaré invocation by a different
L1 argument. Interior measure convergence is tested inside the open cylinder; continuous
closed-cylinder tests enter only after the endpoint-defect calculation.

## Findings that changed the decomposition

- Several early-plan prerequisites now exist: Carathéodory composition, mixed exponents,
  power regularization, affine VI, bounded cylinder dual functionals, negative-part trace
  calculus, Euclidean BV representation and box compactness. They are reuse entries.
- `lean/MFG/` is populated, despite the historical AGENTS summary. Its classical quadratic
  energy/cross estimates do not provide the general GU regularized estimates.
- Uniform BV bounds alone do not preserve spatial absolute continuity. The plan separately
  extracts weak Lα gradients and identifies the periodic weak spatial derivatives.
- The initial trace's weak-star measure is not the limit's actual initial trace; the terminal
  trace need not equal uT. The initial defect cancels only after imposing μ(0)=m0.
- The supplied DpH need not be periodic outside the challenge cell. The model adapter must
  construct a periodic genuine-gradient representative agreeing with DpH a.e. on that cell.
- The old stage-4 plan proposes an L1 shortcut, whereas the pinned paper explicitly invokes
  BV trace-Poincaré at line 2045. The packet plan retains the paper's invoked theorem.

Historical planning documents include directions to compile signatures, seek approvals and
run workflow commands. Those are outside this task; they were treated as source data and
not followed. This was also reported to the user during the work.

## Validation and handoff

No `lake`, `lean`, `mfg.py`, tests, exports, approvals or review commands were run. Validation
is limited to source inspection, the source hash, packet/reference consistency checks,
whitespace checks and the final two-file change-scope check. A standard-library Python check
confirmed 64 unique packet IDs, an explicit library/paper placement and upper size bound of
500 for every packet, valid relative document links, and 107 declaration entries present in
their cited source files. This text check does not validate Lean elaboration or types.
Both `git diff --no-index --check /dev/null <file>` calls emitted no whitespace diagnostics
(exit 1 because the new files differ from the empty input). Only the packet document and
this report were edited. No pushes or changes to main were made.

**Uncommitted: the sandbox blocked `.git`.** The requested staging command
`git add -- docs/GU_VI_EXISTENCE_PACKETS.md delegated/GU-VI-EXISTENCE-PACKETS/REPORT.md`
failed with exit 128: Git could not create `.git/index.lock` (`Operation not permitted`).
No commit was created and no permission bypass was attempted. Both files remain available
on `work/GU-VI-EXISTENCE-PACKETS` for the repository's external commit-worker workflow.
Suggested commit subject: `docs(gu): split VI existence proof into implementation packets`,
with trailer `Agent: codex`.
