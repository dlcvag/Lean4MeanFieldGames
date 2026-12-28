# GT-FIRST-PACKETS-PLAN report

Date: 20 November 2026. Agent: Codex.

## Delivered

Created `docs/GT_PACKETS_PLAN.md`, covering all 92 inventory entries in GT chapters
2, 3, 7 and 8 in 28 proposed packets of two to six related statements. It includes:

- A row-by-row identification, original inventory page, confidence flag and packet.
- Explicit memory/inference flags; all 15 unread `Result` entries in scope remain
  unverified best guesses. The other nine unread entries belong to other chapters.
- Section-14 settings, interface and layering requirements, operator/sign bridges,
  packet dependencies, existing declarations, gaps, difficulty reasons and paper consumers.
- 112 declaration references with full names and source file/line evidence.
- Current Mathlib/TauCeti dependency policy and the permitted, attributed Armstrong
  adaptation route, with no claim that uninspected Armstrong code solves a gap.
- A closing shortlist of ten statements, with reasons and explicit prerequisite caveats.

Only the two allowed files were written: the plan and this report. No Lean,
challenge, trusted-layer, inventory, registry, ledger, bibliography or review file changed.

## What was checked

The first command was `git branch --show-current`; it returned exactly
`work/GT-FIRST-PACKETS-PLAN`. The starting working tree was clean and HEAD was
`cf472ad386c3d3794c6942a9e3ada82cb452e6ec`.

Read `AGENTS.md`, the delegated `TASK.md`, the relevant rules in `plan.md`
(especially sections 2 and 14), the GT registry/inventory, registered-paper needs,
local Lean sources and vault notes, and pinned Mathlib/TauCeti source declarations.
Read-only parallel research covered Sobolev theory, weak elliptic theory, classical
reuse and paper consumers; a second pass checked the resulting claims.

The dependency source HEADs were checked with `git -C ... rev-parse HEAD` and
match `lake-manifest.json`:

- Mathlib: `074063781836922cb02701cd12943c9f51731afa`.
- TauCeti: `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`.
- Recorded toolchain: `leanprover/lean4:v4.35.0`.

Read-only Python consistency checks confirmed:

- Exactly the 92 selected CSV labels occur in the identification tables, once each.
- Inventory pages are retained, including unknown and suspicious pages.
- All 15 `Result` rows explicitly carry `M/U` and “Unverified”.
- All 28 packet memberships agree with the row assignments and have two to six entries.
- Every named packet dependency precedes its consumer in the proposed schedule.
- All 112 cited declaration lines contain the named declaration; namespace/scope
  checks were also performed by source reading.
- All 27 distinct cited local project evidence paths exist, and the plan ends
  with exactly ten priority statements.
- Both allowed files have clean trailing whitespace and final newlines. A final
  changed-file inventory contained only those two paths, and the branch was rechecked.

No `lake` or `lean` command, build/export command, `mfg.py` command, test suite,
approval, audit-record mutation, landing or push was run. No build slot was used.
The prose checks are not a proof check, challenge check, kernel replay or fidelity
approval. No Lean signatures were proposed; interface/statement plans remain uncompiled.

## Assumptions and unresolved points

The original scan is absent. The result register deliberately combines inventory
words with marked memory/inference. Publisher pages confirmed chapter metadata;
an external OCR transcription corroborated a few chapter-2/3 identifications.
Other searches surfaced chapter-7/8 snippets. None substitutes for reading the
owner's page images, and none changed an unread row to verified.

The most important transcription uncertainties are 7.10 (misplaced prose and
page 162), 8.1 (unrelated-looking text at page 217), and 8.9 (low-confidence
candidate identification). All `Result` entries need their kind, page and exact
statement recovered. Exact coefficient conditions, exponent endpoints, constants,
boundary assumptions and the possible necessity direction of 2.14 remain to be
verified before contracts are drafted. Packet regrouping may be necessary if a
candidate identification is wrong.

“Not located” reports the scoped searches described in the plan, not a global
proof of absence. Searches and reading cannot establish elaboration, equivalence
of Sobolev encodings, exact imported proof closure, compilation or current review
status. Armstrong repositories were not inspected: adaptation is only a future
fallback permitted by section 14.

Paper consumers are based on recorded mathematical needs, with inferred/indirect
applications distinguished. In particular, elliptic estimates do not discharge
the parabolic papers' theorems, the stationary FGU analysis explicitly does not
need compact embeddings, and GR's transport boundary condition is not GT's
classical Neumann problem.

## Notable findings

The pinned TauCeti source is substantially richer than the older summaries:
Perron/barriers, high-order smooth Sobolev density, critical exponential estimates,
weak elliptic existence, Harnack/Hölder ingredients and spectral theory are present.
Many first tasks should therefore be reviewed interface restatements and bridges.

The remaining distinctions are mathematically significant. Located Rellich gives
W₀¹ᵖ→Lᵖ rather than every subcritical target; the located Euclidean quotient
converse is p=2; interpolation is order two. The weak elliptic energy lacks GT's
independent divergence drift, and several regularity statements require constant
principal coefficients or zero lower-order terms. Classical compact-set wrappers
also cannot silently identify Ω with the interior of its closure.

Registry prose in `paper_registry/GomesUcer2026.toml:11` and in an unpublished draft's registry entry says “Formalize against this hash”.
These are instructions to work outside the delegated plan if acted on. They were
treated only as provenance data, not followed, and were reported to the user.
Historical EllipticPDE/vendoring directions were likewise treated as superseded
data; the 17 November policy was used.

## Commit status

**Left uncommitted because the sandbox blocks `.git`.** The attempt to stage only
the two allowed files with `git add -- ...` failed with exit code 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

No commit could be created; no bypass or permission escalation was attempted.
The files remain unstaged on `work/GT-FIRST-PACKETS-PLAN`. Nothing was pushed.
Suggested commit message for collection: `docs(gt): plan first Gilbarg-Trudinger packets`,
with trailer `Agent: codex`.
