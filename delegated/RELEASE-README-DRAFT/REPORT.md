# RELEASE-README-DRAFT report

Date: 20 November 2026. Agent: codex.

The first command returned `work/RELEASE-README-DRAFT`, as required. The starting
checkout was clean, at `9c04e116b7501558bae08e94e9dd8aafa8c2853a`.

## Deliverables

- [README draft](../../docs/drafts/2026-11-20-README.md): purpose, coverage by part
  and chapter, exact ledger counts and counting rules, source-code limitations,
  dependencies and attribution, build instructions, review process and unfinished
  work.
- [Contributing draft](../../docs/drafts/2026-11-20-CONTRIBUTING.md): current local
  contribution workflow, setup, statement contracts, dependency layers, Lean
  conventions, review requirements, the limited foundation proof-first exception,
  verification and handover, attribution and agent boundaries.
- This report. No root README, contributing guide, code, generated records or
  governance configuration was changed.

The drafts are review artifacts. Their relative links resolve from `docs/drafts/`;
relocating them to the repository root would require adjusting those links.

## Sources read

Read `AGENTS.md`, this packet's `TASK.md`, `README.md`, `plan.md` sections 1, 2, 4,
7, 12 and 14, plus section 3 for status semantics, `book.md`, `docs/SETUP.md`,
`docs/ledger.csv` and `book/structure.toml`. Also inspected the root Lake
configuration and toolchain, relevant setup/check functions in `tools/mfg.py`,
registry arXiv fields, `NOTICE.md`, the two named public packages' READMEs, and
source inventories and selected module docstrings for current PDE and MFG work.

The requested `docs/drafts/2026-11-18-CONTRIBUTING.md` is absent from this clone.
A read-only collaborator located it in the main checkout, and I read that copy:

`docs/drafts/2026-11-18-CONTRIBUTING.md`

This is an external working-copy source, not a file verified at this clone's
commit. It explicitly remains a draft with unresolved decisions. It contains an
instruction to move it to root `CONTRIBUTING.md` for adoption, which is outside this
task. I reported that instruction and treated it as source data; no move occurred.
Its proposed GitHub issue ownership, CODEOWNERS, area approval powers, merge queue,
contributor-header rules, sign-off policy and citation eligibility were not adopted.
Setup and publication commands appearing in source documents were read as workflow
material, not executed as instructions for this task.

## Recorded counts and interpretation

The CSV contains 456 notes: 359 theorem notes and 97 definition notes. Its 328
`proof checked` theorem rows all have `check_result = pass`. Of those, 97 have
`review = approved`; the other 231 have pending or stale reviews. Another 31
theorem rows are only `stated`.

There are 134 approved reviews across all notes: 117 theorems and 17 definitions.
Twenty of those approved theorem statements have no checked proof recorded.
Admission flags select 113 book notes: 97 theorems and 16 definitions. Thus neither
review counts nor total note counts can substitute for a count of checked proofs.

| Part | Theorem notes | Definition notes | Checked proofs | Checked and reviewed | Book notes |
|---|---:|---:|---:|---:|---:|
| IA | 339 | 18 | 322 | 94 | 110 |
| IB | 3 | 0 | 3 | 3 | 3 |
| II | 3 | 0 | 0 | 0 | 0 |
| III | 14 | 79 | 3 | 0 | 0 |
| Total | 359 | 97 | 328 | 97 | 113 |

The README gives the chapter breakdown and explicitly lists mapped chapters with
no ledger rows. It does not equate zero rows with zero code. Only registry entries
with a nonempty arXiv identifier are named as papers in the public drafts. Three
other paper chapters are aggregated without their names: 7 theorem notes, 30
definition notes and 3 checked supporting lemmas. An absent arXiv field is treated
as insufficient permission to name a paper here, not as proof it is unpublished.

## Checks performed

- Used the read-only project-stats skill and its script, with `--json`. It reported
  `ledger_may_be_stale = true` and `export_current = false`. Independently
  recomputed the CSV totals, review intersections and chapter groups with Python's
  standard library. A separate collaborator checked the arithmetic again.
- Compared chapter coverage with `book/structure.toml` and paper naming with the
  registry fields. Inspected actual source directories before describing code
  outside the ledger.
- Checked the setup/build prose against `lakefile.toml`, `lean-toolchain` and the
  implementations of `link_store`, `doctor` and `check`. Root `lake build` does not
  include challenges or paper packages; the drafts state the extra steps.
- Checked local Markdown link targets, table counts, fenced blocks, whitespace and
  public paper names by read-only scripts. Independent prose review checked the
  contribution policy against the plan; its two corrections tightened packet
  scope and the conditions for public use of proof-first work.
- Checked the working-tree paths against the three-file allowlist.

No `lake` or `lean` command, build, export, refresh, approval, audit recording,
landing operation or test suite was run. Build/check commands in the drafts are
instructions for the eventual user, not claims of validation performed here.

## Assumptions, uncertainty and surprises

The counts are the stored ledger evidence inspected today. The non-current export
marker and timestamp warning do not identify which individual facts might have
changed. No freshness repair was attempted because this task forbids builds and
generated-output changes. A current full check is still needed before release;
the drafts do not certify compilation of the current checkout or a clean-machine
installation.

The older summaries in README, AGENTS and book prose lag the source tree and ledger.
For example, `lean/MFG/` now has 20 source files, while the ledger records only
three stated MFG results and no checked MFG proof. The PDE tree includes heat,
transport and other modules beyond the three recorded elliptic results. The
drafts therefore avoid the old claims that MFG contains nothing or that there is
no heat or Fokker–Planck implementation. Source presence alone is not used to
establish compilation or reviewed public coverage.

The first public paper package reports two compiled implementations, but its three
target rows remain stated in the ledger. The README attributes that implementation
claim to the package and keeps it separate from checked and reviewed status.

The plan's high-level interface policy and its current `import Mathlib` convention
are not identical. The drafts explain the present convention rather than claiming
all Mathlib imports already pass through an interface. TauCeti's restricted import
surface and the standalone paper-challenge exception are stated separately.

The earlier contributing draft's proposed public governance remains undecided.
This revision documents the implemented local process and leaves those proposals
for a separate decision. The setup instructions still refer to the project's
existing store-based workflow; no new portable installer is claimed or supplied.

## Commit and delivery

The sandbox blocked `git add` with exit code 128: Git could not create
`.git/index.lock` (`Operation not permitted`). All three files are therefore left
uncommitted on `work/RELEASE-README-DRAFT`, as the task permits. No push or landing
was made.

Suggested commit message for the authorized maintainer:

```text
docs(release): draft public README and contributing guide

Agent: codex
```
