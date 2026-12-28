# RELEASE-CLEAN-BUILD-GUIDE report

Date: 20 November 2026.
Source snapshot: `c83f798c09a951ff8bc6988d22e2ff8696f9875f`.
Branch: `work/RELEASE-CLEAN-BUILD-GUIDE`.

## Work completed

The first command was `git branch --show-current`; it returned the required
branch. The working tree initially had no changes. I read `AGENTS.md`, the task
packet's `TASK.md`, and the applicable project rules in `plan.md`.

Created `docs/release/CLEAN_BUILD.md` with:

- File/line evidence for local store paths, symlinks, incomplete store identity
  and validation, tool discovery, Python/TeX/platform requirements, and optional
  automation/review state.
- The exact root pins and all five paper package layouts, including their shared
  dependency directory and proof/challenge targets.
- An inventory of ignored generated prerequisites and outputs, distinguished
  from tracked fixtures and optional private literature.
- Test requirements, including actual Lean integration builds, temporary Git
  repositories, POSIX execution, symlinks, loopback, and repository-policy data.
- A current-command cold-bootstrap procedure, an existing-store path, explicit
  full validation and strict PDF commands, and a proposed CI/cache procedure.
- A proposed fix for each dependency and the runtime acceptance checks deferred
  to an available build slot.

Only the guide and this report were written. No tool, test, configuration,
manifest, pin, source, review record, ledger, budget, or shared-store file was
changed. Two parallel readers inspected the tools and tests without edits, and
then reviewed the guide against those sources.

## What was checked

Read/searched only the permitted build evidence: root Lake configuration,
manifest and toolchain, `tools/`, `tests/`, `docs/SETUP.md`, and all five
`examples/*/lakefile.toml` files. The two named CI drafts were attempted but are
absent:

- `docs/drafts/2026-11-18-ci.yml`
- `docs/drafts/2026-11-18-ci-notes.md`

Git tracked-file metadata also contains neither draft nor any file under
`.github/workflows/`. No replacement draft was assumed or read from another
checkout.

Read-only Git/filesystem metadata checks confirmed the source commit, clean
starting tree, tracked paper manifests/toolchains, tracked audit fixtures and
`TORUS-TRIAL` packet, directory placeholders, and ignore rules for representative
generated paths. `.lake/packages` is an absolute symlink to the existing local
`v4.35.0-074063781836` store. Its contents were not inspected. An initial
`git check-ignore` query below that symlink was refused by Git; checking the
ignored parent and other representative paths supplied the needed evidence.

Static checks parsed all six Bash code blocks with `bash -n` and both embedded
Python blocks with `ast.parse`, without executing the documented commands.
Explicit tools/tests citation paths and starting line numbers were checked for
existence. Whitespace and final changed-file scope were checked separately.

No `lake`, `lean`, `mfg.py`, or test-suite command was executed. There were no
downloads, builds, exports, audits, approvals, reviews, dispatches, landing
operations, or pushes. No build slot was used.

## Assumptions and unresolved questions

The clean-build commands are inferred from the checked-in implementation, not
from a successful clean-host run. They assume an unprivileged Linux/macOS host
with installed system prerequisites, repository/network access, enough disk and
memory, and permission for temporary execution, symlinks, and loopback. The guide
does not claim native Windows support.

`export` builds the same root/checker/paper target set that `check` uses, so it is
the proposed prewarm before freezing a new private dependency set. Whether Lake
needs any additional native/cache artifacts, or attempts dependency writes after
relocation, still needs a real cold-build trial. Existing shared stores must not
be modified to make that trial pass.

Remote availability, OS installers, a minimal TeX package list, actual resource
requirements, cache relocation, and the full project's compilation/check/PDF
outcome remain unverified. The requested source set did not include the book
preamble contents or dependency sources. CI draft comparison remains impossible
until the two missing files are supplied. No claim about mathematical fidelity,
challenge success, or review currency follows from this documentation task.

## Findings that were surprising

- `doctor` requires the exact local store symlink but does not establish that
  the store is complete or matches all resolved dependency revisions. The store
  name omits TauCeti, transitive pins, platform, and warmed artifact coverage.
- A full unittest run compiles Lean; most other test suites use fabricated state
  and do not need the maintainer's private files or automation credentials.
- `check` refreshes tracked generated output and can return success after PDF
  generation fails. The proposed CI therefore checks the Git diff and invokes
  `book --all` separately as a strict PDF gate.
- `check --no-pdf` does not exist. Several reporting commands can build/export
  when their ignored state is absent; `refresh --no-pdf` is not build-free.
- Missing private literature is allowed, while a present file with the wrong
  hash changes the validation result.

Instruction-like source text described work outside this task: the auditor
exercise in `tests/fixtures/audit/README.md:12–22`, the review-app launcher
installation in `tools/macos/Lean4MFG Review.applescript:3–7`, and generated
audit/delegation prompts in `tools/mfg.py`. These were treated as data and not
followed. They appeared to be ordinary workflow documentation, not authority to
expand this assignment.

## Version-control outcome

The final scope check confirmed exactly the two allowed new files on
`work/RELEASE-CLEAN-BUILD-GUIDE`. Both remain uncommitted and unstaged.

`git add -- docs/release/CLEAN_BUILD.md delegated/RELEASE-CLEAN-BUILD-GUIDE/REPORT.md`
failed with exit code 128 because the sandbox could not create `.git/index.lock`:
`Operation not permitted`. No workaround, commit, or push was attempted after
that refusal.

Suggested commit message for the authorized collector:
`docs(release): document clean build prerequisites`, with trailer `Agent: codex`.
