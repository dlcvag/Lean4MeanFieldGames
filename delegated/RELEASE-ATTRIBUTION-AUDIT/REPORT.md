# RELEASE-ATTRIBUTION-AUDIT report — 20 November 2026

Completed the requested read-only attribution audit and wrote
`docs/release/ATTRIBUTION_AUDIT.md`. The first command was
`git branch --show-current`; it returned `work/RELEASE-ATTRIBUTION-AUDIT`.
The audited starting commit is `2decad422270c866315e2a16783b1a0295989e28`, and the
initial working tree was clean. Only the two permitted Markdown files were written.

The audit contains path/line findings, counts, a complete NOTICE-row reconciliation,
EllipticPDE search evidence, and qualifications. It checked all 515 scoped Lean
files: 344 library, 110 challenges, and 61 example-package files. All have copyright
and Apache 2.0 blocks and module documentation. There are 513 ordinary headers,
one complete adaptation header, and one source-only upstream challenge header.

There are 17 adaptation records missing the separate modifications header and
source commit, four files with inconsistent port-versus-statement-only descriptions,
and one deliberate verbatim-challenge exception to the requested convention. Six
declared ports lack NOTICE entries: two corroborated code adaptations and four
statement-only cases requiring classification. One recorded destination has an
additional unrecorded origin. All current NOTICE paths resolve, but its Duality
wildcard assigns external provenance to three additional files without support
from their worker reports. These categories overlap; the audit gives exact counts.

No active EllipticPDE package entry, import, or identifiable port remnant was found
in the scoped Lean files or six package manifests/configurations. Ten planning
documents still recommend EllipticPDE reuse or describe removed ports as current;
an old proposal retains source excerpts. The audit distinguishes these from
legitimate removal records, historical reports, and external-source inventories.

Checks used reading, `rg`, read-only Git commands, and Python's standard library.
They included inventory reconciliation, header comparison, full NOTICE glob/path
resolution, module-documentation searches, selected worker reports and removal
diffs, and the preserved challenge's SHA-256 against `docs/SPEC_CHANGES.md`.
Independent read-only subaudits cross-checked attribution and EllipticPDE evidence.
No `lake`, `lean`, `mfg.py`, test suite, approval, or audit-record command was run.

Assumptions and uncertainties: the audit applies the repository's adaptation
convention even to code from the owner's earlier projects. A port declaration is
evidence for checking provenance, not proof of copied implementation. Four such
declarations conflict with statement-only reports, and the Duality wildcard is
overbroad. Available source snippets do not establish every original copyright
holder or author. No upstream files were downloaded and dependency stores were
not audited. Static searches cannot rule out unmarked copying; nothing in the
requested metadata checks requires a Lean build to settle.

Surprises were the absence of missing copyright blocks despite substantial missing
adaptation metadata, the unchanged challenge's documented exception, and obsolete
EllipticPDE recommendations surviving the removal. The challenge's hash matches
the locally recorded upstream snapshot, so a modifications claim would be unfounded.

Repository text containing directions outside this task was not followed: the
challenge and its README discuss filling/connecting proofs; a PDE source comment
requests future definition replacement; old plans direct EllipticPDE ports or
dependency upgrades. The audit lists exact locations. An older report's assertion
that NOTICE needs no row was treated as historical evidence, not an instruction.

Documentation-only validation passed: the changed-file inventory contains exactly
the two permitted paths; all 33 finding IDs are unique and accounted for; table
destination paths exist and cited lines are within bounds; whitespace and final
newlines are clean. Independent review confirmed the attribution counts and
EllipticPDE findings. All six manifests and six Lake configurations were also read
directly and contain no EllipticPDE entry. `git diff --check` reported no problems;
the new, untracked reports were checked separately with read-only Python.

Git delivery: `git add -- docs/release/ATTRIBUTION_AUDIT.md
delegated/RELEASE-ATTRIBUTION-AUDIT/REPORT.md` failed with exit 128 because the
sandbox denied creation of `.git/index.lock` (`Operation not permitted`). Both
reports are therefore **uncommitted and unstaged** on
`work/RELEASE-ATTRIBUTION-AUDIT`. No commit was created and nothing was pushed.
