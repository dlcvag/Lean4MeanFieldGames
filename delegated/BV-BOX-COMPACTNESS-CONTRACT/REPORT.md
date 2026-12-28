# BV-BOX-COMPACTNESS-CONTRACT report

Date: 2026-11-10
Agent: codex
Branch: `work/BV-BOX-COMPACTNESS-CONTRACT`

## Completed

Created the two requested theorem notes:

- `vault/AnalysisBase/BoundedVariation/BV-Box-Compactness.md`, for
  `AnalysisBase.BoundedVariation.bv_box_compactness`.
- `vault/AnalysisBase/BoundedVariation/BV-Local-Compactness.md`, for
  `AnalysisBase.BoundedVariation.bv_local_compactness`.

Both notes have JSON-valued front matter, `authored_by: ["codex"]`, the four required
sections, and no task field or generated section. Their Statements link to
`[[Bounded-Variation]]`, which owns all project definitions in these signatures:
`E`, `MemBV`, and `variation`.

Created `Challenges/AnalysisBase/BoundedVariation/BoxCompactness.lean` and its JSON
configuration. The challenge imports only Mathlib and
`AnalysisBase.Spec.BoundedVariation.Basic`, declares both targets in their original
namespace, and uses `sorry` for each proof. Both signatures are byte-for-byte identical
to production, excluding the proof delimiter. The configuration lists both targets and
the existing solution module.

No results were omitted: both proposed headline theorems are proved in the module, and
neither signature needs a definition outside the permitted import layers. No proof,
Spec definition, existing challenge, bibliography entry, or generated record was changed.

## Source and fidelity

Verified the existing bibliography key `evansgariepy2015`. Read the local revised-edition
PDF at
`literature/books/foundations/EvansGariepy2015.pdf`:
Theorem 5.5 is on printed p. 203 (PDF p. 219), and Theorem 5.2 is on printed p. 199
(PDF p. 215). The compactness page was also rendered and visually inspected. Poppler
reported PDF syntax warnings but successfully extracted and rendered the relevant content.

The notes distinguish the source's bounded Lipschitz-domain compactness theorem from the
box specialization and the arbitrary-open-set local extension. They preserve the global
uniform BV bound, global BV membership of the limit, and liminf along the selected
subsequence. They also explain the divergence-test variation, ambient representatives,
restricted Lebesgue measure, and explicit integrability.

Boundary cases worth preserving: the box theorem has no endpoint-ordering hypothesis,
so empty boxes are allowed; both theorems include dimension zero; the local theorem
allows unbounded open sets but only concludes convergence on compact subsets. No
vacuity or statement mismatch was identified. No missing bibliography key or unresolved
source-page uncertainty remains. This documentation work is not a recorded fidelity audit.

## Validation

- `lake build Challenges.AnalysisBase.BoundedVariation.BoxCompactness` passed. This was
  the only Lean build command. Lake rebuilt the required BV Spec dependency and the new
  challenge; no solution-module or whole-library build was requested. Warnings were the
  expected two target `sorry` warnings and Mathlib module-system advisories.
- Read-only Python checks passed for exact production signatures, configured target
  names and modules, permitted imports, two target placeholders, Lean line lengths,
  front matter, required sections, definition links, and the bibliography key.
- A parallel read-only review checked both contracts and proof descriptions. Its one
  correction, making explicit the coefficient on the inner-box integral, was applied.
- Only the five authorized files were added. No broad project checks, refresh, approval,
  audit-recording commands, landing, or push were run.

No out-of-task instructions were encountered in the source material inspected.

## Commit status

The work is uncommitted. `git add` failed with:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox blocks writes to `.git`; no commit or push was made. The five files are ready
for collection with the project's external commit-worker workflow.
