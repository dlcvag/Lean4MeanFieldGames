# TORUS-W1INF-CONTRACT report

Date: 2026-11-11

Verified the branch before reading repository files: `work/TORUS-W1INF-CONTRACT`.
All three requested headline results are proved in
`lean/AnalysisBase/Sobolev/TorusLipschitz.lean`. No proof or existing contract was changed.

## Contracts written

| Vault note | Proved declaration in `AnalysisBase.Sobolev` |
| --- | --- |
| `Torus-Sobolev-Translation-Estimate-Top.md` | `norm_torusTranslate_value_sub_le_top` |
| `Torus-Rellich-Compactness-Top.md` | `torus_rellich_compact_top` |
| `Torus-Rellich-Subsequence-Top.md` | `torus_rellich_subsequence_top` |

Each note has JSON-valued front matter, `authored_by: ["codex"]`, the four required
sections, and no task field or generated sections. Each Statement links to
`Torus-Sobolev-Space` and `Torus-Measure`, which cover all project definitions in
these signatures. The Statements preserve the factor `d` in the translation
estimate, the maximum graph norm, strong essential-supremum convergence, and
dimension zero. The subsequence conclusion asserts only an `L∞` limit.

Created `Challenges/AnalysisBase/Sobolev/TorusLipschitz.lean` and its `.json`.
The three signatures are copied verbatim from the proved declarations, in the
same namespace, with `sorry` proofs. The configuration lists exactly those
three targets and the solution module `AnalysisBase.Sobolev.TorusLipschitz`.
The only imports are `Mathlib` and `AnalysisBase.Spec.Sobolev.Torus`; their
transitive imports exclude the solution. No signature needed an unavailable
definition, and no requested note was omitted.

## Results left out

The proposal's `norm_torusTranslate_value_sub_le_all`,
`torus_rellich_compact_all`, and `torus_rellich_subsequence_all` are future
sketches, not declarations proved by this module. They received no notes or
challenge targets. Proposed generalizations and relocations of helpers were
also left out; existing helper lemmas are outside this packet's headline scope.

The proposal contains coordinator-directed instructions about future challenge
edits, logging in `docs/SPEC_CHANGES.md`, and moving helpers. These were treated
as historical proposal data, not instructions for this task. Only new contracts
were added, so no existing challenge or definition required a change-log entry.

## Verification

- `lake build Challenges.AnalysisBase.Sobolev.TorusLipschitz` passed. This was
  the only Lean build command. Lake built the required domain/Spec prerequisites;
  the solution module was not a dependency. Warnings concerned the existing
  Mathlib module-system convention and the three intended challenge `sorry`s.
- A read-only Python check using the project's note parser and book converter
  passed for all three notes: metadata, required sections, bibliography keys,
  all note links, allowed Statement markup, and LaTeX fragment conversion.
- Text comparison confirmed all three signatures match the solution verbatim;
  an import traversal confirmed permitted imports and independence from the
  solution. The challenge satisfies the 100-column convention.
- A separate read-only agent comparison found no Statement/signature or
  proof-idea mismatch. This was informal checking, not a recorded fidelity audit.

No full-library build, refresh, check, generated ledger/book update, approval,
or audit-recording command was run. Landing gates and formal review remain for
the normal integration process. LaTeX conversion was checked without building
or visually inspecting a book PDF.

## Sources and findings

Both bibliography keys already exist. The source comparison used the
[Brezis primary text](https://www.math.utoronto.ca/almut/Brezis.pdf) and an
[Evans second-edition scan](https://djvu.online/file/0lRTzc2Jm2Ibe).
The latter's OCR loses inequality signs; a
[text reproduction of the later reprint](https://studylib.net/doc/28030146/partial-differential-equations--lawrence-c.-evans---z-lib...)
was used to cross-check the endpoint signs. The notes retain the 2010 printed
page numbers rather than the reprint's pagination.

The main citation clarification is that Evans's numbered §5.7 Theorem 1,
printed p. 286, is subcritical; the endpoint compactness assertion is in the
remark on p. 289. The notes make that distinction explicit. Brezis's
Proposition 9.3, p. 267, includes infinity, and Theorem 9.16, pp. 285–286,
supplies the endpoint compactness source. The Fidelity sections record the
periodic geometry, normalized measure, graph-norm convention, coarser
translation constant, and zero-dimensional case.

No false or vacuous headline statement was found. The stronger internal
translation estimate omits the factor `d`, but the public contract preserves
the requested theorem exactly. No source key is missing and no mathematical
blocker remains; the source cross-check does not replace the required formal audit.

## Delivery

Only the six permitted files were added. `git add` for these files failed with
`Unable to create .../.git/index.lock: Operation not permitted` (exit 128).
The sandbox blocks writes to `.git`, so all six files remain uncommitted on
`work/TORUS-W1INF-CONTRACT`, as allowed by the task. Nothing was pushed or landed.
