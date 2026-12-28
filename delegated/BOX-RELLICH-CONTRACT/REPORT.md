# BOX-RELLICH-CONTRACT report

Date: 2026-11-10. Agent: codex. Branch: `work/BOX-RELLICH-CONTRACT`.

## Delivered

- `vault/AnalysisBase/Sobolev/Box-Rellich-Totally-Bounded.md` describes
  `AnalysisBase.Sobolev.box_c1_rellich_totallyBounded`.
- `vault/AnalysisBase/Sobolev/Box-Rellich-Subsequence.md` describes
  `AnalysisBase.Sobolev.box_c1_rellich_subsequence`.
- `Challenges/AnalysisBase/Sobolev/BoxRellich.lean` declares both targets in
  `AnalysisBase.Sobolev`, with signatures copied exactly from the proved module and
  `sorry` only as the two target proofs. It imports only Mathlib.
- `Challenges/AnalysisBase/Sobolev/BoxRellich.json` lists both targets and names
  `AnalysisBase.Sobolev.BoxRellich` as the solution module.

Both requested results are proved in the module; none was omitted. The proposal's
suggested note names contain `Box-C1-Rellich`, but this task specifies `Box-Rellich`;
the delivered filenames follow the task. No project definition occurs in either
signature, so no definition had to be moved, copied, or linked in the Statements.
Private supporting lemmas were not promoted into additional contracts.

The notes use the required JSON-valued front matter, `authored_by: ["codex"]`, four
authored sections, and no task field or generated sections. The challenge is new;
no existing challenge, Spec, Interface, or production file was changed.

## Source verification and fidelity findings

The existing keys `evansPartialDifferentialEquations2010` and
`brezisFunctionalAnalysisSobolev2010` are present in the bibliography. No key is
missing and no bibliography edit was needed. The Brezis key ends in 2010, while its
bibliography entry correctly dates the book to 2011.

The local originals were read and the relevant pages visually inspected:

- `literature/books/foundations/Evans2010.pdf`:
  Section 5.7, Definition and Theorem 1, printed p. 286 (PDF page 301), and the
  remark on printed p. 289 (PDF page 304).
- `literature/books/foundations/Brezis2011.pdf`:
  Theorem 9.16, printed p. 285 (PDF page 300), with proof continuing on p. 286;
  the Sobolev norm is defined on printed p. 263 (PDF page 278).

The notes make the following distinctions explicit:

- The results concern globally continuously differentiable real-valued functions,
  not the full Sobolev space, and target only the matching finite exponent
  `1 ≤ p < ∞`. The cited sources also supply other target spaces and compactness
  into `L∞`; Evans's p. 289 remark explicitly includes infinity.
- Both cited theorem statements assume bounded open domains with `C¹` boundary.
  Boxes have corners in dimensions at least two, so the proof is a box analogue
  based on reflection, not a literal specialization of that boundary hypothesis.
  Closed and open positive-width boxes have the same restricted measure up to
  their null boundary in positive dimension.
- The coordinate-sum norm is exactly Brezis's convention on p. 263, not a
  deviation from his norm. The reflected extensions need not be globally `C¹`;
  the proof uses coordinate-line calculus away from reflection interfaces.
- Neither theorem assumes ordered corners or positive dimension. A side of
  nonpositive length gives zero restricted measure. Dimension zero instead gives
  the one-point empty product of mass one and an empty derivative sum.
- The first conclusion is total boundedness of the displayed set, not compactness
  of that set. The second provides only an `Lp` limit, with no regularity claim
  about that limit.
- The subsequence hypothesis uses `ENNReal.ofReal C`, hence the real bound is
  `max(C, 0)`. The proposal's prose and production docstring write `C` instead,
  which is inaccurate for a fixed negative `C`. The note states the truncation
  exactly, without adding a positivity hypothesis. Zero functions satisfy even
  the negative-`C` case. This is a wording discrepancy, not a false theorem;
  production code and proposal were left untouched as required.

Global `C¹` regularity ensures that `fderiv` is the genuine derivative, and
continuity on the compact box makes the displayed norms finite. No vacuity or
junk-value defect was identified. No repository content was found that attempted
to redirect this task outside its authorized scope.

## Verification

- The initial branch check returned `work/BOX-RELLICH-CONTRACT`; the initial
  working tree was clean.
- `lake build Challenges.AnalysisBase.Sobolev.BoxRellich` succeeded. Its warnings
  were the expected two target `sorry` warnings and the Mathlib module-system
  advisory. This was the only Lean build run.
- A read-only Python check compared both complete signatures byte for byte with
  the production source and checked target coverage, the solution-module name,
  the Mathlib-only import, two target admissions, and the 100-column Lean limit.
- The repository's `project.parse_note_text`, `book.check_statement`, and
  `book.statement_to_latex` accepted both notes. Checks also verified exact
  front-matter fields, authored sections, bibliography keys, note links, and
  absence of generated content.
- Independent read-only reviews checked mathematical fidelity, the source pages,
  and the final notes and challenge. These were consultations, not recorded
  fidelity audits or human approvals.
- Final scope and whitespace checks passed for exactly the five allowed files.

No library build, refresh, full project check, approval, audit record, landing, or
push was performed. The task's landing gates remain responsible for those checks.
No unresolved uncertainty remains about the copied signatures or cited source
pages; the documented proposal/docstring discrepancy remains outside this task.

## Commit status

The five allowed files remain uncommitted on `work/BOX-RELLICH-CONTRACT`.
Staging those files with `git add -- ...` failed with exit code 128:

```text
fatal: Unable to create '~/WorkLocal/lean4mfg/delegated/BOX-RELLICH-CONTRACT/.git/index.lock': Operation not permitted
```

The sandbox blocks writes to `.git`, so no commit was possible and no push was
attempted. Suggested commit message for collection:

```text
docs(sobolev): add box Rellich contracts

Agent: codex
```
