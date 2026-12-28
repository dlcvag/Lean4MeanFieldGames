# TORUS-DIFFERENCE-QUOTIENTS-CONTRACT report

Date: 2026-11-10

## Completed work

The first command, `git branch --show-current`, returned
`work/TORUS-DIFFERENCE-QUOTIENTS-CONTRACT`. The checkout was initially clean.

Added all three requested notes, each with JSON-valued front matter,
`authored_by: ["codex"]`, the four required sections, and no task field or generated
content:

- `vault/AnalysisBase/Sobolev/Torus-Difference-Quotient-Criterion.md` documents
  `AnalysisBase.Sobolev.torus_differenceQuotient_criterion`.
- `vault/AnalysisBase/Sobolev/Torus-Difference-Quotient-Tendsto.md` documents
  `AnalysisBase.Sobolev.torus_differenceQuotient_tendsto`.
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Iff-Translation-Lipschitz.md` documents
  `AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz`.

Added `Challenges/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean` and its JSON
configuration. The three theorem names, namespaces, and signatures match the proved
module exactly; each target proof is `sorry`. The configuration lists exactly those
three targets and names `AnalysisBase.Sobolev.TorusDifferenceQuotients` as the solution.

The challenge imports only `Mathlib` and `AnalysisBase.Spec.Sobolev.Torus`. Its local
import closure does not reach the solution. All project definitions used by these
signatures are available through the permitted imports; none was moved or copied.
Each note's Statement links to `Torus-Measure` and `Torus-Sobolev-Space`, which own the
quotient map, measure, Sobolev space, value map, and gradient maps.

No results were omitted: all three proposed headline results are proved in the module.
No production proof, existing challenge, Spec, Interface, bibliography, review record,
ledger, or generated book file was changed. These are new challenge files, so the
existing-contract change guard does not require a `SPEC_CHANGES.md` edit.

## Fidelity and source checks

Both requested bibliography keys exist. Brezis's canonical key ends in `2010`, but its
entry records the publication year as 2011; the key was retained unchanged.

The source checks used the primary book text, including the university-hosted copies
of [Brezis](https://www.math.utoronto.ca/almut/Brezis.pdf) and
[Evans](https://bildungsportal.sachsen.de/opal/auth/RepositoryEntry/48969973771/CourseNode/1649298446071011008/pde-evans.pdf).
The Evans PDF could not be fetched in full by the browsing tool; indexed primary-book
text and a [second-edition transcription](https://djvu.online/file/0lRTzc2Jm2Ibe)
were also used to check the cited statements and printed page numbers.

- Evans, second edition, §5.8.2, Theorem 3, printed pp. 292–293, supplies the
  difference-quotient estimate and converse. His vector difference-quotient and
  vector-gradient bounds differ from the coordinatewise bounds with the same constant
  in the Lean criterion.
- Brezis, Proposition 9.3, printed p. 267, proof pp. 267–268, includes
  `1 < p ≤ infinity`; the Lean criterion and equivalence retain only finite exponents.
- Evans, §5.3.2, Theorem 2, printed p. 265, gives smooth approximation on bounded
  open domains. Brezis, Theorem 9.2, printed p. 265, gives global value approximation
  and local gradient approximation, with global gradient approximation on Euclidean
  space. The convergence note explains the use of global periodic smooth density.
- The strong-convergence statement is derived from bounds and approximation; the
  notes do not claim that the cited numbered theorems directly state this torus limit.

All notes distinguish Euclidean local statements from the global periodic adaptation
with normalized Haar measure. They record the precise exponent endpoints, real-valued
native Lp classes, and dimension-zero behavior. The criterion preserves a common
nonnegative constant for all coordinates and all steps. The equivalence claims only
existence of a constant, not an optimal value. The convergence limit is two-sided and
punctured, so division at zero does not enter it. No unexpected vacuity or false
statement was found in this contract-writing review; this is not a recorded fidelity
audit or a human approval.

## Validation

- Ran only `lake build Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients`.
  It passed. Lake compiled the challenge and its required Spec/Interface/domain
  dependencies in this fresh clone; the solution module was not built. Warnings were
  the expected three `sorry` declarations and Mathlib module-system import warnings.
  No simultaneous Lean builds, full library build, `mfg.py check`, or refresh ran.
- Verified all three challenge signatures against production byte-for-byte, the
  exact JSON target list, allowed imports, source-token restrictions, and Lean line
  lengths at most 100 columns.
- Parsed all new note front matter and sections with the project's parser. Checked
  resolving links, existing bibliography keys, one declaration per note, and absence
  of generated sections and task fields.
- Ran the project's Statement syntax checker and LaTeX converter, then compiled the
  three Statements with pdfLaTeX in a temporary directory. All passed without
  overfull boxes. Temporary LaTeX artifacts were removed. Spacing around the strict
  exponent inequality was adjusted to avoid the Statement checker's HTML heuristic.
- A second agent independently compared the notes with the signatures and proof
  ideas. Its only correction was clarifying that in dimension zero the gradient
  tuple is empty, not the weak-gradient graph itself.
- The final scope check found exactly the six allowed new files, no tracked-file
  changes, and no trailing whitespace in the new files.

## Remaining work and observations

No implementation blocker or missing source key remains. The landing gates still
need to perform the compiled challenge comparison and other project-wide checks;
audits and human review remain separate work. No formal audit or approval was recorded.
No repository content was encountered that attempted to redirect this task outside
its authorized scope.

## Commit status

The attempt to stage the six permitted files with `git add` failed with:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox prevents writes to `.git`. All six files are therefore left uncommitted
and unstaged on `work/TORUS-DIFFERENCE-QUOTIENTS-CONTRACT`, as the task permits.
No commit was made and nothing was pushed. A suitable commit message is
`feat(sobolev): add torus difference quotient contracts`, with trailer `Agent: codex`.
