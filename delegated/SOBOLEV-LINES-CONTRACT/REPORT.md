# SOBOLEV-LINES-CONTRACT report

Completed on 2026-11-10 in `work/SOBOLEV-LINES-CONTRACT`. The first command verified that branch;
the working tree was initially clean. Only the five authorized files were added. No proof,
definition, existing challenge, generated record, or bibliography entry was changed.

## Public contracts added

- `vault/AnalysisBase/Sobolev/Sobolev-One-Variable-Absolutely-Continuous.md` documents
  `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous`.
- `vault/AnalysisBase/Sobolev/Sobolev-Restricted-To-Lines.md` documents
  `AnalysisBase.Sobolev.sobolev_restricted_to_lines`.
- `Challenges/AnalysisBase/Sobolev/SobolevLines.lean` declares both targets in
  `AnalysisBase.Sobolev`, with signatures copied exactly from the solution and `sorry` proofs.
  Its only import is `Mathlib`.
- `Challenges/AnalysisBase/Sobolev/SobolevLines.json` lists both targets and identifies
  `AnalysisBase.Sobolev.SobolevLines` as their solution module.

Both notes have the required JSON-valued front matter, `authored_by: ["codex"]`, the four
authored sections, and no task field or generated sections. Neither target signature contains
a project definition, so no project-definition links or additional interface imports are
needed. The proof's private definitions are not copied into the challenge.

## Coverage and source comparison

No proposed result was omitted: both named results are proved in the module. There are no
missing bibliography keys; both notes use the existing `evansgariepy2015` entry.

The source was checked directly in the existing PDF at
`~/Dropbox/Work/Lean/Lean4MFG/literature/books/foundations/EvansGariepy2015.pdf`:
Theorem 4.20, printed p. 188 (PDF p. 204), and Theorem 4.21, printed p. 189 (PDF p. 205;
proof continuing on printed p. 190). The theorem pages were also visually inspected.

The proposal's passages labelled “Source Statement” are reformulations, not the full printed
theorems. The important differences are recorded in each note's Fidelity section:

- Theorem 4.20 identifies the precise representative as locally absolutely continuous.
  Lean asserts existence of an almost-everywhere equal representative, with classical
  derivative equal to a prescribed locally Lp function, without identifying that representative
  with the precise representative.
- Theorem 4.21 treats full local Sobolev membership and the same precise representative in
  every coordinate direction. Lean characterizes one fixed weak coordinate derivative and
  permits its representative to depend on that direction. It neither assumes derivatives in
  the other directions nor supplies a common precise representative for all directions.
- The source parameterizes lines by transverse points in dimension n minus one. Lean uses
  almost every base point in dimension n. The note states the latter quantifier exactly and
  explains the translation invariance along a line that relates the two formulations.

The local Lp hypotheses, finite exponent range, Lebesgue measures, C1 compactly supported
tests, all compact intervals, and existence of the prescribed classical derivatives are
explicit in the Statements. No vacuity or default-zero issue was found: local Lp with p at
least one gives local integrability, compact support makes the test pairings integrable,
and the differentiated tests are C1. The chosen coordinate excludes dimension zero.

## Validation

- `lake build Challenges.AnalysisBase.Sobolev.SobolevLines` passed. The two `sorry` warnings
  are expected for independent challenge targets. Lean also emitted a Mathlib module-system
  style advisory; the file follows the required existing challenge format.
- A direct text comparison confirmed that both theorem signatures are identical to those
  in the solution module. Configuration targets, namespace, solution module, sole Mathlib
  import, permitted axioms, and Lean line lengths were checked.
- Both notes passed `project.parse_note_text`, the required metadata/section checks,
  link-target checks, `book.check_statement`, and `book.statement_to_latex` conversion.
  This checks the Statements' accepted Markdown and LaTeX conversion, not a full book build.
- A second agent reviewed the source comparison and note-to-Lean correspondence and found
  no remaining issue. This was an internal review, not a recorded cross-family fidelity audit.
- Whitespace and changed-path checks passed. No full library build, `mfg.py check`,
  `mfg.py refresh`, audit, approval, or landing command was run.

There is no unresolved statement mismatch known from this work. Full solution/challenge
kernel comparison and the normal reviews remain for the landing and review workflow.
No repository data encountered requested an action outside this task.

## Git status

Staging the five files with `git add` failed because the sandbox could not create
`.git/index.lock` (`Operation not permitted`). The five new files are therefore left
uncommitted on `work/SOBOLEV-LINES-CONTRACT`. Nothing was pushed.
