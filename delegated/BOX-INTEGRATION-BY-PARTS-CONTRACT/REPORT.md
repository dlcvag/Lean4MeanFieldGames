# BOX-INTEGRATION-BY-PARTS-CONTRACT report

Date: 10 November 2026. Agent: codex.

## Scope and result

The first command was `git branch --show-current`; it returned
`work/BOX-INTEGRATION-BY-PARTS-CONTRACT`. The worktree was initially clean.

Created the three requested notes:

- `vault/AnalysisBase/Domains/Box-Gauss-Green.md` for
  `AnalysisBase.Domains.box_gauss_green`.
- `vault/AnalysisBase/Domains/Box-Integration-By-Parts.md` for
  `AnalysisBase.Domains.box_integration_by_parts`.
- `vault/AnalysisBase/Domains/Box-Integration-By-Parts-Zero-Boundary.md` for
  `AnalysisBase.Domains.box_integration_by_parts_zero_boundary`.

Each note has JSON-valued front matter, the four required authored sections, the existing
`evansPartialDifferentialEquations2010` bibliography key, and no task field or generated section.
The Statements include neighborhood regularity, all quantifiers, the coordinate measures,
collapsed sides, and the one-dimensional case. The zero-boundary note specifies pointwise
vanishing of only the first factor on the full topological frontier.

Created `Challenges/AnalysisBase/Domains/BoxIntegrationByParts.lean` and its `.json` configuration.
The challenge imports only Mathlib and declares all three public theorem names in
`AnalysisBase.Domains`, with their signatures copied exactly from production and `sorry` proofs.
The configuration lists all three targets and the existing solution module.

No requested result was omitted: all three are proved, and none requires a project definition
outside `Spec/` or `Interface/`. The production module's private helper lemmas are not public
targets and received no separate notes or challenges. There were no missing bibliography keys
or project-definition notes to report; these signatures use only Mathlib definitions.

Only the six allowed files were authored. No proof, proposal, existing challenge, trusted-layer
definition, ledger, review record, bibliography, or generated book file was changed.

## Source verification and findings

Read the local scan at
`literature/books/foundations/Evans2010.pdf`.
Visually checked printed pp. 711–712 (PDF pages 720–721) and the function-space definitions on
printed p. 702 (PDF page 711). The source references are Appendix C.2, Theorem 1(ii), equation
(2), for Gauss–Green; Theorem 2, equation (3), for integration by parts; and the unnumbered
zero-boundary corollary of Theorem 2. The single-coordinate identity is Theorem 1(i), printed
p. 711, and remains an internal helper in production.

Two claims in the proposal required correction in the notes, without changing Lean:

1. Evans assumes a bounded open domain with a `C¹` boundary. A nondegenerate box in dimension
   at least two has corners, so these are box analogues, not literal specializations satisfying
   his domain hypothesis. Lean uses explicit coordinate-face integrals in place of boundary
   surface measure and a normal field. Equal endpoints extend the setting to collapsed boxes.
2. The proposal identifies Evans's `C¹` regularity on the closure with regularity on an open
   neighborhood. Appendix A, printed p. 702, instead defines it using uniform continuity on
   bounded subsets of the interior of all derivatives through order one, hence continuous
   extensions to the closure. Lean explicitly assumes ambient `ContDiffAt` at every box point,
   equivalent to `C¹` regularity on an open neighborhood. Each note states this actual
   hypothesis and records the distinction; no extension theorem is claimed.

The notes also record the swap of the scalar names in Evans's integration-by-parts formula,
the closed integration domain, the coordinate-space encoding and index relabeling, and the
zero-boundary condition's classical pointwise meaning. The regularity gives genuine derivatives
and integrability on compact volume and face domains. No vacuous or false proved statement was
found. For collapsed boxes the zero volume and cancellation of face terms are genuine geometric
degeneracies; the frontier then equals the box.

The earlier `delegated/BOX-INTEGRATION-BY-PARTS/TASK.md` contains an instruction not to write
notes or challenges. It belongs to the earlier proof task and was treated as historical data,
not as an instruction overriding this packet. This was reported to the user during the work.

## Validation

- `lake build Challenges.AnalysisBase.Domains.BoxIntegrationByParts` passed. It was the only
  Lean build command, and no concurrent Lean build was started. The output contained the three
  expected target-`sorry` warnings and the advisory about importing Mathlib without `module`.
- A direct text comparison verified that all three challenge signatures match the production
  signatures character for character. The namespace, imports, target order, configuration module
  names, and fixed permitted-axiom list were checked.
- The project's `project.parse_note_text`, `book.check_statement`, and
  `book.statement_to_latex` accepted all notes. Checks covered the exact front matter fields,
  four required sections, authorship, declaration mapping, source key, absence of generated
  content, and resolution of note links.
- Converted the three Statements with the project's book converter and LaTeX preamble into a
  temporary document under `/tmp/box-contract-review/`. Two pdfLaTeX passes succeeded; the final
  log had no warnings or overfull/underfull boxes. Rendered and visually checked all three
  statement pages: formulas, signs, titles, and prose fit without clipping.
- A second Codex agent reviewed the five contract files read-only, finding no mathematical or
  signature mismatch. Its suggestion to define the coordinate vector explicitly in both scalar
  Statements was applied. This consultation is not a recorded fidelity audit or approval.

No `mfg.py check`, `mfg.py refresh`, bare library build, formal audit, approval, landing, or push
was run. Full landing gates and the required later fidelity reviews remain outside this packet.

## Uncertainties and commit status

There are no unresolved omissions or source-page uncertainties. The source differences above
remain material for the later fidelity audit; the notes do not claim Evans's full smooth-domain
theorems or derive neighborhood extensions from his function-space definition.

The sandbox blocked staging all six allowed files: `git add -- ...` exited 128 because it could
not create `.git/index.lock` (`Operation not permitted`). The work is therefore complete but
uncommitted on `work/BOX-INTEGRATION-BY-PARTS-CONTRACT`, as the task permits. No commit or push
was performed. Suggested commit subject: `docs(domains): add box integration by parts contracts`,
with trailer `Agent: codex`.
