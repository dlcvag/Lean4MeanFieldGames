# CONVEX-MINIMAX-CONTRACT report

Date: 2026-11-10
Agent: codex
Branch verified before reading task files: `work/CONVEX-MINIMAX-CONTRACT`.

## Completed

Added the three requested theorem notes:

- `vault/AnalysisBase/Convex/Saddle-Point-Iff-Primal-Dual-Optimal.md`
- `vault/AnalysisBase/Convex/Von-Neumann-Minimax.md`
- `vault/AnalysisBase/Convex/Sion-Minimax.md`

Each has JSON-valued front matter, `authored_by: ["codex"]`, the proved declaration's full
name, the common challenge module, and Statement, Why it matters, Proof idea, and Fidelity
sections. None has a `task` field or generated section. Their statements describe exactly
the existing Lean results. Every definition in the signatures belongs to Mathlib, so no
project-definition links are needed.

Added `Challenges/AnalysisBase/Convex/Minimax.lean` and its `.json` configuration. The
challenge imports only Mathlib and declares all three production theorem names in
`AnalysisBase.Convex`, with signatures copied exactly and `sorry` proofs. The configuration
lists all three targets and names `AnalysisBase.Convex.Minimax` as the solution module.
These are new challenge files; no existing contract, specification, interface, or proof
was changed.

No result was omitted: all three proposed headline results are proved in the module and
their signatures need no definition outside Mathlib.

## Validation

- `lake build Challenges.AnalysisBase.Convex.Minimax` passed. This was the only Lean build.
  It reported the three expected `sorry` warnings and the warning about importing Mathlib
  without the newer module system. No module-system change was introduced in this task.
- A byte-for-byte comparison of each declaration from `theorem` through the signature,
  before `:=`, passed against `lean/AnalysisBase/Convex/Minimax.lean`.
- Python checks using the project's existing parser confirmed the required front-matter
  keys and sections, author attribution, declaration/configuration agreement, valid source
  keys, allowed challenge import, and absence of generated sections.
- All three Statements passed `book.check_statement`. The project's `book.fragment`
  converter and actual book preamble were used to compile a temporary pdfLaTeX preview.
  There were no LaTeX warnings, undefined references, or overfull boxes. The rendered pages
  of all three statements were visually inspected and the equations were legible and intact.
  Preview files are outside the repository in `/tmp/minimax-contract-preview-7pp9jx32/`.
- A second agent checked the draft notes against the production signatures and task format.
  This was a drafting check, not a recorded fidelity audit or approval.

No `mfg.py check`, `mfg.py refresh`, bare `lake build`, library build, audit-recording,
approval, landing, or push command was run.

## Source findings and differences

The Ekeland-Témam source was checked against the local scan at
`literature/books/foundations/EkelandTemam1999.pdf`,
SHA-256 `5a7d174fbd0717a7415bd8a8a3c60ed72bd242080b5091a6dea214e4a074c305`.
The source pages relevant here have PDF page numbers 15 greater than their printed page
numbers. The proposal's offsets are correct; a minus-13 mapping in the source registry
does not describe these Chapter VI pages. The registry was left unchanged.

- Saddle characterization: Chapter VI, Definition 1.1, printed p. 166; Proposition 1.2,
  printed p. 167; and Section 3.1, printed p. 179. Lean uses a specified feasible pair and
  an arbitrary complete linear order in place of the source's real-valued payoff. The
  note explains the membership conditions and the equivalent saddle inequalities.
- Von Neumann: Proposition 2.1, printed p. 171, invokes the reflexive-Banach and
  semicontinuity hypotheses on printed p. 168, with both feasible sets bounded. Remark
  2.1, printed p. 174, gives the compact-set topological-vector-space formulation. Lean
  assumes separate continuity, which is stronger than the source's one-sided
  semicontinuity, and does not assume Hausdorffness. These differences are explicit in
  Fidelity.
- Sion: Ekeland-Témam Proposition 2.3, printed p. 175, is a related convex-concave theorem,
  not the full quasiconvex-quasiconcave theorem. It also gives primal attainment and a
  coercive alternative. The direct source was verified in Sion's original paper:
  [publisher PDF](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf), Corollary **3.3 as
  printed**, immediately following Theorem 3.4, printed p. 174. The note preserves that
  printed numbering and explains the variable swap and the choice of the compact
  minimizing side. Lean asserts only equality of values in the extended real line.
  It explicitly requires nonempty `A` but allows empty `B`, when both sides are
  negative infinity. This is an intentional complete-order case, not an unbounded-real
  supremum default.

## Bibliography, uncertainty, and scope

`Ekeland` resolves in `bibliography/mfgv10_nn.bib`; the proposal's reference to
`bibliography/books.bib` is stale. No Sion entry, including the proposed
`sionGeneralMinimax1958`, exists in either bibliography file. Accordingly, all three notes
use only the existing `Ekeland` key in `sources`; the Sion note identifies and links its
primary source in Fidelity. Adding the missing canonical citation remains outside this
packet.

The proposal suggests adding a bibliography entry on `main`. That is an instruction-like
suggestion outside the authorized file list, so it was not followed; the user was informed.
No other out-of-scope instruction encountered in the task data was followed.

No mathematical defect was found. The source's term "convex spaces" was not assigned an
unverified Hausdorff convention in the Sion comparison. Formal audits, ledger generation,
and landing gates remain for the normal integration workflow. Only the six authorized
files were added.

## Commit status

All six files are left uncommitted. Staging the explicit allowed-file list with `git add`
failed because the sandbox refused creation of `.git/index.lock` (`Operation not permitted`).
No attempt was made to bypass the read-only Git metadata, and no push was made.

Suggested commit subject: `docs(convex): add minimax notes and challenge contracts`

Required commit trailer: `Agent: codex`
