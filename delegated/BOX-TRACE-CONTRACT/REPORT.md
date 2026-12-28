# BOX-TRACE-CONTRACT report

Date: 2026-11-10

The first command was `git branch --show-current`; it returned
`work/BOX-TRACE-CONTRACT`. The working tree was initially clean.

## Delivered

- `vault/AnalysisBase/Sobolev/Interval-C1-Endpoint-Bound.md` documents
  `AnalysisBase.Sobolev.interval_c1_endpoint_bound`.
- `vault/AnalysisBase/Sobolev/Box-C1-Face-Trace-Inequality.md` documents
  `AnalysisBase.Sobolev.box_c1_face_trace_le`.
- `vault/AnalysisBase/Sobolev/Box-C1-Slice-Holder.md` documents
  `AnalysisBase.Sobolev.box_c1_slice_holder`.
- `Challenges/AnalysisBase/Sobolev/BoxTrace.lean` contains those three declarations
  in their production namespace, with signatures copied exactly and `sorry` proofs.
  It imports only Mathlib.
- `Challenges/AnalysisBase/Sobolev/BoxTrace.json` lists all three targets and the
  solution module `AnalysisBase.Sobolev.BoxTrace`, using the standard permitted axioms.

All three proposed results are proved in the module, so none was omitted. All signature
definitions are from Mathlib; no project-definition note links or new definitions are
needed. Both bibliography keys already exist. Notes have the required JSON-valued
front matter, `authored_by: ["codex"]`, four authored sections, no `task` field and no
generated section. No production code, existing challenge, `Spec/` or `Interface/`
file was changed.

## Validation

`lake build Challenges.AnalysisBase.Sobolev.BoxTrace` succeeded. The module build
took 27 seconds and reported the three expected `sorry` warnings and the Mathlib
module-system advisory. This was the only Lean build command; no full-library build,
`mfg.py check`, `mfg.py refresh`, approval or audit-recording command was run.

Read-only Python checks using the repository's `project` and `book` modules passed:
front-matter schema, section names, bibliography keys, note links, restricted Statement
grammar, and Statement-to-LaTeX conversion. All three target signatures match the
production source byte for byte through `:= by`. The configuration covers exactly the
documented targets; challenge imports, proof placeholders and 100-column line lengths
were checked. A separate read-only agent review found no mathematical mismatch.
Full book rendering and the landing gates remain for integration.

## Source checks and findings

The source PDFs were read from the main checkout's
`literature/books/foundations/` directory. Their SHA-256 hashes match the registry:

- Brezis2011: `1575d1bf37916451e25dcec1d683ba20818466b93bec56ec751eb7dbc647e21f`.
- Evans2010: `88d510234ece42191db68d3c78dfe3a2b98b247366bfbb09c549403b7a53d652`.

A source-review agent checked the relevant formulas visually. Printed-to-PDF page
locations were Brezis 204–205 / 219–220, 212–213 / 227–228, and 315 / 330;
Evans 271–272 / 286–287 and 274 / 289. PDF page numbers here are one-based.

The main attribution surprise is that Brezis, Theorem 8.8, estimate (5), is a general
Sobolev embedding bound, not the exact powered endpoint formula claimed by a literal
reading of the production docstring. The note identifies the formalized estimate as
a related local result with constants proved here. The proof module was left unchanged.
Evans's cited arguments likewise supply local trace methods, not the exact box formulas:
the notes distinguish the smooth coordinate-box estimates from the general Sobolev
trace operator and the half-space zero-trace argument. Brezis, Theorem 8.8, proof of
(6), printed p. 213, was added as a direct scalar Hölder reference.

The notes explicitly retain $p=1$, zero-dimensional faces, and permitted degenerate
sides. The slice bound has positive Hölder exponent only when $p>1$; for $p=1$ its
factor is one, including $s=t$ under $0^0=1$. The face estimate requires positivity
only of the selected side. The interval theorem assumes differentiability within
the interval, with no ambient endpoint differentiability; the proof handles endpoint
derivative values through almost-everywhere equality. No vacuity defect was found.
No optimality claim is made for the constants.

No unresolved statement or source mismatch remains in the new notes. These checks do
not constitute an independent-family fidelity audit or human approval. No repository
data or source text encountered tried to direct work outside this task.

## Git handling

Only the six authorized files were changed. Work is prepared on
`work/BOX-TRACE-CONTRACT`. Staging the six files with `git add -- ...` failed with
`fatal: Unable to create '.../.git/index.lock': Operation not permitted` (exit 128).
The sandbox exposes `.git` as read-only. All deliverables are left uncommitted;
no commit or push was performed.
