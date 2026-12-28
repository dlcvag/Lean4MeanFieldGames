# BOX-GREEN-FORMULAS-CONTRACT report

Date: 2026-11-10. Agent: codex.

The first command confirmed `work/BOX-GREEN-FORMULAS-CONTRACT`. The initial working
tree was clean. Only the seven files allowed by the task were added; no proof,
dependency, existing challenge, generated status, ledger, or review record was changed.

## Deliverables

| Vault note | Proved declaration in `AnalysisBase.Domains` |
| --- | --- |
| `Box-Green-Laplacian-Flux.md` | `box_green_laplacian_flux` |
| `Box-Green-First-Identity.md` | `box_green_first_identity` |
| `Box-Green-Second-Identity.md` | `box_green_second_identity` |
| `Box-Poisson-Weak-Formulation.md` | `box_poisson_weak_formulation` |

All notes are under `vault/AnalysisBase/Domains/`. They have JSON-valued front matter,
`authored_by: ["codex"]`, the required four prose sections, the existing Evans source
key, and no `task` field or generated sections. Each Statement states the actual
regularity, dimension, box ordering, measure, and boundary assumptions. The three
face identities explain the one-dimensional and degenerate cases.

Added `Challenges/AnalysisBase/Domains/BoxGreen.lean` and `BoxGreen.json`. The challenge
contains the same four public names, namespace, open context, and verbatim theorem
signatures as `lean/AnalysisBase/Domains/BoxGreen.lean`, with only `sorry` proofs.
It imports only Mathlib. The configuration lists all four targets, the solution
module, and the three permitted axioms.

## Coverage and omissions

No requested result was omitted: all four are proved public declarations in the
module. No signature uses a project definition, so no definition needs moving or
copying and there are no project-definition note links to supply. Private helper
lemmas were not promoted to targets or notes. The challenge is new, so no existing
contract was changed and no `SPEC_CHANGES.md` entry is needed.

The bibliography already contains `evansPartialDifferentialEquations2010`; no source
key is missing or invented.

## Source verification and fidelity findings

Read the actual second-edition Evans PDF at
`literature/books/foundations/Evans2010.pdf`.
The bibliography's `file` field is empty, but the local source was available. Checked
the printed source pages, including visual inspection of the formulas and conventions:

- Appendix A, Function spaces (i), printed p. 702: Evans defines
  $C^k(\overline U)$ by uniform continuity of derivatives on bounded subsets of $U$,
  yielding continuous boundary extensions. The proposal incorrectly identifies that
  convention with ambient regularity on an open neighbourhood. The notes distinguish
  it from Lean's `ContDiffAt` assumptions; no extension theorem is claimed.
- Appendix C.2, printed pp. 711-712, Theorem 3(i)-(iii): Evans assumes a bounded open
  domain with $C^1$ boundary. A multidimensional box has corners. The notes therefore
  describe coordinate-box analogues proved by face formulas, rather than literal
  specializations of that smooth-boundary theorem. Lean also permits zero widths.
- Theorem 3(ii) has a shared $C^2$ header in Evans; Lean only requires $C^1$ for the
  first factor. This is recorded explicitly. The irrelevant second function from
  the source's common header is omitted in the Laplacian flux theorem.
- §6.1.1-6.1.2, printed pp. 311-314: the Poisson source is the specialization
  $L=-\Delta$ (p. 313) of the unnumbered motivation, equation (7) on p. 314, not a
  numbered theorem. Lean proves a classical testing identity with ambient $C^1$
  boundary-zero tests, assumes the PDE on the whole closed box, and assumes no
  boundary condition on $u$. It does not prove Sobolev membership, density, or the
  full weak Dirichlet solution definition (9). These distinctions are in the note.

All derivatives are protected by the smoothness assumptions. Volume and face
integrands are continuous on compact integration domains, hence integrable. For
Poisson, the equation identifies $f$ with the continuous negative Laplacian on the
box. No false or junk-value-dependent statement was found. Zero-volume degenerate
boxes are legitimate endpoint cases, and the face formulas avoid asserting an
outward unit normal for them.

## Validation

- Ran exactly one Lean build: `lake build Challenges.AnalysisBase.Domains.BoxGreen`.
  It passed. Output contained the four expected `sorry` warnings and Mathlib's
  module-system advisory; there were no errors.
- Compared all four signature texts against the solution: exact matches. Checked
  the target list, Mathlib-only import, JSON configuration, and Lean line lengths.
- Used the repository's pure note parser and Statement checker to validate the
  metadata, section names, links, and permitted Markdown/LaTeX syntax.
- Converted all four Statements with the repository's book converter, compiled them
  using the book preamble in a temporary directory outside the checkout, and visually
  inspected all four rendered pages. Fixed an overflowing first-identity display;
  the final compilation had no layout warnings.
- A second Codex agent independently checked the note wording against Lean and the
  source. This was a drafting check, not a recorded fidelity audit or approval.
- The final scope and whitespace checks passed: exactly the seven authorized new
  files, with no tracked file changes or whitespace errors.

As instructed, no full library build, `mfg.py check`, `mfg.py refresh`, audit,
approval, landing, or push was run. Full landing gates and independent fidelity
review remain for the normal workflow. No mathematical or source-location
uncertainty remains from this task. No source-content instruction redirecting work
outside this task was found or followed.

## Commit status

Left uncommitted on `work/BOX-GREEN-FORMULAS-CONTRACT`. The ordinary `git add` of
the seven allowed files failed with exit code 128 because the sandbox cannot create
`.git/index.lock`: `Operation not permitted`. No files were staged and no commit or
push was made. Suggested commit message:

```text
docs(domains): add box Green formula contracts

Agent: codex
```
