# BV-SOBOLEV-INEQUALITIES-CONTRACT report

Date: 2026-11-10.
Branch verified before reading or editing: `work/BV-SOBOLEV-INEQUALITIES-CONTRACT`.

## Completed

Added the three requested public theorem notes:

| Note | Declaration in `AnalysisBase.BoundedVariation` |
|---|---|
| `BV-Sobolev-Inequality` | `bv_sobolev_inequality` |
| `BV-Poincare-Ball` | `bv_poincare_ball` |
| `BV-Poincare-Ball-Zero-Set` | `bv_poincare_ball_zero_set` |

Each note has JSON-valued front matter, `authored_by: ["codex"]`, the four requested
sections, and a Statement link to `Bounded-Variation`, which covers every project
definition in the signatures. There are no task fields or generated sections.
All citations use the existing canonical key `evansgariepy2015`.

Added `Challenges/AnalysisBase/BoundedVariation/SobolevInequalities.lean` and its JSON
configuration. The challenge contains all three target names in the production
namespace, with signatures copied byte-for-byte from the proved declarations and
`sorry` as each proof. Its only imports are `Mathlib` and
`AnalysisBase.Spec.BoundedVariation.Basic`. The configuration names the production
solution module and all three targets, permitting only `propext`, `Quot.sound`, and
`Classical.choice`.

No results were omitted: all three proposed results are proved in the module, and
their signatures need no definitions outside the permitted specification imports.
No proof, existing challenge, specification, interface, bibliography, ledger, or
review record was changed. Only the six authorized files were added.

## Source comparison and findings

The registered Evans–Gariepy revised-edition PDF was available read-only in the main
project's literature directory even though this clone has no `literature/` folder.
Its SHA-256 matches the registered value
`97ae1246fec02b56b53f5e56af16cc4b8a760851d38b40a8facf8210cf14bbbc`.
Printed pp. 216–217 were inspected, with Definition 5.2 on p. 194 and the notation
on p. 293 checked for the source's conventions.

The notes explicitly record these points:

- All three statements are Theorem 5.10(i)–(iii), §5.6.1, printed p. 216. Proof (i)
  is on p. 216 and proofs (ii)–(iii) are on p. 217. The production docstring for
  (iii) cites its proof page, p. 217; the new note gives both pages without editing
  that module.
- For the two ball results, the source assumes local BV on all of Euclidean space.
  Lean requires only local integrability on the chosen open ball and finite
  variation there, with no assumptions outside it. These weaker local hypotheses
  are stated in full. The ball-mean theorem also explicitly concludes integrability
  on the whole ball, making its average non-vacuous.
- In the source, the norms, means, and zero-set volumes use closed balls, while the
  derivative mass is evaluated on their open interiors. Lean uses open balls for
  every quantity. The Lebesgue quantities agree because spheres are null, and the
  variation is still taken on the intended open set.
- The source writes derivative mass; Lean uses the defining divergence-test
  supremum. The notes identify this representation difference. Functions remain
  representatives rather than equivalence classes, consistent with the source.
- Lean states the dimension restriction and positivity of constants explicitly.
  The source's dimension range comes from the exponent-one Sobolev inequality
  (Theorem 4.8, p. 162); its constants can be enlarged to make them positive.
- The zero-set fraction is expressed by multiplication rather than division by
  the ball's volume. Positive radius makes these equivalent. The proof's constant
  differs from the source proof's witness, but the statements only assert existence.
- The zero-set proof does not need to use its finite-variation or upper-bound-on-alpha
  premises to prove the extended-value estimate. Both premises remain in the
  challenge and note exactly as they appear in the proved declaration.

No false or vacuous target was identified. The explicit integrability hypotheses
or conclusions, dimension restriction, and positive radius prevent the relevant
junk-integral and zero-denominator issues. No repository data or source encountered
instructions to act outside this task.

## Validation

- Passed `lake build Challenges.AnalysisBase.BoundedVariation.SobolevInequalities`.
  This was the only Lean build, run once. It also built the required BV specification.
  Warnings were the expected three challenge `sorry` warnings and the existing
  Mathlib module-system import advisory for the specification and challenge.
- Checked all three signatures byte-for-byte against production, the JSON target
  list and permitted axioms, allowed imports, and challenge line lengths.
- Parsed all three notes with the project's standard-library parser; checked exact
  metadata fields, section structure, bibliography key, resolving note links, and
  absence of task fields and generated sections.
- Passed the project's Statement grammar checker and Markdown-to-LaTeX converter.
  The check caught `<r` being mistaken for HTML; spacing in the two ball formulas
  was corrected without changing their meaning.
- Typeset the statements with the project's converter and book preamble in a
  temporary directory under `/tmp`, then rendered and inspected all three pages.
  Shortened the ball theorem's title to remove an overfull line. Final LaTeX output
  has no warnings or overfull/underfull boxes. No book output was written in the repo.
- A second agent reviewed the notes and challenge against the production signatures
  and found no mathematical mismatch. This is an authoring check, not a registered
  cross-family fidelity audit.
- Checked whitespace and the final changed-file allowlist. No broad library build,
  `mfg.py check`, refresh, approval, or audit-recording command was run.

## Remaining work and Git

No unresolved mismatch was found between the new contracts and the proved
declarations. Independent fidelity review and the full landing gates remain for
the normal project workflow; they were deliberately not run in this packet.

The sandbox makes `.git` read-only. Staging the six authorized files with `git add`
failed with `Unable to create .../.git/index.lock: Operation not permitted` (exit 128).
Work is left uncommitted on `work/BV-SOBOLEV-INEQUALITIES-CONTRACT`; nothing was pushed
or landed. The intended commit is `docs(bv): add Sobolev inequality contracts`, with
trailer `Agent: codex`.
