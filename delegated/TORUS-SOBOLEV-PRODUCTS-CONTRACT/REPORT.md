# TORUS-SOBOLEV-PRODUCTS-CONTRACT report

Date: 2026-11-11
Agent: codex
Branch verified before reading the task: `work/TORUS-SOBOLEV-PRODUCTS-CONTRACT`.

## Delivered

Created the three requested theorem notes:

- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Smooth-Multiplier.md`
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Bounded-Product.md`
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Max.md`

Each note identifies its proved declaration, uses the requested JSON-valued front
matter and four sections, links the project definitions from its Statement, and
records the source theorem, printed pages, and differences in Fidelity. There are
no task fields or generated sections.

Created `Challenges/AnalysisBase/Sobolev/TorusProducts.lean` and its `.json` configuration.
The challenge contains these three targets in namespace `AnalysisBase.Sobolev`:

- `torus_sobolev_smooth_multiplier`
- `torus_sobolev_bounded_product`
- `torus_sobolev_max`

Their signatures were copied verbatim from the production module; each proof is
`sorry`. Imports are only `Mathlib` and `AnalysisBase.Spec.Sobolev.Torus`. The
configuration names all three targets, the existing solution module, and the three
permitted axioms. The challenge's project import closure excludes its solution.

## Coverage and source fidelity

All three proposed headline results are proved in the module. None was omitted,
and no target required moving or copying a definition. The construction helpers
`mulSmooth`, `mulBounded`, `sup` and their projection lemmas remain implementation
details outside these three requested contracts. Their signatures use production
definitions and were not added as extra targets.

All requested bibliography keys already exist; no key was invented or changed.
Source content was checked against these online copies:

- [Evans, second edition](https://djvu.online/file/0lRTzc2Jm2Ibe): §5.2.3,
  Theorem 1(iv), printed p. 261; the note records the first-order, finite-exponent
  specialization and replacement of Euclidean compact support by periodic smoothness.
- [Evans–Gariepy, revised edition](https://dokumen.pub/measure-theory-and-fine-properties-of-functions-revised-1482242389-9781482242386.html):
  §4.2.2, Theorem 4.4(i), (iii), printed p. 153, with proofs on pp. 154–155.
  Maximum is a corollary of the positive-part formula, not a separately stated
  two-function maximum theorem. Definition 4.2(iv), printed p. 144, retains
  representatives rather than identifying functions equal almost everywhere;
  the notes distinguish Lean's native `Lp` classes.
- [Brezis](https://math.jhu.edu/~sire/brezis.pdf): §9.1, Proposition 9.4, printed
  p. 269, proof pp. 269–270. The source includes the infinite exponent, whereas
  the bounded-product contract requires finite `p`. The existing bibliography key
  ends in `2010`, but its publication year is 2011, as used in the note.

All Statements retain real scalars, natural dimension including zero, normalized
Haar measure, finite `p`, almost-everywhere identities, and every formal hypothesis
and conclusion. In particular, the product's value is essentially bounded, and
the maximum selects the first input's derivative where the two values are equal.

## Validation

- `lake build Challenges.AnalysisBase.Sobolev.TorusProducts` passed. This was the
  only Lean build command. Lake rebuilt the required domain/spec/interface
  prerequisites automatically; the solution module was not built. Warnings were
  the existing Mathlib module-system advisory and the three expected challenge
  `sorry` warnings.
- A source-text comparison confirmed all three challenge signatures match the
  production signatures exactly.
- The project note parser accepted the front matter. Checks confirmed the required
  fields and sections, author array, bibliography keys, and all note links.
- `book.check_statement` and `book.statement_to_latex` passed for all three
  Statements. The converter initially treated `u(x)<v(x)` as HTML; inserting spaces
  around the strict inequality fixed it without changing the mathematics.
- Checked challenge imports, target/configuration agreement, three proof holes,
  and the 100-column Lean line limit.
- A second agent independently reviewed the declarations and completed notes;
  no remaining statement mismatch or vacuity concern was found. This was a task
  review, not a recorded fidelity audit or approval.

No library proof, existing challenge, specification, interface, ledger, book output,
review record, task file, or bibliography was changed. Neither `mfg.py check` nor
`mfg.py refresh`, a whole-library build, landing, approval, or pushing was run.

## Uncertainties and observations

No unresolved contract issue was found. The smooth-multiplier headline retains
`p ≠ ⊤` even though its internal construction does not use that hypothesis. The
source's maximum citation needed the corollary clarification described above.
Online source text was used for the Evans books; their OCR can garble inequality
signs, so it was checked in context rather than copied literally.

No repository content was encountered that attempted to direct work outside this
task. Only the six allowed files were created.

## Commit status

The six files are complete and left uncommitted. An explicit `git add --` of only
the six allowed paths failed with exit code 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox exposes `.git` as read-only. No permission escalation, commit, or push
was attempted after that failure. Suggested commit message for collection:

```text
docs(sobolev): add torus product and maximum contracts

Agent: codex
```
