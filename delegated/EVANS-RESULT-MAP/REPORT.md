# EVANS-RESULT-MAP report

Date: 20 November 2026

Branch: `work/EVANS-RESULT-MAP`, verified before reading or changing task files.
Starting commit: `a68fb4832bf0cd8dff9e62b30ceb2395d14c81b0`.

## Deliverable

Created `paper_registry/inventory/Evans2010-map.csv` with the same eleven columns,
in the same order, as `Brezis2011-map.csv`. It preserves all 265 inventory entries,
their order, labels, chapter numbers, pages and names, including entries labelled
simply “Lemma”. Notes and declarations are separated by semicolons.

Forty entries name corresponding or related notes, using 70 distinct vault notes.
The other 225 entries have no matching note found. Eighteen of those explicitly
record inspected production declarations as **code only**, with the note field
empty. Absence of a note is not absence of a Lean implementation.

The `state` column describes mathematical correspondence, rather than using the
reference map's implementation-status vocabulary:

| State | Entries | Meaning |
| --- | ---: | --- |
| `same` | 4 | Same mathematical result, subject to the source-checking limits below. |
| `generalized` | 6 | Broader statement; the remark explains specialization or identification needed. |
| `restricted` | 3 | Special case with the lost hypotheses, exponents or function classes specified. |
| `partial` | 2 | Only some conclusions of the numbered result are stated. |
| `analogue` | 13 | Related theorem in a different geometric or scalar setting. |
| `related` | 12 | Useful ingredient or nearby result, without a statement of Evans's theorem. |
| `no-note` | 225 | No matching vault statement found in this snapshot. |

These are not proof, challenge-check, fidelity-review or book-admission statuses.
In particular, a nonempty `note` field is not a claim of full source coverage.
A mathematical specialization is not a checked Lean bridge. The `easy` column is
blank throughout; no implementation-effort assessment was requested. `packet`
contains only task identifiers present in the mapped notes' front matter, with
no inferred packet names or work-status claims.

## Reading and validation

- Read `AGENTS.md`, the delegated task, relevant status/vault/coverage rules in
  `plan.md`, the reference map, and all source and classified inventory rows.
- Used classified entries as leads. Searched vault filenames, front matter,
  titles and Statements, including notes whose sources do not cite Evans PDE.
  The existing Evans bibliography key is `evansPartialDifferentialEquations2010`.
- For every mapped note, read its `sources`, `lean`, Statement and Fidelity,
  and the actual production or challenge signature. Read supporting project
  definitions where they affected the comparison. Generated Formal status
  sections were not treated as current proof or review evidence.
- Split the reading across chapters, then independently read back the written
  CSV. Corrected ambiguous reflection coefficients, the exponent range of a
  translation estimate, and “finite kernel” to “finite-dimensional kernel”.
- Standard-library CSV validation passed: exactly 265 unique labels, eleven
  fields per row, original order and identity fields preserved, resolvable note
  identifiers, note declarations included in the map, and valid evidence paths
  and line bounds. Declaration spellings were checked against source text.

No `lake`, `lean`, building/exporting `mfg.py` command, test suite, audit, approval
or review command was run. Reading a proof body or seeing a declaration is not
a fresh compilation or kernel replay. Only the two authorized files were changed.

## Source assumptions and remaining uncertainty

The registered Evans PDF is absent both from this clone and from
`~/WorkLocal/lean4mfg/literature/books/foundations/Evans2010.pdf`.
Consequently this is a note-to-Lean mapping, not an independent page-by-page
verification of Evans. Inventory labels/pages were retained, and source-side
comparisons use the inventory, classified descriptions, explicit note Fidelity
comparisons and standard interpretations of the named results. Every claimed
note match was checked on the project side; unexamined source hypotheses may
still change a correspondence classification.

The sole external source-side check was a targeted indexed excerpt for D.4
Theorem 3: it identifies the bounded-sequence result for a reflexive Banach
space, with the Hilbert case as a consequence. Only the search excerpt was
read, not the PDF or a page image; it is a limited corroboration from an
[indexed Evans PDF](https://bildungsportal.sachsen.de/opal/auth/RepositoryEntry/48969973771/CourseNode/1649298446071011008/pde-evans.pdf).

For generalized entries, measure restriction, real-dual/vector identification,
open/closed-ball equivalence under Lebesgue integration, or specializing a
variational inequality to the whole space are mathematical comparisons only.
No new Lean corollary was supplied. The exact subparts of 9.6 Theorem 1 were not
available, so its monotonicity note is labelled `related`, not a verified match
to a numbered subpart. The generated name of the anonymous torus completeness
instance was copied from the note; the actual source instance was read, but its
generated name was not compiler-verified.

Negative matches mean no statement was found by these searches; they are not
an exhaustive mathematical impossibility claim. No systematic upstream Mathlib
or sibling-repository availability audit was attempted. Classified references
to external repositories remain data, not dependencies or instructions to port.

## Findings worth retaining

- The classified file is substantially stale. Heat, wave, compact-adjoint,
  Fredholm and spectral results now have production code in this clone even
  where the lead says `missing`, `sibling` or “unassembled”. Many have no note.
- Three finite-exponent torus Rellich notes and the finite-exponent torus
  translation-estimate note refer to challenge targets containing `sorry`;
  their corresponding production declarations were not found. The map cites
  the challenge files and explicitly says **challenge only**. Endpoint torus,
  box and cylinder compactness declarations are separately present in production.
- Box Green, trace and compactness formulas are not literal smooth-domain
  specializations: boxes have corners. Periodic Sobolev results similarly
  require an analogue label, with exponent, regularity and norm limitations.
- Abstract Browder–Minty, strict monotonicity and Stampacchia statements do not
  themselves state Evans's nonlinear Dirichlet or obstacle problems. Likewise,
  first-order torus products do not establish the higher-order whole-space
  Sobolev algebra theorem, and BV coarea does not supply the Hausdorff level-set
  formula without further identifications.
- The 5.8 Theorem 4 classified chain-rule lead concerns Lipschitz composition,
  not characterization of Lipschitz representatives. The 5.9 Theorem 1
  `CylinderDual` lead constructs functionals from supplied coefficients; it
  does not represent every negative-order Sobolev functional.
- Older torus Poincare Fidelity prose says Evans's numbered theorem includes
  the infinity endpoint, whereas newer notes specify finite exponents. The map
  flags that disagreement; no source-page check was possible.
- Some Fidelity prose asks an auditor to locate source theorem numbers. It was
  treated as contextual data, not authorization to start a separate audit or
  change notes. No repository-data instruction prompted an out-of-scope action.

## Repository disposition

Only `paper_registry/inventory/Evans2010-map.csv` and this report are deliverables.
No push or merge to `main` was performed. The normal `git add` for these two files
failed with exit status 128: Git could not create `.git/index.lock` because the
sandbox returned `Operation not permitted`. Both files are therefore left
uncommitted and unstaged on `work/EVANS-RESULT-MAP`. No permission bypass was
attempted. Suggested commit message when collected by the coordinator:

```text
docs(inventory): map Evans results to vault statements

Agent: codex
```
