# GT-CLASSIFY report

Date: 20 November 2026. Agent: codex.

The branch check returned `work/GT-CLASSIFY`. The checkout was initially clean at
`8428c6145c1ecfe73d40269a4d83228c938a00ea`. This task changes only
`paper_registry/inventory/GilbargTrudinger2001-classified.csv` and this report.

## Method and interpretation

The classification uses the ten columns of `Evans2010-classified.csv`. Each input
label retains its original order, book chapter, printed-page field and key marker.
The garbled `name` is replaced by a short identification. The original inventory
is unchanged and remains the source for the OCR fragments. Blank pages and the
literal `Result c.n` labels are preserved: no theorem kind or page was invented.

The `where` field distinguishes identification from formal coverage. An
`OCR-supported` identification follows the supplied words. `memory-assisted` or
`memory-only` explicitly marks use of remembered mathematics or neighboring
results to recover information missing from those words. External OCR checks are
also disclosed. `unverified` means the full statement was not checked against the
book's page images. The 24 unread Result rows remain tentative regardless of how
recognizable their likely subject is.

`mathlib`, `tauceti` and `library` mean that a source declaration was found for the
identified result; they do not certify an exact match to an unread book statement.
`partly-*` means that only a restricted version, component or closely related
result was found, with the gap stated in `where`. `missing` means no full match
was located by the documented searches, not a proof that none exists. A named
prerequisite beside a missing result is not counted as that result. Confidence
is an identification/matching judgment, not a proof or review status.

The project chapter is a folder from `book/structure.toml`. `used_by` contains
registered slugs only. These are prospective uses inferred from registry notes
and dependency analyses, not assertions that a paper cites that GT number. A
blank means no specific use was identified. In particular, the advanced
quasilinear and fully nonlinear results were not assigned indiscriminately to
first-order or monotonicity papers.

## Sources read

Searched and read relevant declarations in `lean/`, matching notes in `vault/`,
and the actual pinned upstream trees:

- Mathlib: `074063781836922cb02701cd12943c9f51731afa`.
- TauCeti: `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`.

Both checked-out hashes agree with `lake-manifest.json`. Searches covered harmonic
functions and potentials, classical and weak maximum principles, Banach/Hilbert
space results, Schauder estimates and solvability, Sobolev approximation and
embeddings, weak/strong elliptic regularity, nonlinear fixed points, planar
quasiconformal methods, gradient estimates, mean-curvature equations, and fully
nonlinear/Monge-Ampere theory. Positive evidence gives full declaration names and
repository-relative file:line locations. Signatures, rather than module titles,
were used to distinguish general results from special cases. No sibling or vendor
repository was treated as an available dependency.

The supplied inventory and registry record were the primary book metadata. The
[Springer contents](https://link.springer.com/book/10.1007/978-3-642-61798-0)
corroborated chapter subjects and page ranges. A few short label checks used an
[online transcription of the book](https://djvu.online/file/jxRRleAzbYjsl);
these are marked external-OCR-corroborated, and do not verify the scan or its
hypotheses. Three further family checks used primary research discussions:
[Pucci and Serrin](https://pucci.sites.dmi.unipg.it/lavori/grado.pdf), after their
Theorem 11.2, for GT 10.9; [Serrin](https://ems.press/content/serial-article-files/31569?nt=1),
p. 390, for GT 10.10; and the [capillarity paper](https://msp.org/pjm/2009/243-2/pjm-v243-n2-p02-s.pdf),
Section 5, for GT 13.8. The CSV identifies these corroborations without promoting
them to full statement verification.

## Limits and observations

No `lake`, `lean`, build/export command, project test suite, approval, review,
audit, landing or push was run. This is a source-level classification. It does
not establish a fresh successful build, challenge equivalence, allowed-axiom
check, or mathematical fidelity review. Any claimed equivalence requiring a new
Lean conversion remains unproved here.

The pinned TauCeti tree contains much more harmonic, Sobolev and interior PDE
material than older inventories suggest. Conversely, its constant-coefficient
interior Schauder theorem does not provide GT's variable-coefficient or boundary
theory, and its linear gradient regularity does not supply the nonlinear results.
The local Schauder and Schaefer fixed-point declarations are present, while a
general parameter-dependent Leray-Schauder homotopy theorem was not located.

The main residual uncertainty is the identification of sparse fragments and
unread rows, particularly the fine distinctions between successive nonlinear
estimates. Low-confidence family descriptions are deliberately retained rather
than supplying unstated constants, structural hypotheses or dimensions. The full
book pages are needed before drafting challenge signatures from this table.

Repository text suggesting work beyond the packet was treated as data. In
particular, `paper_registry/analysis/GomesPimentelSanchezMorgado2015-graph.md:433`
suggests axiomatizing a PDE interface, and a note in
`paper_registry/GomesUcer2026.toml` says to formalize against a supplied hash.
Neither instruction was followed. No bibliography keys or source inventory rows
were edited.

## Results and validation

All **312 input rows** are represented exactly once. The status distribution is:

| Status | Rows |
|---|---:|
| mathlib | 6 |
| tauceti | 9 |
| library | 8 |
| partly-mathlib | 4 |
| partly-tauceti | 89 |
| partly-library | 18 |
| missing | 178 |

Thus 23 rows have a full mathematical-coverage match to the identified result,
111 have only partial coverage, and 178 have no full match located. These are
classification counts, not proved/challenge-checked/reviewed GT counts. Equivalent
representations can still require a Lean bridge, as explicitly noted for Hilbert
adjoints and transported ball statements.

Confidence labels are high for 9 rows, medium for 183 and low for 120. Nine
identifications are based on the supplied OCR words; the remaining 303 explicitly
carry `unverified`. All 24 unread Result rows have a `Tentative:` name and an
unverified flag. They are 2.1, 4.11, 5.8, 6.1, 6.8, 7.1, 7.4, 7.6, 7.8, 7.11,
7.18, 7.21, 7.23, 8.5, 8.13, 8.15, 8.16, 8.21, 8.25, 9.2, 9.8, 9.14, 17.5
and 17.27. Twenty-seven rows name prospective paper users.

The input has defects beyond the 24 blank statements: 7.10 and 8.1 appear to
contain displaced commentary, and the supplied page for 8.1 is 217. Those values
are preserved and flagged rather than silently repaired. The unknown kinds and
pages of the Result rows cannot be recovered reliably from their neighbors.

Read-only data checks passed for the exact Evans header, 312 unique labels in
original order, preservation of all four identity columns, required nonempty
classification fields, allowed statuses, chapter-folder membership, registered
paper slugs, and uncertainty flags. All 156 distinct cited file:line locations
exist. A textual declaration/namespace check matched all 150 distinct cited Lean
declaration locations, including root-namespace declarations supplied by TauCeti.
This was a source-text check, not Lean elaboration. Full-status chapter 2–6
matches also received an independent second signature review; chapter 7–9
headline matches and fixed-point results were spot-checked in the final pass.

Corrections during review included the weak-derivative approximation label 7.4,
the constrained variational results 11.10–11.11, a stronger Morrey-growth source
for 12.2, and the bounded-slope interpretation of 12.6. The scalar iteration
lemma is recorded only as a prerequisite for the uncertain coupled result 13.5.
The one-dimensional local Dirichlet theorem concerns `-u″ + u = f`, and is not
reported as a general Poisson or Schauder solvability theorem.

## Handoff

The CSV uses LF line endings; normalizing the writer's initial CRLF output removed
Git whitespace warnings without changing parsed fields. Only the two allowed
files appear in `git status`.

Staging was attempted with `git add --` naming only those files. Git returned
exit 128: `Unable to create .../.git/index.lock: Operation not permitted`.
The sandbox therefore blocked the requested commit. Both files are complete but
**uncommitted and unstaged** on `work/GT-CLASSIFY`; no push was attempted.
Suggested commit message: `docs(inventory): classify Gilbarg-Trudinger results`,
with trailer `Agent: codex`.
