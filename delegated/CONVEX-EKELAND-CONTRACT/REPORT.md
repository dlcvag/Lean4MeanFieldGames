# CONVEX-EKELAND-CONTRACT report

Date: 2026-11-10. Agent: codex.

## Scope and result

The first command was `git branch --show-current`; it returned
`work/CONVEX-EKELAND-CONTRACT`. The initial working tree was clean.

Created the three requested notes:

- `vault/AnalysisBase/Convex/Ekeland-Variational-Principle.md`, covering both
  `AnalysisBase.Convex.ekeland_variational_principle` and its public real-valued
  companion `AnalysisBase.Convex.ekeland_variational_principle_real`.
- `vault/AnalysisBase/Convex/Caristi-Fixed-Point.md`, covering
  `AnalysisBase.Convex.caristi_fixed_point`.
- `vault/AnalysisBase/Convex/Almost-Critical-Minimizing-Sequence.md`, covering
  `AnalysisBase.Convex.almost_critical_minimizing_sequence`.

Each note has JSON-valued front matter, the four required authored sections,
`authored_by: ["codex"]`, no `task` field and no generated sections. The extended-real
statement links to `Proper-Function`, the note for `IsProper`, which is the only
project definition used in these signatures. All other statement vocabulary is
from Mathlib.

Created `Challenges/AnalysisBase/Convex/Ekeland.lean` and its JSON configuration.
The challenge copies all four public theorem signatures exactly, in their original
namespace, with `sorry` proofs. It imports only Mathlib and
`AnalysisBase.Spec.Convex.Basic`; the latter imports only Mathlib. The JSON names
all four targets and the production solution module.

No requested result was omitted: all three proposed headline results and the
real-valued companion are proved in the production module. Private proof helpers
are not public targets. No signature needs an unavailable definition. No existing
challenge, specification, interface or production proof was changed, so no
`SPEC_CHANGES.md` entry was needed. Only the six allowed files were created.

## Validation

- `lake build Challenges.AnalysisBase.Convex.Ekeland` passed. This was the only
  Lean build command. It built the required `AnalysisBase.Spec.Convex.Basic`
  dependency and the new challenge; no solution/library-wide build was requested.
  Output contained four expected `sorry` warnings and the existing Mathlib
  module-system compatibility warnings.
- A Python comparison verified all four challenge signatures byte for byte against
  the production declarations, and checked that note metadata covers exactly the
  JSON target list.
- The repository's `project` parser and `book.check_statement` accepted all three
  notes. Checked required fields/sections, bibliography keys, definition links and
  absence of generated sections.
- Converted the three Statement sections with `tools/book.py`, compiled an isolated
  `amsbook` preview using pdfLaTeX, rendered it and inspected the page. The statements
  were readable without clipping or overfull boxes. The isolated preview's link to
  the external `Proper-Function` note was unresolved as expected. Preview files
  stayed under `/private/tmp`.
- A second agent reviewed the note statements against all four Lean signatures;
  no remaining mathematical mismatch was found. This was drafting review, not a
  recorded fidelity audit or human approval.

Did not run `mfg.py check`, `mfg.py refresh`, a bare `lake build`, audit/review/approval
commands, ledger generation or book generation in the repository.

## Sources, differences and remaining uncertainty

The only applicable existing bibliography key is `Ekeland`; all three notes use
it. Ekeland's 1974 and 1979 articles and Caristi's 1976 article have no keys in
`bibliography/`. No keys were invented, and no bibliography files were changed.

Source investigation used the PDF skill. No local literature directory was
available. The following original texts were checked through accessible PDF text:

- [Ekeland and Témam (1999)](https://fenix.ciencias.ulisboa.pt/downloadFile/1688987299219942/Ekeland_Temam_Convex_analysis%281999%29.pdf):
  Theorem 6.1, printed pp. 29–30; Corollary 6.1 and equations (6.11)–(6.17),
  printed p. 30; Definition 5.2 and equation (5.11), printed p. 23.
- [Ekeland (1974), On the Variational Principle](https://www.ceremade.dauphine.fr/~ekeland/Articles/OnTheVariationalPrinciple.pdf):
  Theorem 1.1, printed p. 324; the combined descent estimate in equation (1.18),
  printed p. 326. Corollary 2.3, printed p. 328, also supports the sequence
  consequence.
- [Ekeland (1979), Nonconvex Minimization Problems](https://www.ceremade.dauphine.fr/~ekeland/Articles/NonconvexMinimizationProblems.pdf):
  Theorem 2, printed p. 447, for Caristi, using Theorem 1 bis on printed p. 446.

The Fidelity sections record the substantive comparisons:

- Extended-real Ekeland uses a general complete metric space, specializes the
  book's parameter to distance bound 1, rewrites the epigraph/cone condition as
  strict perturbed minimality, and retains the combined descent inequality from
  the source's proof. Properness plus a real lower bound expresses the book's
  finite-infimum hypothesis. The real-valued companion starts from an arbitrary
  point and asserts no unit distance bound.
- Caristi explicitly requires a nonempty space and a bounded-below real potential,
  with no continuity hypothesis on the self-map.
- The almost-critical sequence is a consequence of the book's pointwise corollary;
  it does not retain its proximity estimate to a prescribed approximate minimizer.
  Lean uses two-sided derivatives along lines with continuous linear derivative
  values. The book's right directional limits give the same condition here by
  using the opposite direction and linearity. Lower semicontinuity remains an
  explicit hypothesis; no continuity of the derivative field is required.

One source issue remains deliberately qualified. The retrieved text of Ekeland
(1979), Theorem 2, does not display a lower-bound hypothesis, although its proof
uses the bounded-below variational principle. PDF screenshot tools did not expose
viewable images and the browser host was unavailable, so this is not a verified
omission in the printed original. The Caristi note records that limitation.
The condition is necessary: on the real line, `T(x) = x + 1` and `φ(x) = -x`
satisfy the decrease inequality and have no fixed point. The Lean theorem includes
the condition and has no such defect.

The proposal's original Caristi locator, Theorem 2.1', printed p. 244, could not be
independently checked: the [AMS article](https://www.ams.org/tran/1976-215-00/S0002-9947-1976-0394329-4/S0002-9947-1976-0394329-4.pdf)
returned HTTP 403. The note distinguishes that proposal-supplied locator from the
accessible 1979 reference. Full visual source-page verification therefore remains
for a later fidelity audit; it does not affect the exact contract transcription.

No vacuous production statement or out-of-scope instruction in the repository
data or external sources was found. The existing note example's `task` and
generated sections were intentionally not copied, as directed by this task.

## Delivery

All six files remain uncommitted on `work/CONVEX-EKELAND-CONTRACT`. The attempted
`git add` failed because the sandbox denied creation of `.git/index.lock`
(`Operation not permitted`); consequently no commit was attempted after staging
failed. Suggested commit message: `docs(convex): add Ekeland notes and challenge`,
with trailer `Agent: codex`. No push or landing was performed.
