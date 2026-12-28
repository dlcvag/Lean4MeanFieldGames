# LP-VITALI-CONTRACT report

Date: 2026-11-10

## Completed

Confirmed `git branch --show-current` returned `work/LP-VITALI-CONTRACT` before
reading the task or changing files. The initial working tree was clean.

Added all three requested notes:

- `vault/AnalysisBase/Lp/Egorov-Theorem.md` for
  `AnalysisBase.Lp.egorov_theorem`.
- `vault/AnalysisBase/Lp/Tendsto-In-Measure-Subsequence-AE.md` for
  `AnalysisBase.Lp.tendstoInMeasure_subsequence_ae`.
- `vault/AnalysisBase/Lp/Vitali-Convergence-Theorem.md` for
  `AnalysisBase.Lp.vitali_convergence_theorem`.

Each note has JSON-valued front matter, `authored_by: ["codex"]`, the four
requested sections, existing bibliography keys, and no task field or generated
section. All three proposed results are proved in the solution module; none
was omitted. Their signatures contain only Mathlib definitions, so there were
no project-definition links to add and no unavailable definition dependencies.

Added `Challenges/AnalysisBase/Lp/Vitali.lean` and its `.json` configuration.
The challenge imports only Mathlib, copies all three names, namespaces and
signatures exactly, and uses `sorry` only for the three target proofs. The
configuration names the existing solution module and all three targets.
This is a new challenge; no existing challenge or specification was changed.

## Verification

- `lake build Challenges.AnalysisBase.Lp.Vitali` passed. Its warnings were the
  expected three target `sorry` warnings and a Mathlib module-system advisory.
  This was the only Lean build command run.
- A read-only comparison confirmed literal equality of all three theorem
  signatures with the production file and agreement with the JSON target list.
- The project's `parse_note_text`, `check_statement`, and `statement_to_latex`
  helpers accepted all three notes. Front matter, sections, bibliography keys,
  author attribution, and absence of generated sections were checked.
- Independent read-only consultation checked the mathematical wording against
  the pinned Mathlib definitions, including the small-set formulation of
  `UnifIntegrable`, arbitrary-set outer measures, and the endpoint example.
- Only the six allowed paths were changed. No proof, proposal, bibliography,
  specification log, ledger, book output, or review record was edited.

No full library build, `mfg.py check`, `mfg.py refresh`, approval, audit-recording,
landing, or push command was run. The landing gates still need to perform the
elaborated challenge comparison and the normal project checks. Statement
conversion was checked without generating or compiling the book.

## Source corrections and fidelity findings

The proposal and production docstrings contain citation mistakes, corrected in
the new notes and left untouched in their original files:

- Evans–Gariepy, revised edition: Egorov is Theorem **1.16, printed p. 23**,
  not Theorem 1.13, p. 20. Theorem 1.13 concerns continuous extension.
- Bogachev, Vol. I: Egorov is Theorem **2.2.1, printed p. 110**, not p. 112.
- Bogachev's Theorem **2.2.3 is on printed p. 111** and Theorem **2.2.5(i)
  on printed p. 112**, with its proof continuing on p. 113, rather than the
  proposal's pp. 113–114.

The notes also disclose these mathematical differences:

- Egorov explicitly assumes strong measurability of the limit, an unused
  hypothesis absent from the Brezis and Bogachev formulations. Lean uses an
  exceptional measure bound `≤ ε`; the sources use `< ε`. With every positive
  tolerance quantified, the two bounds are equivalent. The different target
  spaces, source measurability conventions, and everywhere-defined real-valued
  representatives are described in Fidelity.
- The subsequence result is a conjunction of two implications, not an
  equivalence involving the existence of just one convergent subsequence.
  Brezis Exercise 4.14(1), p. 122, supports only the ae-to-measure direction.
  Bogachev's separate Cauchy-in-measure assertion, Theorem 2.2.5(ii), is not a
  target of this task or part of the proved declaration.
- Bogachev Theorem 4.5.4, p. 268, is an `L1` characterization that also obtains
  integrability of the limit. His uniform integrability includes a global
  bound as well as small-set control. Brezis Exercise 4.14(4), p. 122, assumes
  almost everywhere convergence and derives limit membership and convergence
  in `Lp`. The proved Lean theorem instead assumes the limit already belongs
  to `Lp`, uses convergence in measure, covers all finite `p ≥ 1`, and gives
  an equivalence with Mathlib's small-set predicate `UnifIntegrable`. The note
  spells out that predicate without adding a separate global bound.
- The Vitali note explains why `p = ∞` is excluded: on `[0,1]`, the constant
  sequence equal to one converges in `L∞` but fails the small-set `L∞` norm
  condition. No vacuity or false theorem was found.

All cited bibliography keys already exist. Brezis and Evans–Gariepy references
were checked in the primary PDFs in the main checkout's
`literature/books/foundations/`, including visual inspection of the printed
pages. Bogachev was checked against the
[extracted primary book text](https://dokumen.pub/measure-theory-volume-i-1nbsped-3540345132-9783540345138.html),
including printed-page headers; no local rendered Bogachev PDF was available.
These comparisons document the notes, not a recorded independent fidelity
audit. No out-of-task instructions were encountered in the source material.

## Git delivery

The work is complete and remains uncommitted on `work/LP-VITALI-CONTRACT`.
Staging the six allowed files failed because the sandbox blocks `.git` writes:
`fatal: Unable to create .../.git/index.lock: Operation not permitted`.
No commit could be created and nothing has been pushed.

Suggested commit message: `docs(lp): add Vitali convergence contracts`, with
trailer `Agent: codex`.
