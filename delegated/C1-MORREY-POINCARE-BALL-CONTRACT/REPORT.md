# C1-MORREY-POINCARE-BALL-CONTRACT report

Date: 2026-11-10
Branch verified before other repository work: `work/C1-MORREY-POINCARE-BALL-CONTRACT`.

## Delivered

Added the three requested theorem notes:

- `vault/AnalysisBase/Sobolev/Ball-Average-Potential-Estimate-C1.md`
- `vault/AnalysisBase/Sobolev/Morrey-Inequality-C1.md`
- `vault/AnalysisBase/Sobolev/Ball-Poincare-C1.md`

Each note has the required JSON-valued front matter, `authored_by: ["codex"]`,
the four handwritten sections, exact declaration and challenge names, and existing
bibliography keys. There is no task field or generated section. The three signatures
use only Mathlib definitions, so no project-definition links are required in the
Statements; related result notes are linked in the explanatory sections.

Added `Challenges/AnalysisBase/Sobolev/MorreyC1.lean` and `MorreyC1.json`. The challenge
imports only Mathlib and declares these targets in `AnalysisBase.Sobolev`, with
signatures copied verbatim from production and one `sorry` proof per target:

- `ball_average_potential_estimate_c1`
- `morrey_inequality_c1`
- `ball_poincare_c1`

The configuration lists all three full names and the solution module
`AnalysisBase.Sobolev.MorreyC1`. All three proposed results are proved in that module;
none was omitted. No proof, definition, existing challenge, or file outside the
six-file allowlist was changed. These are new challenges, so no existing contract
was altered and no `docs/SPEC_CHANGES.md` entry was needed.

## Verification

- `lake build Challenges.AnalysisBase.Sobolev.MorreyC1` passed. The warnings were
  the three intentional challenge `sorry` declarations and Mathlib's suggestion
  to use the module system. The challenge follows the requested existing style.
- A source comparison confirmed that all three challenge signatures are byte-for-byte
  equal to production. The proposal also matches those signatures.
- The repository's note parser and Statement checker accepted all three notes.
  Required fields, sections, bibliography keys, note links, configuration, the
  Mathlib-only import, and Lean line lengths were checked.
- The repository's book converter rendered all three Statements to LaTeX. They
  compiled with the existing book preamble in pdfLaTeX draft mode, with no
  overfull/underfull boxes, missing characters, or reference warnings. Temporary
  compilation files were outside the repository and removed. No PDF was generated
  or visually reviewed for the notes.
- `git diff --check` passed; the new files were also checked directly for whitespace.
- No production library build, broad challenge build, `mfg.py check`, `mfg.py refresh`,
  audit, approval, landing, or push was run. Formal elaborated challenge/solution
  comparison and the complete gates remain for landing, as required by the packet.

## Fidelity findings and source verification

Both bibliography keys already exist: `evansPartialDifferentialEquations2010` and
`evansgariepy2015`. The registered source PDFs were available in the main project's
`literature/books/foundations/` directory, and their SHA-256 hashes matched the
registry. The relevant pages were inspected visually using the PDF skill.

- Ball potential: Evans §5.6.2, Theorem 4 proof, Step 1, (21), printed p. 281;
  Evans–Gariepy §4.5.2, Lemma 4.1, p. 164. The latter requires specialization to
  exponent one and the ball center, followed by normalization by ball volume.
  Lean only requires regularity near the closed ball, whereas Evans's proof
  works under the theorem's global regularity assumption.
- Morrey: Evans §5.6.2, Theorem 4, p. 280, with the uniform estimate (23) on
  p. 282 and homogeneous oscillation estimate on p. 283. The printed theorem
  includes the endpoint infinity, which the proposal's source description did
  not make clear; Lean excludes that endpoint. Evans–Gariepy §4.5.3, Theorem 4.10,
  p. 167 is a related local Sobolev oscillation/representative theorem, not the
  global pair of bounds, including the uniform bound, stated here.
- Poincaré: Evans §5.8.1, Theorem 2, p. 291 permits Sobolev functions and the
  endpoint infinity. Lean restricts to finite exponents and regularity near
  the closed ball. Evans–Gariepy Theorem 4.9, p. 165 has the stronger
  Sobolev-conjugate exponent on the left for exponents below the dimension;
  the relevant same-exponent estimate is Step 1, (star), p. 166.

All Statements include dimension zero. In Morrey this also permits exponents
between zero and one, with Hölder exponent one. Morrey uses extended norms and a
pointwise extended supremum without finiteness assumptions. Its infinite bounds
are intentional; finite regularity bounds need the corresponding finite norms.
The ball hypotheses ensure genuine differentiability and integrability, including
the potential kernel. No false or unintentionally vacuous statement was found.

Poincaré's signature fixes the exponent before choosing its constant. The note
therefore states dependence on both dimension and exponent, although the proof
chooses a dimension-only constant and the Lean docstring calls it dimensional.
This quantifier distinction, the totalized potential kernel at its center, and
the equivalence of derivative operator norm and Euclidean gradient norm are
recorded explicitly in the notes.

## Scope and remaining uncertainty

A source-location search encountered historical instructions in
`delegated/C1-MORREY-POINCARE-BALL/TASK.md:9` to state and prove the results. Those
instructions belong to the earlier proof packet. They were treated as data and
were not followed; only the source paths were used. This was also reported to
the user during the task.

No unresolved source-page or statement-scope question remains. This work supplies
the public contracts and records the fidelity differences; it does not record a
formal fidelity approval or rerun the production proof checks.

## Commit status

The requested staging attempt failed with:

```text
fatal: Unable to create '.git/index.lock': Operation not permitted
```

The sandbox blocks writes to `.git`. All six files are left uncommitted on
`work/C1-MORREY-POINCARE-BALL-CONTRACT`; nothing was pushed. Suggested commit message:

```text
docs(sobolev): add C1 Morrey and ball Poincare contracts

Agent: codex
```
