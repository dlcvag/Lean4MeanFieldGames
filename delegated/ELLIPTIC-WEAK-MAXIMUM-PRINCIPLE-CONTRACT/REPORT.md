# ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE-CONTRACT report

Date: 2026-11-10. Author: codex.

The first command confirmed branch
`work/ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE-CONTRACT`. The initial working tree was clean.

## Completed

Added all three requested theorem notes:

- `vault/PDEBase/Elliptic/Elliptic-Weak-Maximum-Principle.md`, for
  `PDEBase.Elliptic.weak_maximum_principle`.
- `vault/PDEBase/Elliptic/Elliptic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order.md`, for
  `PDEBase.Elliptic.weak_maximum_principle_nonneg_zeroth_order`.
- `vault/PDEBase/Elliptic/Elliptic-Classical-Dirichlet-Uniqueness.md`, for
  `PDEBase.Elliptic.classical_dirichlet_uniqueness`.

Each note has JSON-valued front matter, `authored_by: ["codex"]`, the four requested sections,
and no task field or generated section. Statements retain every production hypothesis,
including the coefficient continuity and boundedness assumptions. All functions are globally
defined, with regularity required only on the specified sets. Both maximum/minimum implications
and their witness and supremum/infimum conclusions are included.

Added `Challenges/PDEBase/Elliptic/WeakMaximumPrinciple.lean` and its `.json` configuration.
All three signatures were copied byte-for-byte from the production declarations, in the same
namespace. The challenge imports only Mathlib and has exactly three target proofs, each
`sorry`. The configuration names all three targets and solution module
`PDEBase.Elliptic.WeakMaximumPrinciple`.

No proposed result was omitted: all three are proved in the module. No signature needs a
project definition outside the permitted layers; in fact, the signatures use only Mathlib
definitions. Consequently no definition-note links are required in their Statements. Private
proof helpers are not additional public targets. This is a new challenge, not an alteration
of an existing contract or any Spec/Interface definition.

## Validation

- `lake build Challenges.PDEBase.Elliptic.WeakMaximumPrinciple` passed. Warnings were the
  three expected `sorry` declarations and Mathlib's module-system suggestion. This was the
  only Lean build run.
- Independently checked exact signature equality, the target list, Mathlib-only imports,
  three `sorry` proofs, and the challenge's 100-column line limit.
- The repository's note parser and Statement validator accepted all three notes. Checked
  required front matter, section order, bibliography keys, declaration/module references,
  existing wiki-link targets, and absence of generated sections.
- Converted all three Statements with the repository's LaTeX converter, compiled a temporary
  sample using the book's `amsbook` preamble, and visually inspected the rendered statement
  pages. The final sample compiles without warnings or overfull boxes. Temporary rendering
  files were kept outside the repository.
- A second agent checked the prose against the signatures as author QA, not a formal audit.
- Confirmed that only the six allowed paths are changed and that production Lean is unchanged.
  No library-wide build, `mfg.py check`, refresh, ledger update, approval, audit record, landing,
  or push was performed.

## Source findings and limitations

The existing bibliography keys used are `evansPartialDifferentialEquations2010` and `GilTru`.
The proposal's `gilbargEllipticPartialDifferential2001` key does not exist; `GilTru` already
identifies the correct 2001 book, so no bibliography change or new key was needed. The proposal
also contains obsolete vault paths; the notes use the task's current `PDEBase/Elliptic` paths.

Evans, second edition, §6.4.1: Theorem 1 is stated on printed pp. 344–345, with its proof
continuing through p. 346. Theorem 2 is on pp. 346–347. Uniqueness is a consequence of Theorem 2
and the boundary estimate in remark (13), p. 347; it is not a separately numbered corollary.
The local Evans chapter PDF is a 2008 draft with different pagination, so published page
numbers were checked against a [transcription of the 2010 text](https://studylib.net/doc/27159147/partial-differential-equations--lawrence-c.-evans---z-lib...)
separately (document ID 27159147; title, copyright and ISBN identify the second edition).

Gilbarg–Trudinger was inspected on printed pp. 31–33: Theorem 3.1 is on p. 32; Corollary 3.2
and Theorem 3.3 are on p. 33. The notes explain the opposite operator sign, the corresponding
sign change for the zeroth-order coefficient, and the different convention for the negative
part. They also record the source's dimension/connectedness conventions and weaker coefficient
conditions. Theorem 3.3 includes comparison as well as uniqueness; the public Lean target
records only uniqueness.

The nonnegative-zeroth-order conclusions give bounds using boundary positive/negative parts;
they do not assert that the original function attains its extremum on the boundary. The
production docstring's description as "boundary attainment" should be read with this
qualification. The notes state the exact inequalities and witnesses.

The proofs discard coefficient continuity and the bounds on the principal and zeroth-order
coefficients, while using the drift bound. These unused hypotheses remain in every applicable
Statement and are disclosed in Fidelity. Their eventual source-hypothesis classification is
for the independent fidelity audit; this packet does not weaken the signatures or certify
an audit pass. Evans's proof uses a bounded drift, so the notes do not claim that his treatment
has no boundedness assumptions.

No apparent vacuity was found: an identity principal matrix, zero drift and reaction, and zero
solutions on a unit ball satisfy the hypotheses. Openness and twice continuous
differentiability justify the derivative expressions. Positive dimension and nonempty bounded
openness ensure a nonempty boundary; compactness and continuity justify the real extrema.
This is mathematical inspection, not an additional Lean witness proof.

No repository data was encountered that attempted to instruct work outside this task.
Independent fidelity review and landing gates remain for the normal project workflow.

## Commit

The commit could not be made: `git add` for exactly the six permitted paths failed with
`Unable to create .../.git/index.lock: Operation not permitted`. The sandbox makes `.git`
read-only. All six files are left uncommitted on the verified work branch; nothing was pushed.

Suggested commit message for the authorized collector:

```text
docs(elliptic): add weak maximum principle contracts

Agent: codex
```
