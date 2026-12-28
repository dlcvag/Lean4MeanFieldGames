# BV-VARIATION-ALGEBRA-CONTRACT report

Date: 2026-11-10. Agent: codex.

The initial branch check returned `work/BV-VARIATION-ALGEBRA-CONTRACT`, and the initial
working tree was clean.

## Delivered

Created four theorem notes, each describing its existing proved declaration:

| Note | Declaration in `AnalysisBase.BoundedVariation` |
| --- | --- |
| `Variation-Seminorm.md` | `variation_seminorm` |
| `BV-Linear-Space.md` | `bv_linear_space` |
| `Variation-Monotone-Domain.md` | `variation_monotone_domain` |
| `Variation-Translation-Invariance.md` | `variation_translation_invariance` |

All notes are in `vault/AnalysisBase/BoundedVariation/`. Each has the required JSON-valued
front matter, `authored_by: ["codex"]`, the four requested sections, and a Statement link
to `[[Bounded-Variation]]`, which documents every project definition in these signatures.
No task field or generated section was added.

Created `Challenges/AnalysisBase/BoundedVariation/VariationAlgebra.lean` and its `.json`.
The challenge copies all four production signatures exactly, in their original namespace,
with `sorry` proofs. It imports only Mathlib and
`AnalysisBase.Spec.BoundedVariation.Basic`. The configuration lists all four fully qualified
targets and the solution module `AnalysisBase.BoundedVariation.VariationAlgebra`.

No proposed result was omitted: all four are proved, and every definition required by
their signatures is available from `Spec/`. Internal helper lemmas received no separate
notes or targets. No production proof, definition, existing challenge, ledger, review
record, or bibliography entry was changed.

## Source and fidelity

The canonical bibliography contains `evansgariepy2015`; all four notes use that key.
The source is Evans–Gariepy, revised edition (2015), Definition 5.1(i), printed p. 194,
with the open-set convention on p. 193. These results are elementary consequences of the
definition, not separately numbered theorems on those pages. Theorem 5.1 is a different
result, the structure theorem for locally BV functions.

No local literature copy was available. A read-only source check inspected the book's
[online text mirror](https://dokumen.pub/measure-theory-and-fine-properties-of-functions-revised-1482242389-9781482242386.html),
confirming the definition, open-set convention, page references, and explicit convention
of retaining representatives rather than identifying functions equal almost everywhere.
No PDF layout or pagination was independently inspected; the existing definition note and
proposal give the same printed-page references.

The main fidelity concern is `variation_translation_invariance`: it assumes neither
integrability nor measurability of the function. Its conclusion is valid for the formal
variational supremum, whose nonintegrable pairings have Lean's default value zero. The
note states this convention in its Statement, not only its Fidelity section. For locally
integrable functions the pairings are integrable and give classical variation. A later
fidelity review should assess whether the unrestricted formulation is the intended public
contract; this packet preserves the proved signature without adding a hypothesis.

Other distinctions are documented in the notes:

- The seminorm result is extended-valued, allows infinite variation, and uses
  $0\cdot\infty=0$. It asserts subadditivity and absolute homogeneity, not a bundled
  finite-valued seminorm.
- BV linearity asserts closure under addition and scalar multiplication, not a norm,
  completeness theorem, or vector-space instance.
- Domain monotonicity retains both openness hypotheses and integrability on the larger
  domain even though the proof does not use those hypotheses.
- Translation retains openness, and reflection specifically means $x\mapsto-x$.
- All four statements allow dimension zero and empty domains. Their hypotheses are
  satisfiable; no false statement or vacuous antecedent was found. The unrestricted
  translation statement's totalized integrals are the substantive interpretation concern.

## Validation

Ran exactly one Lean build command:

```text
lake build Challenges.AnalysisBase.BoundedVariation.VariationAlgebra
```

It completed successfully with exit status 0. Lake also built the required
`AnalysisBase.Spec.BoundedVariation.Basic` dependency. Warnings were the expected four
challenge `sorry` warnings and the existing Mathlib module-system import warning for the
Spec dependency and new challenge. No production solution build, whole-library build,
`mfg.py check`, `mfg.py refresh`, or simultaneous Lean build was run.

A standard-library Python check passed for exact textual equality of all four signatures
against the production module, theorem/configuration correspondence, permitted imports,
Lean line lengths, JSON-valued note metadata, required sections, existing wiki-link
targets, the bibliography key, and permitted-file scope. A separate read-only editorial
review found no material mismatch between the notes and Lean; its minor wording correction
was applied. This was not a recorded fidelity audit or approval. Full landing gates and
book generation remain for the normal integration workflow.

## Scope and Git status

Only the seven allowed files were created. No repository content encountered asked for
action outside the delegated task. No push was made.

Staging all seven files with `git add -- ...` failed with exit status 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox blocks writes to `.git`. All seven files remain uncommitted on
`work/BV-VARIATION-ALGEBRA-CONTRACT`; no commit was made. The intended commit message is
`feat(bv): add variation algebra public contracts`, with trailer `Agent: codex`.
