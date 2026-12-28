# SPEC-SOBOLEV-BV report

Date: 3 November 2026. The first command confirmed branch `work/SPEC-SOBOLEV-BV`.
The initial working tree was clean. Only packet-listed source, note and report files changed.

## Definitions and implementation

- **D1:** `Spec/Domains/Torus.lean` now contains normalized `torusMeasure`, periodicity,
  coordinate differentiation, the cell/quotient/section prerequisites, `SmoothPeriodic`
  and its descended value and derivatives, and `HasWeakDeriv`. Names and definitions
  are preserved. Periodic convolution uses these canonical definitions through its
  existing internal abbreviations.
- **D2:** `Spec/Sobolev/Torus.lean` contains `Ambient`, `weakGradientGraph`, `W1p`,
  `value` and `gradient`. Native `Lp` classes and the maximum product norm are unchanged.
- **D3:** `Spec/Sobolev/Cylinder.lean` contains the measure and `CylinderLp`, the C1
  test structure and evaluation/derivative/face maps, both weak-derivative relations,
  `Jet`, `weakGraph`, `SobolevGraph`, and the three coordinate projections.
  The existing finite-measure instance and test boundedness/measurability facts moved
  with them because the continuous graph functionals need these facts to elaborate.
- **D4:** `Spec/BoundedVariation/Basic.lean` implements the plan's Euclidean candidates:
  C1 scalar/vector tests with compact support inside the domain, isotropic variation,
  `MemBV`, and `HasBVGradient`. The latter explicitly requires finite vector variation,
  zero variation outside the domain, and integrability of all derivative pairings.

Both graph definitions use anonymous local continuous linear functionals. Their named
pairing/residual APIs remain production internals, so the public definition closure does
not make these construction tools additional reviewed definitions. The cylinder's local
and production direction selectors use the same `Option.casesOn` expression, avoiding
an unstable compiler-generated matcher. Existing graph proofs check their equality with
the named kernel construction by definitional equality.

`Interface/Domains.lean` re-exports proved torus prerequisites; `Interface/Sobolev.lean`
re-exports the torus and cylinder graph APIs and instances. The import graph is acyclic.
There are no challenge changes. A read-only review checked all 160 existing theorem
signatures in the changed production files against the original tree and found them
preserved. The stationary section from `torusMomentum` through the end of
`TorusWeakDerivative.lean` is byte-for-byte unchanged.

## What remains internal or deferred

Named test pairings and residuals, cutoff/bump/smoothing constructions, embeddings and
analytic theorem proofs remain in production modules. The unchanged trace,
representative and terminal-space constructions remain outside `Spec/` under L1;
L2 anisotropic BV and L3 box applications were not introduced. Importing a production
interface is not an approval of every internal declaration that it transitively contains.

## Behaviour and source checks

`BoundedVariation/Examples.lean` proves zero variation and BV membership for zero,
`HasBVGradient` for zero with the zero vector measure, zero variation of constants,
BV membership of every constant on bounded sets, and specifically the nonzero constant
one on the open unit ball. The integration-by-parts helpers are private and serve these
examples. Existing `Torus.ofSmooth` and `CylinderGreen.c1SobolevGraph`, with their proved
weak-derivative identities, supply the torus/cylinder non-vacuity evidence.

All ten requested definition notes were written; none was omitted. They are authored by
Codex and contain Statement, Why it matters, Behaviour and Fidelity. The local Brezis
2011 copy was checked at printed pp.263–264 (PDF pp.278–279); the periodic/cylinder
adaptations and maximum norm are explicitly distinguished from its Euclidean definition.
Evans–Gariepy's revised 2015 definition was checked at printed p.194 (PDF p.210), with
its open-set convention on p.193, representation theorem on pp.194–195, and derivative
notation on p.196. The obsolete 1992 p.166 citation is not used as a 2015 page number.

The notes state measure normalization, test regularity, genuine integrability versus the
total integral's default zero, representative conventions, exponent endpoints, and the
zero-measure cylinder for nonpositive T. BV openness remains an application hypothesis,
matching the supplied candidates, rather than a predicate conjunct. The revised book's
full derivative `[Du]` is distinguished from its absolutely continuous density `Du`.

The current coherence exporter counts generated structure constructors, projections,
recursors and certain helper declarations as definition dependencies. Those are indexed
under their parent test-structure notes, with their mechanical role explained; they are
not additional mathematical definitions or theorem targets.

## Verification

- `python3 tools/mfg.py doctor`: passed.
- `lake build`: passed, 9105 jobs, including every existing production module.
- `lake build Challenges`: passed, 9090 jobs; only existing challenge/style warnings.
- Source, import-layer, structure, dependency and registry checks: passed.
- All ten note Statements pass the book-format check; `git diff --check` passes.
- `python3 tools/mfg.py check` in the isolated validation copy: **passed** (exit 0).
  Kernel replay checked 1306 declarations in 55 modules; the axiom gate checked all
  1306 declarations. Both book PDFs built. Coherence reported 140 notes, 0 problems.
- `python3 tools/mfg.py coherence` in the isolated copy: **passed**, 140 notes,
  0 problems after the tool-generated ledger refresh.
- `python3 tools/mfg.py coherence` in the working clone: exit 1, **only**
  `docs/ledger.csv is out of date`. That generated file is outside the allowed packet;
  it was not modified. The definition content has no remaining coherence failures.

The full `python3 tools/mfg.py check` runs in the isolated copy
`/private/tmp/spec-sobolev-bv-validation`, since it automatically rewrites all generated
note sections, the review queue, book output and `docs/ledger.csv`. Those writes would
exceed this packet in the working clone. The isolated copy contains the same final Lean
sources and definition-note content. Read-only `python3 tools/mfg.py coherence` also ran
in the working clone. Byte equality of every changed Lean file and the authored portion
of every new note was checked against the validation copy. Only the ten allowed notes'
tool-generated Formal status and dependency sections were copied back. No ledger or
review record was edited by hand.

Logs: `/private/tmp/spec-sobolev-bv-lake-build-final.log`,
`/private/tmp/spec-sobolev-bv-challenges.log`, `/private/tmp/spec-sobolev-bv-check-final.log`,
`/private/tmp/spec-sobolev-bv-coherence-final.log` and
`/private/tmp/spec-sobolev-bv-coherence-isolated.log`.

## Review priorities and limits

Review the C1 cylinder face-test convention, the finite-global versus local BV distinction,
and the zero-extension convention for the derivative measure first. BV representation,
uniqueness and equality of measure variation with the variational supremum remain later
theorem obligations. No source equivalence beyond the documented adaptations is claimed.
D1–D4 select the definitions; these authored notes still await independent audit and owner
review. No approvals were recorded. No out-of-task instruction was followed from source
material; historical recommendations in planning documents were treated as context only.

No push was performed. The sandbox rejected `git add` with exit 128:
`Unable to create .../.git/index.lock: Operation not permitted`.
All 24 changed files remain uncommitted on `work/SPEC-SOBOLEV-BV`, with no changes
outside the packet. A caller with access to the clone's `.git` can use the project's
`commit-worker SPEC-SOBOLEV-BV` workflow. Suggested commit message:

```text
feat(sobolev): expose torus cylinder and BV specifications

Agent: codex
```
