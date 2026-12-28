# EKELAND-TEMAM-REMAINING-PLAN report

Date: 20 November 2026. Agent: codex.

## Work completed

Verified the branch first: `work/EKELAND-TEMAM-REMAINING-PLAN`. The working tree was
initially clean. Read `AGENTS.md`, this task's `TASK.md`, and the relevant rules in
`plan.md`, particularly §14's settings and dependency/interface policy.

Created `docs/ET_REMAINING_PLAN.md`, covering every current inventory row marked
`missing`. The task description says 67, but the actual classified CSV contains
**98 missing rows out of 161**. Their chapter distribution is I: 3, III: 11, IV: 17,
V: 32, VI: 13, VII: 22. I did not discard rows to fit the obsolete count or edit the
inventory. The plan groups all 98 into **28 packets of two to six statements** in
dependency order, with book labels/pages, statements in words, settings, named
prerequisites, gaps, difficulty reasons and MFG relevance.

The plan distinguishes source-present results, partial implementations and new
assemblies. It includes a reusable asset catalog with full declaration names and
source paths for project, Mathlib and TauCeti results. No Lean signatures were
proposed. Proposed theorem formulations and proof routes are expressly not compiled.

Only the two authorized Markdown files were written. No push, merge, landing,
approval, review, audit, refutation, ledger change, bibliography change, toolchain
change or dependency mutation was performed.

## Evidence checked by reading

- Classified inventory and `paper_registry/EkelandTemam1999.toml`; the CSV's hash is
  recorded in the plan for reproducibility.
- Project source at `ce5134bd7c71a6b990eeb3b2a5ed4f7f77a2d7f9`, especially convex
  conjugacy, Ekeland complements, perturbation/Lagrangian duality, cone constraints,
  minimax, saddle points, Uzawa and projected gradient, plus relevant Lp, Sobolev,
  BV, functional-analysis and monotone-operator modules.
- Pinned Mathlib `074063781836922cb02701cd12943c9f51731afa` and TauCeti
  `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`. Read-only Git checks confirmed both
  installed source HEADs agree with `lake-manifest.json`.
- Mathlib separation/cones, Sion, weak dual/bidual, projections, distributions,
  differentiation and integral tools; TauCeti convex analysis, zero-boundary and
  higher-order Sobolev spaces, traces, smoothing, local compactness, elliptic and
  parabolic PDE declarations. Searches were followed by reading relevant signatures
  and their hypotheses; absence claims are explicitly limited to those searches.
- Relevant MFG registry files. Only IV.1.2 and IV.5.1 among the 98 rows have a nonempty
  `used_by` cell, both naming `GomesRicciardi2026`. All other claimed relevance is
  labeled shared-analysis inference or book-only. Specific registry support includes
  `GomesUcer2026`'s p-Laplacian/VI regularization and BV tests, and
  `AlmadehBakaryanGomesUcer2026`'s BV traces/Gauss–Green and boundary convergence.
- Focused searches of `docs/SPEC_CHANGES.md` for the algorithm and minimax issues;
  no matching ET label/step-size explanation was located. This is not an audit of
  all historical records.

Three read-only research agents examined Chapters IV, V and VII in parallel. Follow-up
reviews checked the abstract packets and the IV/VII mappings. Corrections from those
reviews included distinguishing a nonempty base set from feasibility at perturbation
zero, allowing +∞ in the one-sided minimax theorem, and making the elliptic zero-gap
conclusions explicit. I also corrected the ranking-paper trace reference to Theorem
3.5 and Definition 3.6 after reading the registry directly. A final review distinguished
scalar Lp Radon–Riesz from the general uniformly convex theorem, adding the latter
for vector L² and Hilbert-product applications.
The Chapter V review also kept the source's boundary partition undefined until the
scan is recovered, added the available finite-exponent weak extraction results, and
made the mixed-growth value integrability obligation explicit.

## Assumptions and unresolved questions

The registered ET scan is absent: there is no local
`literature/books/foundations/EkelandTemam1999.pdf`. Book labels and brief statements
therefore come from the supplied inventory, checked against available Lean source
where possible, not from a new reading of the printed pages. The plan requires the
source's standing hypotheses to be recovered before future challenge authoring.

In particular:

- VI.2.4's inventory says coercivity of a supremum envelope. The existing declaration
  assumes a bounded primal set or a fixed coercive slice, which is stronger. The
  plan preserves that discrepancy rather than calling the inventory result proved.
- III.6.1 needs the exact bidual relaxation and boundedness/recovery hypotheses.
  Weak-* compactness alone does not imply subsequential convergence in general.
- IV.3.2 depends on whether the source's H² is a full derivative-jet space, a Fourier
  space or a Laplacian-based space. Available inclusion results do not erase the
  required equivalence between these models.
- IV.3.4's half-line endpoint assertions need all source hypotheses; the available
  decay theorem assumes first-derivative Lp control. IV.4.1 needs the exact functional
  and pairing before a total-variation conjugate can be stated responsibly.
- VII.1.2 is ambiguous between the lemma's multiplier-set assumptions and the
  proposition's convergence claim. The source algorithm theorem is quadratic with
  linear coupling and proves primal convergence, not the inventory's broad general
  primal-dual convergence statement.
- `ProjectedGradient.lean` reports a missing strict upper step-size bound in the
  book and includes that bound in its theorem. `Uzawa.lean` reports two further
  formula corrections. These are source-reported issues, not independently verified
  page comparisons or Lean refutations by this task.
- TauCeti interfaces, finite-vector Lp dual representation, global W¹,¹/BV normal
  traces, higher-order boundary identifications and concrete PDE adjoints must still
  be assembled as specified. Typeclass synthesis, elaboration, actual compatibility
  of proposed bridges and compiled axiom/challenge status remain untested.

No result was promoted from “source present” to “compiles,” “challenge checked,” or
“reviewed.” Difficulty estimates are planning judgments after reuse, not time promises.

## Surprises

The coverage map is substantially behind source additions: all three missing Chapter I
rows now have direct exports, much of Chapters III/VI is implemented in source, IV.1.2
has a general integral-conjugate theorem, and several VII algorithm steps already have
abstract implementations. Re-proving these would waste work.

TauCeti has considerable bounded-domain and higher-order Sobolev infrastructure,
including all-order zero extension and variational parabolic existence. It would be
incorrect to list all nonperiodic Sobolev or parabolic foundations as missing. Conversely,
these APIs do not supply nonlinear minimal-surface regularity, Stokes pressure recovery,
elastic contact, exact constraint-preserving density or the desired full PDE duality
applications automatically.

## Validation and instruction handling

Read-only Python/standard-library checks confirmed:

- Exactly 98 expected labels appear in the packet tables, each once, with no missing,
  unexpected or duplicate labels.
- All 28 packet counts match their tables and every packet has two to six statements.
- All 160 qualified declaration references found by the lexical check have a matching
  declaration terminal name in the searched source trees. This supplements signature
  reading; it is not Lean namespace resolution or compilation.

No `lake`, `lean`, `mfg.py` command or test suite was run. The build slot was not used.
Final file-scope and whitespace checks are recorded with the commit outcome below.

One registry metadata note for the ranking MFG paper says “Formalize against main.tex.”
That is an instruction about another task; I treated it solely as source metadata,
did not follow it, and told the user. No other out-of-task action was taken from source
comments or repository data.

## Commit outcome

**Both deliverables are uncommitted.** Staging exactly the two authorized paths failed
with exit code 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox prevents writing `.git`, so no commit could be created. No push was made.
The branch remains `work/EKELAND-TEMAM-REMAINING-PLAN`. Final file-scope checks show
only `docs/ET_REMAINING_PLAN.md` and this report as new files; both pass the explicit
whitespace/conflict-marker check. `git diff --check` also passes, although the explicit
text check is the one that covers these untracked files.

Suggested commit message when a permitted process commits the completed packet:

```text
docs(convex): plan remaining Ekeland-Temam results

Agent: codex
```
