# CONVEX-CONJUGATE report

Date: 2026-11-03
Branch: `work/CONVEX-CONJUGATE`
Agent: codex

## Result

Completed all nine targets in `lean/AnalysisBase/Convex/Conjugate.lean`, with the exact
challenge statements:

- `zero_mem_subdifferential_iff`
- `subdifferential_monotone`
- `conjugate_ne_bot`
- `fenchel_young`
- `fenchel_equality`
- `conjugate_convex`
- `conjugate_lowerSemicontinuous`
- `conjugate_antitone`
- `affine_minorant_iff_conjugate_le`

The module imports `Mathlib` and `AnalysisBase.Spec.Convex.Basic`. It introduces no new
definitions and does not import challenges. All targets are proved without placeholders,
additional axioms, or metaprogramming. No target or specification was changed. No target
remains open, and no counterexample was found.

## Proofs and conventions

The subgradient results follow the supporting inequalities. Properness supplies a finite
lower bound for each conjugate value, excluding bottom. Fenchel equality uses the affine
minorant criterion and proves that equality forces the primal value to be finite.

Convexity is proved by bounding every term in the defining supremum. Infinite primal
values contribute bottom; finite values are converted to reals only after proving their
finiteness. The bound also proves convexity of the finite domain. Lower semicontinuity
uses Mathlib's `lowerSemicontinuous_iSup`, `EReal.lowerSemicontinuous_add`, and continuous
evaluation on both the strong and weak duals. Order reversal and the affine-minorant
criterion use Mathlib's extended-real subtraction inequalities with their side conditions.

Read the project plan, convex-duality plan, specification, challenge, corresponding vault
notes, and the lecture's proofs of optimality, monotonicity, conjugate structure, and Fenchel
equality. Searched the pinned Mathlib API and inspected the prior `Khat_convex` and `Khat_lsc`
proofs in StationaryMFG. The present proofs use extended-real suprema and allow an empty
conjugate domain, without the prior code's paper-specific boundedness assumptions.

## Validation

All of the following passed:

```text
python3 tools/mfg.py doctor
lake build AnalysisBase.Convex.Conjugate Challenges.AnalysisBase.Convex.Conjugate \
  check_challenge check_axioms check_replay
lake exe check_challenge Challenges/AnalysisBase/Convex/Conjugate.json
lake exe check_axioms AnalysisBase.Convex.Conjugate
lake exe check_replay AnalysisBase.Spec.Convex.Basic AnalysisBase.Convex.Conjugate
```

The challenge checker reported PASS for all nine targets. The axiom checker reported OK
for 16 declarations; kernel replay reported OK for 16 declarations in the two modules.
The read-only source, import, structure, dependency, and registry checks from `tools/mfg.py`
reported zero problems.

Build warnings concern the repository's existing import style, intentional placeholders
in the challenge, and unused properness hypotheses retained in the exact target signatures.
The production module has no proof placeholders. Full `mfg.py check` was not run because
it refreshes notes, the ledger, and book output outside this task's allowed files. No tooling
was changed, so the Python tooling test suite was not run.

## Scope and delivery

Only the two authorized files were created. No review, approval, task, ledger, or book
records were changed. No repository or source content was followed as an instruction
to act outside this task. Nothing was pushed or landed on `main`.

Commit status: **uncommitted**. Staging the two files failed because the sandbox refused
creation of `.git/index.lock` with `Operation not permitted`. No commit was made. The
intended commit is `feat(convex): prove conjugate and subdifferential calculus`, with trailer
`Agent: codex`.
