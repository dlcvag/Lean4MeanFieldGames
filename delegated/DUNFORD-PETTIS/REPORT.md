# DUNFORD-PETTIS report

Date: 2026-11-03
Branch: `work/DUNFORD-PETTIS` (verified before reading task files)
Agent: codex

## Result

Both targets are proved in `lean/AnalysisBase/Lp/DunfordPettis.lean`, with the exact challenge
signatures:

- `AnalysisBase.Lp.exists_subseq_weakL1_tendsto`
- `AnalysisBase.Lp.tendsto_integral_abs_sub_of_weakL1_of_ae`

There are no remaining targets, placeholders, extra assumptions, or changes to the challenges.
Only the allowed solution file and this report were added.

## Proofs

Sequential Dunford–Pettis: uniform integrability controls large-value tails, while tightness
controls mass outside a set of finite measure. Cutting off these two tails gives uniform `L¹`
approximation by bounded sequences in `L²`. Mathlib's Hölder operator maps these approximations
into `L¹`. The project's general reflexive-space subsequence theorem, a diagonal extraction,
and completeness of `L¹` produce the desired weak limit. The proof requires no separability
assumption on the measure space.

Weak plus almost-everywhere convergence: subtract the limit, use the project's sigma-finite
`L¹` dual representation, and apply Baire's theorem to the weak-star compact dual unit ball.
This gives an open neighborhood where late evaluations are uniformly small. Patch a test in
that neighborhood with the sign of the sequence where its absolute value exceeds a positive
integrable weight times a small constant. Dominated convergence keeps the patched tests in
the neighborhood eventually; their evaluations bound the `L¹` norm with an arbitrarily small
error. This proves the exact target directly, without a new converse Dunford–Pettis theorem.

All auxiliary declarations are private. The only production imports beyond Mathlib are
`AnalysisBase.FunctionalAnalysis.ReflexiveGeneral` and `AnalysisBase.Lp.DualitySigmaFinite`.
The file is below the 1,000-line guideline. Independent internal review checked the exact
statements, integrability of products, and absence of hidden finite-measure assumptions.
No approval or audit records were created. No out-of-task instructions were encountered.

## Validation

Passed:

- `python3 tools/mfg.py doctor`
- `lake build AnalysisBase.Lp.DunfordPettis Challenges.AnalysisBase.Lp.DunfordPettis check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Lp/DunfordPettis.json`: both targets PASS.
- `lake exe check_axioms AnalysisBase.Lp.DunfordPettis`: OK, 113 declarations.
- `lake exe check_replay` on the solution and all seven project dependencies: OK,
  113 declarations in eight modules.
- Read-only `mfg.source_problems` and `mfg.import_problems`: zero problems.
- `git diff --check` and final allowed-file/line-length checks.

The build reports the existing Mathlib module-system compatibility warning; the unchanged
challenge also has its intentional target-placeholder warnings. The solution has no proof
or style warnings. Validation was scoped to this task; the repository-wide publishing/export
workflow was not run.

## Git

Work is left uncommitted. `git add lean/AnalysisBase/Lp/DunfordPettis.lean` failed with:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox prevents writing `.git`. Nothing was pushed or landed on `main`.
Suggested commit message: `feat(lp): prove sequential Dunford-Pettis and strong L1 convergence`,
with trailer `Agent: codex`.
