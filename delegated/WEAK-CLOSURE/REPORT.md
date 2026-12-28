# WEAK-CLOSURE report

Date: 2026-11-03. Branch verified before work: `work/WEAK-CLOSURE`.

All three targets in `Challenges/AnalysisBase/FunctionalAnalysis/WeakClosure.lean` are now
proved with their exact signatures in `lean/AnalysisBase/FunctionalAnalysis/WeakClosure.lean`:

- `exists_tendsto_convexHull_tail_of_weakly_tendsto`
- `exists_tendsto_convexHull_initial_of_weakly_tendsto`
- `le_liminf_of_weakly_tendsto_of_convexOn`

## Changes

The existing Mazur proofs already matched their challenges and were retained. The tail proof
uses Mathlib's `WeakBilin.tendsto_iff_forall_eval_tendsto` and
`Convex.toWeakSpace_closure`, choosing norm approximants within `1 / (n + 1)` from each tail.
The initial-segment proof chooses nearest points in compact finite convex hulls, then uses
the tail approximants to prove convergence. Neither argument needs completeness.

The lower-semicontinuity proof previously accepted only real-valued functions and no longer
matched the extended-real challenge. It now accepts `φ : E → EReal`, excludes `⊥` with the
specified hypothesis, and assumes convexity of the real values on the effective domain.
For each real threshold `c`, the proof identifies `{v | φ v ≤ c}` with the sublevel of
`φ.toReal` inside `{v | φ v < ⊤}`. Mathlib's `EReal.toReal_le_toReal`, `EReal.coe_toReal`, and
`ConvexOn.convex_le` supply convexity. Lower semicontinuity supplies closedness, after which
the existing Hahn–Banach separation and liminf argument applies directly.

The proof covers `φ x = ⊤`, an empty effective domain, and either infinite value of the
liminf. No finiteness, properness, or completeness assumption was added. Only Mathlib is
imported, and the challenge was not changed. No targets remain unfinished.

## Validation

All of the following passed on the final Lean source:

- `python3 tools/mfg.py doctor`
- `lake build AnalysisBase.FunctionalAnalysis.WeakClosure Challenges.AnalysisBase.FunctionalAnalysis.WeakClosure check_challenge check_axioms check_replay`
- `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/WeakClosure.json`
  — all three targets PASS.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.WeakClosure`
  — OK, 3 declarations.
- `lake exe check_replay AnalysisBase.FunctionalAnalysis.WeakClosure`
  — OK, 3 declarations in 1 module.
- Read-only source, import, and dependency scans from `tools/mfg.py`
  — zero problems; all Lean source lines are within 100 columns.
- `git diff --check`
- Parallel read-only mathematical review of the initial-segment proof and extended-real edge cases.

The build emitted the existing Mathlib module-system warning and expected warnings for
challenge proof placeholders. The production module contains no proof placeholders or
prohibited declarations.

The full `mfg.py check` workflow was not run because it refreshes notes, the ledger, and book
outputs outside this task's two-file allowance. The required targeted checks and additional
kernel replay passed. No approval or audit records were created.

Only the permitted Lean file and this report were changed. Nothing was pushed.

The changes remain uncommitted: `git add` failed because the sandbox could not create
`.git/index.lock` (`Operation not permitted`). No attempt was made to bypass that restriction.
Suggested commit message: `fix(functional-analysis): prove extended-real weak lower semicontinuity`,
with trailer `Agent: codex`.
