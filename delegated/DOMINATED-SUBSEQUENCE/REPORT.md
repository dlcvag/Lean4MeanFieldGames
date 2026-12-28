# DOMINATED-SUBSEQUENCE report

Date: 2026-11-03
Agent: codex
Branch: `work/DOMINATED-SUBSEQUENCE` (verified before reading the task)

## Result

Proved the sole target, `AnalysisBase.Lp.exists_subseq_ae_tendsto_dominated`, with the exact
challenge signature in `lean/AnalysisBase/Lp/DominatedSubsequence.lean`. No targets remain.
The proof includes `p = ∞` and arbitrary measures, without additional hypotheses.

Select a strictly increasing subsequence whose errors from the limit have `Lᵖ` norms bounded
by `2⁻ᵏ`. Mathlib's `summable_norm_of_tsum_eLpNorm_ne_top` makes the absolute errors summable
almost everywhere, which gives convergence to the specified limit. Their pointwise sum belongs
to `Lᵖ`; adding `|f₀|` gives the common dominating function.

The private sum helper adapts the existing helper in
`lean/AnalysisBase/Domains/PeriodicConvolution.lean`, using Mathlib's `Lp.coeFn_tsum` to transfer
the sum in `Lp` to representatives. The solution imports only Mathlib. It has no proof gaps,
new axioms, metaprogramming, or challenge imports. A read-only second-agent review found no
material mathematical or style concerns; this is not a recorded fidelity audit.

## Validation

All of the following passed:

- `python3 tools/mfg.py doctor`
- The existing `mfg.source_problems` and `mfg.import_problems` scans, called read-only.
- `lake build AnalysisBase.Lp.DominatedSubsequence
  Challenges.AnalysisBase.Lp.DominatedSubsequence check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Lp/DominatedSubsequence.json`
  — `PASS AnalysisBase.Lp.exists_subseq_ae_tendsto_dominated`.
- `lake exe check_axioms AnalysisBase.Lp.DominatedSubsequence`
  — `check_axioms: OK (3 declarations)`.
- `lake build check_replay`, followed by
  `lake exe check_replay AnalysisBase.Lp.DominatedSubsequence`
  — `check_replay: OK (3 declarations in 1 modules)`.
- `git diff --check` and the 100-column source check.

The build emits Mathlib's module-system advisory and the expected placeholder warning from
the unchanged challenge. The solution has no such placeholder.

The full `mfg.py check` was not run because it refreshes generated notes and other files outside
the allowed task paths. The task-specific checks and kernel replay above passed.

## Scope and handoff

Only the two permitted files were added: the solution and this report. No challenge, specification,
review record, task record, dependency, or shared Mathlib file was changed. No repository data
encountered attempted to direct work outside this task.

Work is left uncommitted because this sandbox makes `.git` read-only. The staging attempt failed
with `Unable to create '.git/index.lock': Operation not permitted`. Nothing was pushed.
Suggested commit subject: `feat(lp): prove dominated subsequence theorem`, with trailer
`Agent: codex`.
