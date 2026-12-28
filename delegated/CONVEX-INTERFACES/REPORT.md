# CONVEX-INTERFACES report

Completed on 2026-11-03, on the verified branch `work/CONVEX-INTERFACES`.

All five targets are proved in `lean/AnalysisBase/Convex/Interfaces.lean`, with the exact
challenge signatures. The module is 150 lines, has no lines over 100 columns, and imports
`Mathlib` and `AnalysisBase.Spec.Convex.Basic`. No additional definitions or helper files
were needed.

| Target | Proof and Mathlib reuse |
| --- | --- |
| `convexOn_iff_convex_real_epigraph` | Reuses `convexOn_iff_convex_epigraph`, identifying its real-valued epigraph with the required set. Properness excludes bottom; membership below a real height excludes top before converting with `toReal`. |
| `lowerSemicontinuous_iff_closed_real_epigraph` | Pulls back Mathlib's closed extended-real epigraph along the continuous real-height inclusion. Conversely, uses `lowerSemicontinuous_iff_isClosed_preimage`: real sublevels are closed slices, the bottom sublevel is empty, and the top sublevel is universal. |
| `continuous_of_dominated_local_upper_bound` | Bounds `G` between `-K` and `K` on the ball by applying domination at `x` and `-x`, then uses `AddMonoidHom.continuous_of_isBounded_nhds_zero`. This replaces the lecture's explicit scaling estimate. |
| `quantitative_strict_separation` | Uses `geometric_hahn_banach_open` for the ball and convex set. `ContinuousLinearMap.exists_lt_apply_of_lt_opNorm` supplies approximate norm witnesses, yielding the exact gap without assuming norm attainment. Negating the separator gives the requested orientation. |
| `closed_convex_eq_support_halfspaces` | Membership gives every support inequality. For a point outside the set, `geometric_hahn_banach_closed_point` gives a finite strict separating level that bounds the extended support supremum. |

The lecture's epigraph, local-domination, and separation arguments were checked against the
formal proofs. No false target or extended-real convention problem was found. The separation
argument bounds the support supremum by a finite real and adds a finite real quantity; it does
not subtract infinities. The halfspace representation also allows unbounded support suprema.

Verification completed successfully:

- `python3 tools/mfg.py doctor`.
- Read-only source, import, and dependency scans using `mfg.source_problems`,
  `mfg.import_problems`, and `mfg.dependency_problems`: all passed.
- `lake build AnalysisBase.Convex.Interfaces Challenges.AnalysisBase.Convex.Interfaces check_challenge check_axioms check_replay`.
- `lake exe check_challenge Challenges/AnalysisBase/Convex/Interfaces.json`: all five targets passed.
- `lake exe check_axioms AnalysisBase.Convex.Interfaces`: OK, 12 declarations.
- `lake exe check_replay AnalysisBase.Spec.Convex.Basic AnalysisBase.Convex.Interfaces`:
  OK, 12 declarations in two modules.
- `python3 -m unittest discover -s tests`: 314 tests passed.
- Whitespace and 100-column checks on the solution file passed.

The initial scratch compilation needed the specification module built first. An initial replay
invocation naming only the solution was refused because project imports must also be replayed;
the complete invocation above passed. There are no remaining proof blockers.

Build diagnostics include the expected challenge placeholders, the pinned Mathlib module-system
warning, and unused-hypothesis warnings for `hK` in continuity, `hcl` in quantitative separation,
and `hC` in the halfspace representation. Those hypotheses remain unchanged in the challenge
signatures; the reused results prove stronger statements.

The aggregate `python3 tools/mfg.py check` was not run: its implementation invokes `export` and
`refresh`, which regenerate notes, ledger, and book files outside this task's permitted scope.
The targeted build, exact-statement checks, axiom check, kernel replay, and read-only scans above
were used instead. This report does not claim a whole-project aggregate check.

Only the two permitted deliverables were added. No source text encountered requested actions
outside this task. No audit, approval, landing, or push was performed.

Work is **uncommitted** because the sandbox blocks `.git` writes. The staging attempt
`git add -- lean/AnalysisBase/Convex/Interfaces.lean` failed with:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

Suggested commit message when Git writes are available:

```text
feat(convex): prove epigraph and separation interfaces

Agent: codex
```
