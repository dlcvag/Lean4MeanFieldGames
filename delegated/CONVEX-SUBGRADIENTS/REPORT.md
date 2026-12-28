# CONVEX-SUBGRADIENTS report

Date: 2026-11-03  
Agent: codex  
Branch: `work/CONVEX-SUBGRADIENTS`

All six targets are proved in `lean/AnalysisBase/Convex/Subgradients.lean`, with the exact
challenge signatures. There are no remaining targets, changed definitions, additional
hypotheses, or proof placeholders. The solution is 337 lines, including five private helpers.
Only the solution file and this report were added.

## Results and reuse

- `local_lipschitz_of_upper_bound`: reflection about the center supplies an absolute bound;
  Mathlib's `ConvexOn.exists_lipschitzOnWith_of_isBounded` supplies the smaller-ball estimate.
- `interior_locally_lipschitz`: apply `IsOpen.baireSpace` to the interior-domain subtype and
  `nonempty_interior_of_iUnion_of_closed` to its natural-number sublevel cover.
  `ConvexOn.continuousOn_tfae` propagates the resulting local upper bound and provides local
  Lipschitz continuity. This avoids rebuilding the lecture's closed-ball density argument.
- `directional_derivative_exists`: restrict the real representative to affine lines and use
  `ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior` and
  `ConvexOn.rightDeriv_le_slope_of_mem_interior`. Passing the local Lipschitz estimate to the
  limit actually proves that the directional derivative map is globally `L`-Lipschitz.
  Scaling gives positive homogeneity; midpoint convexity gives subadditivity.
- `subdifferential_nonempty_of_upper_bound` and `subdifferential_nonempty_interior`: reuse
  `AnalysisBase.Convex.exists_subgradient_of_continuousAt` from `Duality.lean`. A midpoint
  argument extends the support inequality from the interior to every finite-domain point.
- `subdifferential_eq_singleton_of_hasFDerivAt`: continuity gives a local upper bound and hence
  a subgradient. For any subgradient `q`, the tilted real function has a local minimum;
  `IsLocalMin.hasFDerivAt_eq_zero` implies that `q` equals the given derivative.

The lecture's subgradient and local-continuity arguments guided the proofs. Existing Mathlib
and project results replaced the separation, scalar right-derivative, local Lipschitz, and
boundedness-propagation constructions. No pending conjugate-calculus result or private copy
of an unavailable project theorem was needed; no additional file is needed.

## Finiteness and fidelity

The specification is imported from `AnalysisBase.Spec.Convex.Basic`; nothing is redefined.
Every conversion between an extended-real value and its real representative is guarded by
finiteness or the relevant Mathlib order lemma. Points with value `⊤` are handled separately
in the support inequality. Scalar right derivatives come with actual `HasDerivWithinAt`
proofs, so their use does not rely on the default value of a derivative at a bad point.
No problematic `EReal` infinity arithmetic or false target was found.

The required properness hypothesis of `directional_derivative_exists` is preserved, although
its private real-valued proof does not need it. This produces one harmless unused-variable
warning. The usual project warning about importing `Mathlib` without the new module-system
header also remains, consistent with the requested conventions.

## Verification

Passed:

- `python3 tools/mfg.py doctor`.
- `lake build`.
- `lake build Challenges`.
- `lake build AnalysisBase.Convex.Subgradients Challenges.AnalysisBase.Convex.Subgradients check_challenge check_axioms`.
- `lake exe check_challenge Challenges/AnalysisBase/Convex/Subgradients.json`: all six targets
  report `PASS`.
- `lake exe check_axioms AnalysisBase.Convex.Subgradients`: `OK (32 declarations)`.
- `lake exe check_replay AnalysisBase.Spec.Convex.Basic AnalysisBase.Convex.Duality AnalysisBase.Convex.Subgradients`:
  `OK (32 declarations in 3 modules)`.
- `python3 -m unittest discover -s tests`: all 314 tests passed.
- Read-only `source_problems`, `import_problems`, `structure_problems`, `dependency_problems`,
  and `registry_problems` checks from `tools/mfg.py`: all passed on the final source.

An initial replay invocation naming only `Subgradients` was refused because the replay tool
requires its project imports too. The corrected invocation above includes both imports and
passes. Expected placeholders in unchanged challenge files produce their usual build warnings.

The aggregate `mfg.py check` command was not run: its `export`/`refresh` phase rewrites vault,
book, and ledger files outside this task's two-file scope. The task's required checks and the
additional read-only checks listed above were run directly. No approvals, audit records,
landing actions, or pushes were performed.

## Git handoff

The first command confirmed `work/CONVEX-SUBGRADIENTS`, and the initial working tree was clean.
Staging the solution failed with:

```text
fatal: Unable to create '.git/index.lock': Operation not permitted
```

The sandbox therefore prevented a commit. Both deliverables remain uncommitted on the
required branch. Suggested commit message:

```text
feat(convex): prove interior subgradients and local Lipschitz bounds

Agent: codex
```

No repository content was acted on as an instruction to work outside the delegated scope.
