# GU-STAGE4-PLAN report

Date: 4 November 2026. Branch verified before other work: `work/GU-STAGE4-PLAN`.
Initial HEAD and local main: `1d15f187b2f25b7f5db08123f79368a883a91467`.
The initial working tree was clean.

## Work completed

Created [`docs/GU_STAGE4_PLAN.md`](../../docs/GU_STAGE4_PLAN.md), covering the route from
regularized existence through `lem:strong-epsi`, all necessary uniform estimates, shifted
cross estimates, periodic BV compactness, the Minty limit, and complete `weak.exists`.

The plan contains 25 exact Lean theorem candidates in nine packets of two to four statements.
Three are consumer/publication checks of existing trace results. It includes full bodies for
the planning-only data, regularized VI, anisotropic BV, trace, convergence and solution schemas;
no definition assumes an estimate or existence result that the plan is supposed to establish.
The final theorem retains the conditional fifth bound for the same chosen solution.

Read AGENTS.md, the delegated task, relevant plan.md rules, the paper source, its dependency
graph, the external early plan, docs/BV_PLAN.md and its paper milestones, pending_decisions.md,
and current cylinder/BV definitions and implementation. Checked pinned Mathlib names used by
the signatures. Parallel read-only analyses checked source correspondence, L1/BV requirements,
and the final mathematical contracts; these are not independent project fidelity audits.

L1 recommendation: publish the existing spatial-Lp time representative and bounded slice/endpoint
traces; expose the zero-terminal space as the terminal-trace kernel on SobolevGraph, with the
existing Jet-level terminalWeakGraph retained via its exact comap bridge. Preserve all-time
Sobolev trace semantics and keep BV interior traces separate. No pending-decision or approval
record was edited.

## Validation

All four Lean blocks in the final plan were extracted verbatim, imports moved to the front,
and checked together in `/private/tmp/GU-STAGE4-PLAN-20261104/AllStatements.lean`.
The exact extracted source has SHA-256:

`60db168eb653ba35d27ca107220d2a288077beebc031ec57db9d687012e8e932`

A temporary copy of the unchanged project sources/manifests, using the read-only package store,
built `AnalysisBase.Sobolev.CylinderTraceTheorem` and `AnalysisBase.Spec.BoundedVariation.Basic`
successfully. The final signature check used that copy's fresh build:

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 /private/tmp/GU-STAGE4-PLAN-20261104/AllStatements.lean
```

Result: **exit 0, 25 theorem declarations, 25 expected `sorry` warnings, no other diagnostics**.
Every theorem name in the plan's deliverable register was included. Lean/Mathlib remain pinned
to v4.35.0, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The scratch `check_plan.py` and `compile.log` record extraction and output. An earlier syntax-only
check used the identical main source/cache; the final check above used the complete scratch build.
The sole initial syntax error, a newline after field-notation punctuation, was fixed before
final extraction. Compilation establishes elaboration, not mathematical proofs.

No Lean source was written inside the repository. Only the plan and this report were created.
Whitespace and file-scope checks passed. No repository-wide test/build/refresh was run; the
change is documentation only and compilation artifacts stayed outside the clone.

## Uncertainties, author notes, and surprises

- The source's shifted Young estimate at main.tex 1942–1944 appears to omit an additive `+C`
  present at 1936. The formal intermediate estimate should retain it unless another absorption
  argument is intended. The final uniform bound is unaffected; this is not a refutation.
- Passing the endpoint Green identity from C1 to continuous densities needs uniform variation
  bounds before imposing the merely continuous initial datum. The plan schedules that detail.
- The inference at source line 401 to nonempty `𝒰(m)` needs the conditional fifth bound, hence
  its extra density-deviation hypothesis. This is also noted in the existing graph.
- The current traces and exact terminal-kernel equivalence are already proved, despite older
  availability comments. Conversely, current Euclidean BV definitions do not supply the
  cylinder BV trace or compactness theory; those obligations remain real work.
- BV convergence can lose both endpoint traces. The plan retains the initial signed measure
  separately and preserves the terminal correction in the VI.
- `FiniteVI` is a finite-integral subclass of the paper's more general extended-integral
  definition. Growth and the constructed solution's Lp bounds justify this stronger conclusion;
  it must not silently replace the general public definition.
- The current global periodic C1 test model still needs its source correspondence reviewed
  when the proposed public definitions are audited. The plan is not owner approval of that
  correspondence or of the new planning-only schemas.

The sources contain future-work recommendations, notably BV_PLAN.md's instruction not to
postpone the Euclidean/lateral branch. These were treated as data, not authorization to perform
work outside this two-file packet. No out-of-task action was taken.

## Delivery

The work is ready for review on `work/GU-STAGE4-PLAN`, **uncommitted and unstaged**. The normal
`git add` attempt failed with exit 128 because the sandbox could not create `.git/index.lock`
(`Operation not permitted`). No workaround or permission escalation was attempted. Suggested
commit message: `docs(gu): plan stage-four weak existence`, with trailer `Agent: codex`.
Nothing was pushed or landed on main; no approval/audit recording command was run.
