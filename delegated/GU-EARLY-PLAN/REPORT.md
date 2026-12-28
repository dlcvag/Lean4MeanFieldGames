# GU-EARLY-PLAN report

Date: 3 November 2026. Agent: Codex.

## Completed

The first command was `git branch --show-current`; it returned `work/GU-EARLY-PLAN`.
The initial working tree was clean. Read `AGENTS.md`, the task packet, the relevant project
rules, torus/cylinder model documents, work-order graph, and the paper sources.

Created `docs/GU_EARLY_PLAN.md` with:

- A source inventory with exact paper labels/lines and searched Mathlib/project declaration names.
- Twenty-two proposed theorem signatures, readable meanings, and dependency explanations.
- A complete proposed `prop:regularized-solutions` statement, plus the preceding operator milestone.
  The conclusion includes integrability, bounded dual elements, monotonicity, coercivity,
  hemicontinuity, and the strong VI. These properties are not assumed as hypotheses.
- Eight deliverable packets of two to four results, assigned to existing book chapters.
- Neutral source/model observations and the publication-interface work needed before challenges.

No persistent definition, Lean proof, challenge, review record, generated output, bibliography
entry, or task outside this packet was created. The proposed statements use existing definitions
and explicit local `let` expressions. No out-of-task agent instruction was found in the examined
source material; historical references to integration/promotion were treated as background data.

## Verification

All compilation took place in scratch files outside the repository. The common temporary project
was `/private/tmp/GU-EARLY-PLAN-20261103`, with copied project sources/configuration and a link to
the existing read-only package store. Its dependency build passed:

```bash
lake build AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Monotone.VariationalInequality AnalysisBase.Lp.Nemytskii
```

Extracted the exact nine Lean code blocks from the delivered plan, moved imports to the front,
and compiled all 22 statements together. From the temporary project's directory:

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 /private/tmp/GU-EARLY-PLAN-20261103/AllStatements.lean
```

Result: exit 0, exactly 22 expected `declaration uses sorry` warnings, no errors.
The extracted file contains 22 theorem declarations, 22 terminal `sorry` terms, and no proposed
definitions. Its SHA-256 is
`7e1a181029e14188eb1d8e72be24e43fe1e2e5d29365c32cd7536b89631dc3a6`.
All Lean lines in the plan are at most 100 columns.

Pin: Lean v4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`;
Mathlib v4.35.0, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The plan records hashes of both paper files. No source/toolchain pin was changed.

Parallel agents reviewed the cylinder inventory, composition/growth, monotone support, and the
paper correspondence; a final internal review checked task coverage and the 22 statements.
This is not a recorded independent cross-family fidelity audit. Compilation with `sorry`
establishes elaboration only, not mathematical truth or a proof of any proposed result.

No repository-wide build or unit suite was run for these Markdown-only changes. Scope and
whitespace were checked separately, including the untracked output files.

## Uncertainties and surprises

The early infrastructure is further along than the graph and older model comments suggest.
Cylinder finiteness, separability, traces, the exact terminal kernel, completeness, reflexivity,
and Poincaré are already implemented. Scalar Carathéodory composition and Nemytskii continuity
also exist. The plan avoids scheduling those again.

The source's joint Lebesgue measurability requires an explicit conversion to measurable
parameter sections, including density zero. The plan provides a compiled recovery statement
using relative Lebesgue measure on nonnegative density; Mathlib has no default volume instance
on `ℝ≥0`. Gradient measurability is derived from actual derivative evidence, rather than
assumed silently.

The terminal datum uses the existing globally C¹ periodic Euclidean lift convention. Its
equivalence with an intrinsic torus smoothness definition is not claimed. The owner should
review this convention and the completed-product interpretation when approving fidelity.

The paper's affine coercivity quotient and the project's quotient have different origins;
coordinates centred at `(0,uT)` make this application agree exactly. The power-map proposals
retain `1 < γ < 2`, including the value at zero. Coercivity constants can depend on fixed ε.

These signatures have not been proved. The operator lower bound, representative/a.e. handling,
relative-measure section recovery, and public Spec/Interface promotion remain real future work.
No additional BV assumptions or the paper's alternative A/B lower-bound hypotheses were added.

## Files and commit

Only `docs/GU_EARLY_PLAN.md` and this report are task outputs.
The requested staging attempt
`git add -- docs/GU_EARLY_PLAN.md delegated/GU-EARLY-PLAN/REPORT.md` failed with exit 128:
`Unable to create .../.git/index.lock: Operation not permitted`.
The sandbox blocks `.git` writes, so both files remain uncommitted on `work/GU-EARLY-PLAN`.
No permission escalation or write outside the allowlist was attempted.
No push or merge to `main` is authorized or performed.

Suggested commit when collected outside this sandbox:
`docs(gu): plan BV-free regularized solutions`, with trailer `Agent: codex`.
