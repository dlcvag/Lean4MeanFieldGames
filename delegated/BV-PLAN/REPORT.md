# BV-PLAN report

Date: 3 November 2026. Agent: Codex.
Branch verified first: `work/BV-PLAN`.
Baseline: `9e496eb98f9b44cf4ef76965d85c127a58fd153e`.

## Delivered

[`docs/BV_PLAN.md`](../../docs/BV_PLAN.md) contains:

- Exact proposed Euclidean and hybrid-cylinder BV definitions, native vector/signed
  measure and Radon–Nikodym reuse, and 15 behaviour checks for definition review.
- Thirteen complete Lean theorem signatures, including lower semicontinuity, strict smooth
  approximation, compactness, time traces and Green formula, whole-space local slicing,
  cylinder derivative reconstruction, and generic/anisotropic maximum rules.
- Nine work batches of three to five results, mapped to the specific GU and GR milestones.
- A slicing recommendation, with measurable representatives, reconstruction, compactness,
  common maximum coefficients and lateral boundary work explicitly retained.
- Source qualifications about boundary convergence, spatial absolute continuity, strict
  approximation and the difference between book slicing and cylinder disintegration.

Evans–Gariepy's relevant scanned pages were rendered and visually read. Both paper TeX
sources, dependency graphs, coverage priorities, current cylinder files and pinned Mathlib
APIs were inspected. Peer read-only checks found no required mathematical signature
corrections; this is not a recorded fidelity audit or owner approval.

## Validation

The exact two Lean blocks were extracted from the final plan into `/private/tmp/bv-plan-root/`.
Both used only `import Mathlib`, with `autoImplicit false`, against Lean v4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`:

| Command from the repository directory | Result |
|---|---|
| `lake env lean /private/tmp/bv-plan-root/BVPlan.lean` | Exit 0; seven expected `sorry` warnings. |
| `lake env lean /private/tmp/bv-plan-root/CylinderPlan.lean` | Exit 0; six expected `sorry` warnings. |

All 13 target signatures compiled, with no other warnings/errors and no admitted definitions.
The plan records code hashes and reproduction instructions. All Lean code lines are at most
100 columns. Compilation with `sorry` is an elaboration check, not proof verification.
No library/challenge proof, full build, new test, approval record or generated artifact was
created. Final scope and whitespace checks cover both delivered Markdown files.

## Remaining decisions

The proposed definitions require the owner's approval through the normal project process;
none was requested or recorded during this planning task. The recommended next batch is
B0's finite derivative interface, followed by the sectional bridge and time traces. The full
multidimensional maximum contract and GR lateral theory remain explicit later obligations.
The GR terminal-trace inference needs an additional argument; no paper theorem is declared
false and no refutation record was created.

## Scope and Git state

Only `docs/BV_PLAN.md` and this report were added. All experiments and rendered pages stayed
outside the repository; shared Mathlib and toolchain files were unchanged. No inspected
source requested action outside this delegated task.

The work is **uncommitted**: the active sandbox exposes `.git` as read-only, and `TASK.md`
also specifies leaving work uncommitted in that sandbox. No staging, commit, landing or push
was attempted. The branch remains `work/BV-PLAN`.
