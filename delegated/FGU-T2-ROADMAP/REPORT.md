# FGU-T2-ROADMAP report

Date: 4 November 2026. Branch verified before reading the task:
`work/FGU-T2-ROADMAP`. Initial HEAD:
`5887814fee3788ee80c8ec3642dadd2691b4154e`; initial worktree clean.

## Delivered

Created [docs/FGU_T2_ROADMAP.md](../../docs/FGU_T2_ROADMAP.md), covering:

- The revised T2 contract after `FGU-AUDIT-FIX`, and the exact T1 corollary through
  `PilotReprove.power_to_congestion_zero`, including the full limiting-flux condition.
- A staged proof through the restricted congestion domain, the actual continuous-dual
  operator and its integral coercivity, measurable HJB corrections, transport,
  uniform estimates and a fixed-test weak-limit argument.
- Explicit intermediate Lean signatures and definitions, with planning admissions,
  plus capstone assembly and a dimension-zero statement.
- Reuse of current torus Sobolev, density, Poincaré, monotone-VI, reflexivity and convex
  tools; committed but unlanded GU adapter overlap and its restrictions.
- Per-stage port/reprove choices and estimates totaling 9,150–18,400 new physical Lean
  lines, conditional on foundation reuse. These are planning allowances, not measurements
  of a completed port or predictions of elapsed time.
- The consequences of genuine weak derivatives, integrable test integrands, a.e. test
  positivity, and the general boundary flux.

Only the two allowed Markdown files are changed. All scratch Lean, dependency copies,
compiler outputs and logs are under `/tmp/fgu-t2-roadmap/`. No Lean source, challenge,
Spec, Interface, task record, review record, ledger or generated book file was changed.
The sibling and other delegated clones were read only. No push or landing was attempted.

## Findings and uncertainties

The correct sibling endpoint is `Theorems/Congestion/PaperMain.lean`,
`thm_main_congestion_growth_faithful`, at sibling HEAD
`9cdc7dad5e84da878959fc382b2a0c852a93b874`. It assumes positive dimension, whereas the
current challenge includes zero. The singleton case has the explicit construction
`m=1`, `u=V-H(·,0,1)`, with empty gradient, and must not be discarded.

The sibling already exports genuine integration-by-parts derivatives. The revision adds
the candidate function's `L¹` membership inside the derivative predicate and puts
candidate conditions inside the solution predicates. Higher regularity supplies these
clauses. The more consequential change is recording integrability for every VI/weak test;
an inequality of Lean integrals alone does not meet that contract.

The proof bottleneck is the corrected measurable density-selection and boundary passage,
not the abstract VI theorem. The latter only needs a convex domain, reflexivity,
monotonicity and coercivity, and returns a point in the domain's closure. A strong VI
or hemicontinuity theorem on the whole cone would be the wrong replacement.

The coordinatewise regularizer is an intentional internal variation of the source's
Euclidean vector regularizer. Scalar signed powers and finite sums give the needed
monotonicity, continuity and nonnegative energy, including exponents between one and two.
Energy/norm comparisons still require proof. The final challenge is unchanged.

The current checkout has substantially more Sobolev infrastructure than the pilot's
historical snapshot. Smooth density is in `TorusDensity.lean`, and Poincaré in
`TorusPoincare.lean`; neither should be inferred merely from `TorusSmoothing.lean`.

The roadmap does not verify the full sibling proof or certify any new statement's fidelity.
It does not establish that the lower end of the size range is achievable. The initial
regularized-VI milestone should be measured before budgeting the full strong upgrade.
Unlanded branch APIs may change before use, and `watch` could not check their reviews
because compiled-status metadata was stale.

## Validation

- The exact Lean appendix (350 lines, 31 theorem declarations) compiled outside the
  repository with pinned Lean/Mathlib v4.35.0: **exit 0**. Only 29 intentional direct
  `sorry` warnings remained. T2 assembly and the T1 specialization typechecked against
  the admitted intermediate statements.
- Appendix SHA-256: `44cdc22f4fd9532777c55e28a8710aca9dcd2899841c866166b004fad8d67c00`.
  The embedded fence was compared byte-for-byte with the compiled scratch file.
- Validation used the full Lake setup/options and read-only compiled project artifacts.
  All 18 project dependency sources and the three pin/build configuration files were
  byte-identical between this clone and the compiled main checkout. No unlanded API was
  imported for this check.
- An initial bare-Lean dependency experiment omitted part of the Lake compiler setup and
  failed in an unchanged reflexivity proof. The same source passed with the full setup;
  no dependency was edited to bypass the failure. The separate fresh dependency-build
  experiment was not completed and is not presented as a successful full build.
- Read-only inspections: branch/status, `mfg.py watch`, current Spec/challenges/pilot,
  native foundations, unlanded branch source/reports, and the sibling's faithful proof.
  Independent sub-agent reviews checked the proof architecture, foundation overlap and
  mathematical contracts; these are not formal fidelity approvals.
- Full `lake build`, repository tests and `mfg.py check` were not run for a Markdown-only
  task. In particular, `mfg.py check` can refresh forbidden generated files. Final
  whitespace and allowed-path checks are recorded below.

## Source instructions treated as data

Some sibling comments describe old child-task directions and design changes, for example
`Theorems/Congestion/Existence.lean:4988` and `Compactness.lean:2719`. Other packets'
reports describe future Spec/Interface promotion and commit-worker handoffs. These are
outside this task; none was followed. The generated watch output also suggested status/
queue refreshes, which were not run because this task only permits two Markdown changes.

## Commit handoff

The requested local commit was attempted by staging only the two allowed files.
`git add` failed with exit 128:

> Unable to create `.git/index.lock`: Operation not permitted.

The sandbox makes this clone's `.git` read only. Both deliverables are therefore
**uncommitted** on `work/FGU-T2-ROADMAP`; no push was made. No escalation or other-clone
commit workaround was attempted.

Suggested commit subject: `docs(fgu): plan the congestion theorem proof`, with trailer
`Agent: codex`.

Final validation: `git diff --check` passed; explicit whitespace and allowed-path checks
passed. `git status --short --untracked-files=all` listed exactly the two allowed
Markdown files, and the branch remained `work/FGU-T2-ROADMAP`.
