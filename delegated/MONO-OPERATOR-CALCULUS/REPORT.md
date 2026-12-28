# MONO-OPERATOR-CALCULUS report

Date: 2026-11-11
Agent: codex
Branch: `work/MONO-OPERATOR-CALCULUS` (verified before reading repository files)

## Results

Added `lean/AnalysisBase/Monotone/OperatorCalculus.lean`, with all twelve requested
theorems in `AnalysisBase.Monotone`:

- `IsMonotoneOperator.mono`, `.add`, `.smul`.
- `IsHemicontinuousOperator.mono`, `.add`, `.smul`.
- `isHemicontinuousOperator_of_continuousOn`.
- `IsCoerciveOperator.add_monotone`, `.smul`.
- `isCoerciveOperator_of_isBounded`.
- `IsMonotoneOperator.add_smul_coercive`.
- `exists_strong_vi_regularized`.

All proofs are complete. No requested result was omitted and no additional closure
lemma was needed. The module has 136 lines, with no line exceeding 100 columns.

Added `docs/proposals/MONO-OPERATOR-CALCULUS.md` with twelve proposed note names,
readable statements, and exact signatures extracted from the Lean source. No
challenges, vault notes, specification definitions, or interface files were changed.

## Signatures and mathematical details

No requested signature changed. Ambient space, set, and operator parameters are
explicitly bound in each declaration instead of using file-level variables.
The regularized existence theorem uses the same surjectivity hypothesis for
`NormedSpace.inclusionInDoubleDual ℝ X`, closedness, convexity, and strong inequality
conclusion as `exists_strong_vi`.

The coercivity proof for addition keeps the original base point and bounds the sum's
normalized pairing below by the coercive summand's pairing. Thus
`IsMonotoneOperator.add_smul_coercive` needs only monotonicity of `A` and coercivity
of `B`, exactly as requested in the signature. Its docstring and proposal clarify
that monotonicity of `B` is needed for the VI corollary, not for this coercivity step.

On bounded nonempty domains, the coercivity limit is deliberately vacuous under
the existing specification. This is stated explicitly in the module and proposals.
The base-point membership condition still supplies nonemptiness for the VI theorem.
Continuity is assumed on the convex hull, so hemicontinuity covers whole segments
even when the original domain is not convex.

Mathlib was searched before implementation. The proofs use its pointwise algebra,
`ContinuousOn.add`, `ContinuousOn.const_smul`, `ContinuousOn.comp`,
`ContinuousOn.clm_apply`, convex-hull convexity, `Filter.tendsto_atTop_mono'`,
`Filter.Tendsto.const_mul_atTop`, `Filter.inf_principal_eq_bot`, and
`Filter.tendsto_bot`. No external code was ported and no dependency was changed.

A parallel read-only review found no mathematical or signature defect. The
documentation review confirmed all twelve exact signatures and found no proposed
note-name collisions with the vault. These are implementation reviews, not a
recorded fidelity audit or approval.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- `lake build AnalysisBase.Monotone.OperatorCalculus check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Monotone.OperatorCalculus`: passed,
  reporting `check_axioms: OK (50 declarations)`.
- Full `python3 tools/mfg.py check`: passed (exit 0) in the temporary copy described below.
  - Library, challenges, and paper package builds passed.
  - All 54 challenge comparisons passed.
  - Kernel replay: `OK (2989 declarations in 109 modules)`.
  - Axiom check: `OK (2989 declarations)`.
  - Both book PDFs generated successfully.
  - Coherence: `246 notes, 0 problems`.
- Proposal signatures match all twelve source signatures exactly; proposed note
  names are distinct and do not collide with existing vault filenames.
- Final scope and whitespace checks passed: only the three permitted files changed.

The full check runs in an independent temporary copy because it unconditionally
rewrites generated vault material, book fragments, and `docs/ledger.csv`. This
preserves the three-file limit in the delegated workspace. The copy uses the same
read-only dependency store and independent build outputs. Its verification input
hash matches the workspace:

`85120de2352a20534f579fe093f505212ae111ee1c1d8aff19de9a6248236b79`

Temporary check directory: `/private/tmp/mono-operator-calculus-check-vllymxcp`.
Check log: `/private/tmp/mono-operator-calculus-check.log`.

The full check also reports an informational coverage notice: 184 upstream
declarations in statements have no note yet. It reports no coherence failures;
upstream-note creation is outside this packet's scope.

The module build emits the existing project-wide warning about importing Mathlib
without the newer module-system header. No deprecated API warnings remain in the
new file. The required copyright header and import convention are preserved.

## Outstanding issues and delivery

No mathematical uncertainty, omitted proof, or validation failure remains.

The three permitted files are uncommitted. Staging them with `git add` failed with:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox therefore prevents the requested commit. No push or landing on `main`
was attempted. Suggested commit message once collected outside the sandbox:

```text
feat(monotone): prove operator calculus and regularized VI existence

Agent: codex
```
