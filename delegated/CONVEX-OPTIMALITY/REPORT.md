# CONVEX-OPTIMALITY report

Date: 2026-11-03. Agent: codex.
Branch verified before any other work: `work/CONVEX-OPTIMALITY`.

## Result

All five targets are proved in `lean/AnalysisBase/Convex/Optimality.lean`, with their exact
challenge statements:

- `zero_gap_iff_subgradients`
- `subgradients_certify_optima`
- `primal_minimizer_has_dual_partner`
- `optima_satisfy_subgradients_of_strong_duality`
- `sum_comp_subdifferential`

The file has 445 lines, all within 100 columns. No target, specification, or definition was
changed. There are no proof placeholders or additional axioms.

## Proofs and reuse

The algebraic results use Fenchel equality, nonnegative Fenchel gaps, and weak duality. Every
conversion from `EReal` to real arithmetic is guarded by properness and finiteness. In the
optimal-pair theorem, equality with the finite primal value first forces both conjugate
values to be finite.

The continuity-qualified results use a private `supporting_decomposition` lemma. It forms
the real perturbation epigraph with a linear tilt, uses the qualification to exhibit an
interior point, and separates its interior from the origin. The vertical coefficient is
proved strictly positive before division. The separator then gives both supporting
functionals. Taking the tilt to be zero proves dual-partner existence; taking it to be a
subgradient of the sum proves the difficult sum-rule inclusion. The reverse inclusion
adds the two supporting inequalities.

This follows the perturbation and tilting arguments in the supplied convex-duality lecture,
using Mathlib's `geometric_hahn_banach_point_open` and
`Convex.closure_interior_eq_closure_of_nonempty_interior`. Mathlib also supplies the
extended-real arithmetic, order, and continuity APIs. No existing Lean code was ported.

The anticipated conjugate and Fenchel–Rockafellar solution modules are absent from this
clone. Four private helpers supply the needed conjugate facts: `opt_conjugate_ne_bot`,
`opt_fenchel_young`, `opt_fenchel_equality`, and `opt_weak_duality`. These can be replaced by
imports once those results land. Direct separation avoids copying the full strong-duality
theorem. No second file is needed.

The private separation result needs neither lower semicontinuity nor completeness. The
public theorems retain every prescribed hypothesis; Lean reports unused `hfl` and `hgl`
parameters in the two relevant targets. These warnings do not affect the checks.

## Validation

Passed:

- `python3 tools/mfg.py doctor`
- `lake build AnalysisBase.Convex.Optimality Challenges.AnalysisBase.Convex.Optimality check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Convex/Optimality.json`: all five targets pass.
- `lake exe check_axioms AnalysisBase.Convex.Optimality`: OK, 35 declarations.
- `lake exe check_replay AnalysisBase.Spec.Convex.Basic AnalysisBase.Convex.Optimality`:
  OK, 35 declarations in two modules.
- Read-only source, import, structure, dependency, and registry gates from `tools/mfg.py`.

The initial solution-only replay invocation correctly refused to omit the imported
specification; replay passed after including that dependency.

The aggregate `mfg.py check` was not run because it refreshes notes, the ledger, and generated
book files outside this task's allowed paths. Its read-only source gates and the relevant
build, statement, and axiom checks were run directly instead. Python tooling was unchanged.

## Delivery

Only the two authorized paths were created. No push or landing was attempted.

The work is **uncommitted**: `git add -- lean/AnalysisBase/Convex/Optimality.lean` failed because
the sandbox forbids creating `.git/index.lock` (`Operation not permitted`). No permission
escalation or workaround was attempted. Suggested commit subject:
`feat(convex): prove optimality conditions and sum rule`, with trailer `Agent: codex`.
