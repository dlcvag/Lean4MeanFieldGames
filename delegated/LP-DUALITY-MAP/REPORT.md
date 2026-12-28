# LP-DUALITY-MAP report

Date: 2026-11-12. Branch verified before any other command: `work/LP-DUALITY-MAP`.

## Implementation

All requested mathematical results are implemented, without proof placeholders.
The proposal contains readable statements and exact Lean signatures for all 27 public
declarations: two definitions and 25 theorems. The signatures were compared verbatim
with the Lean sources. Only the five authorized files are changed.

- `Monotone/Pullback.lean`: continuous-linear pullback preserves monotonicity and
  hemicontinuity on inverse-image domains; finite sums preserve both properties.
  An additional reusable theorem derives base-point difference coercivity from an
  eventual radial power lower bound.
- `Lp/DualityMap.lean`: the pointwise power belongs to the conjugate Lq space with
  exact norm; `dualityMap` is a bounded functional with the required integral formula
  and norm bound. Integrability of every defining pairing is explicit. Self-pairing
  equals the p-th power norm. Hölder gives the requested radial lower bound, hence
  monotonicity and coercivity on every nonempty set. Nemytskii continuity yields
  continuity into the normed strong dual and hemicontinuity on every set.
- `Sobolev/TorusRegularizer.lean`: `regularizer` is the sum of the value and
  coordinate-gradient pullbacks. Its integral formula, monotonicity, hemicontinuity,
  energy identity, norm domination, difference lower bound, and coercivity are proved.
  Both requested regularized strong variational-inequality existence results are proved.

## Scope and fidelity

All Lp results and the product existence result use arbitrary measures. The product
allows different real exponents `r,p > 1`; sigma-finiteness is not required.
Native Lp and W1p exponents are `ENNReal.ofReal p`. The displayed `Fact` assumptions
supply native normed-space instances and follow from the strict exponent hypotheses.
The Lq norm is stated as finite `eLpNorm.toReal`; membership is proved before use.

The coercivity statements use exactly `IsCoerciveOperator`: the difference pairing
against an arbitrary selected base point, divided by the norm, tends to infinity.
For the torus, a component attaining the maximum norm gives the lower bound; every
other component contributes a nonnegative pairing. The auxiliary radial estimate
assumes the first norm dominates the base norm, which holds eventually. Dimension
zero is handled explicitly: the value component remains and the gradient norm is zero.
For the product, the smaller exponent and radius at least one control whichever
component attains the maximum norm.

A second agent read the final statements and proofs for fidelity and non-vacuity and
found no unintended hypotheses or missing target. This is an internal implementation
review, not a recorded cross-family audit or human approval.

## Reused mathematics

Mathlib already provides the continuous Holder pairing (`ContinuousLinearMap.lpPairing`,
`lpPairing_eq_integral`), product integrability (`MemLp.integrable_mul`), power-norm
identities (`eLpNorm_norm_rpow`, `MemLp.eLpNorm_eq_integral_rpow_norm`), native Lp
convergence criteria, finite maximum-norm attainment (`IsGreatest.pi_norm`), and real
power/filter asymptotics. These are used directly; no Mathlib or TauCeti code was ported.

The project already provides the scalar power-map identities and continuity in
`Monotone/PowerMap`, `memLp_nemytskii` and `tendsto_nemytskii`, binary operator calculus,
`exists_strong_vi_regularized`, and torus value/gradient maps, norm facts, and reflexivity.
Arbitrary-measure product reflexivity follows from `uniformConvexSpace_lp`,
`reflexive_of_uniformConvexSpace`, and `reflexive_prod`; no extra reflexivity theorem
or measure restriction was needed. Searches found no existing pullback/finite-sum
operator lemmas or assembled duality-map/torus-regularizer results to duplicate.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- Required targeted build of the three new modules and `check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Monotone.Pullback`: passed (56 declarations).
- `lake exe check_axioms AnalysisBase.Lp.DualityMap`: passed (133 declarations).
- `lake exe check_axioms AnalysisBase.Sobolev.TorusRegularizer`: passed (567 declarations).
- All 27 public signatures match the proposal verbatim; every Lean line is at most
  100 columns. The build has only the existing advisory about importing Mathlib
  without its module-system header, following the project's import convention.
- Full `python3 tools/mfg.py check`: passed, exit 0. Kernel replay accepted 3,181
  declarations in 121 modules; the project-wide axiom check accepted all 3,181.
  All 55 challenge/refutation outcomes passed. Both book PDFs were generated.
  Coherence checked 246 notes and reported zero problems. It also emitted its
  nonblocking notice that 184 upstream declarations in existing statements lack notes.

The full check runs with `LEAN_NUM_THREADS=2 LEAN4MFG_JOBS=1` and uses
`/private/tmp/lp-duality-map-validation-w8zlkzyv`, an isolated
local clone with the final source files overlaid and build artifacts copied. This
command regenerates notes, ledger, queue, and book output, so running it there preserves
the five-file restriction in this checkout. Shared dependency links still refer to
the read-only pinned Mathlib store. No generated changes are copied back.

Logs:

- `/private/tmp/lp-duality-map-build.log`
- `/private/tmp/lp-duality-map-axioms-pullback.log`
- `/private/tmp/lp-duality-map-axioms-lp.log`
- `/private/tmp/lp-duality-map-axioms-torus.log`
- `/private/tmp/lp-duality-map-full-check.log`

## Remaining work and delivery

No mathematical target is left unproved, and no initial statement was found false.
The two definitions remain proposals for the normal later notes, challenges, and
review process; this packet creates none of those records. No unresolved mathematical
uncertainty was identified.

The work is **uncommitted**. Staging exactly the five authorized files failed with
`fatal: Unable to create .../.git/index.lock: Operation not permitted` (exit 128).
The sandbox makes `.git` read-only; no bypass or escalation was attempted. Suggested
commit message once the owner collects the work:

```text
feat(lp): add duality map and torus Sobolev regularizer

Agent: codex
```

No push or landing was performed, and no repository data was followed as an instruction
outside this task.
