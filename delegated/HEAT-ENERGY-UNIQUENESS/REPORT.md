# HEAT-ENERGY-UNIQUENESS report

Date: 2026-11-16. Branch verified before any other command:
`work/HEAT-ENERGY-UNIQUENESS`. Initial working tree was clean.

## Implemented

All four requested results are proved, without proof placeholders:

1. `PDEBase.Parabolic.EnergyUniqueness.uniqueness`: interval forward uniqueness,
   common forcing, equal initial and lateral Dirichlet data.
2. `PDEBase.Parabolic.EnergyUniqueness.backwards_uniqueness`: interval backwards
   uniqueness, homogeneous heat equations, equal terminal and lateral values.
3. `PDEBase.Parabolic.EnergyUniquenessTorus.uniqueness`: forward uniqueness for
   one-periodic real lifts, common forcing and initial values.
4. `PDEBase.Parabolic.EnergyUniquenessTorus.backwards_uniqueness`: backwards
   uniqueness for homogeneous one-periodic lifts with equal terminal values.

Each conclusion includes both time endpoints. The interval conclusions include
both spatial endpoints; the torus conclusions hold for every real representative.
The proposal file contains proposed note names, readable statements and the exact
four Lean signatures, checked against the source files. No notes or challenges
were created, and no approvals, audits, ledger edits or landing were performed.
These are implemented results, not independently challenge-checked or reviewed
results in the project's status system.

## Source and fidelity

Read Evans2010, second edition, §2.3.4: the setup on printed p. 62, Theorem 10 and
proof on p. 63, and Theorem 11 and proof on pp. 64–65. The PDF offset is +16:
printed pp. 62–65 are PDF pp. 78–81. The theorem/proof pages were also rendered
and inspected. No source statement or proof text was copied into the repository.
The inventory rows list both results as missing; fresh searches confirmed no
existing matching energy or backwards-uniqueness implementation in Mathlib or
the project library.

The interval is the prescribed narrower setting than Evans's bounded smooth
domain. The requested full `C²` regularity on the closed cylinder is retained.
For Theorem 10 this is a subclass of Evans's parabolic `C^{2,1}` class. Equal
traces replace naming one common boundary datum. The source's uniqueness wording
is formalized as at most one solution, which is what its proof establishes;
existence for arbitrary data is not asserted. For example, discontinuous initial
values cannot be the trace of a continuous solution, so unconditional existence
would be false. This is a wording clarification, not a refutation of uniqueness.

`ClassicalSolution` explicitly records continuous partial derivatives with
`HasDerivAt` witnesses. `exists_classicalSolution` constructs these witnesses from
bare `ContDiffOn ℝ 2` on the rectangle, with the induced forcing. Thus the
witnesses do not hide extra regularity. Positivity of the time length and spatial
length is explicit. Integration hypotheses are proved from continuity and
compactness; no energy identity is assumed and no undefined derivative or
nonintegrable-integral convention is used to obtain uniqueness.

Forward uniqueness uses the source's squared-norm energy argument and proves
`e'(t) = -2 ∫ u_x²`. Backwards uniqueness uses a different energy proof:
`∫ u(s,x) u(S-s,x) dx` has derivative zero by two integrations by parts.
Terminal vanishing implies zero energy at `S/2`; repeated halving and continuity
give zero initial data, after which forward uniqueness applies. This avoids
mixed derivatives and logarithmic convexity without adding assumptions to the
final interval statement. The stronger cross-time boundary cancellation in the
shared helper is derived from the actual boundary data in each target theorem.

The torus results are explicitly analogues, not additional theorems printed by
Evans. They use the one-dimensional unit torus through real one-periodic lifts.
The formal class is `C²` on the closed period cell, with periodic values and
first derivatives, and therefore includes the requested smooth periodic
solutions. No higher-dimensional torus or native quotient-valued theorem is
claimed. Equality on the representative cell extends to all real representatives
by Mathlib's periodicity API.

## Search and reuse

Searched Mathlib and `lean/` for heat uniqueness, backwards uniqueness, energy
methods and logarithmic convexity before developing the targets. No matching
energy/backwards theorem was found. Existing
`lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean` has a general classical
comparison principle, which can give forward uniqueness by a different method;
it does not supply the energy identity or backwards uniqueness. Existing
`lean/AnalysisBase/Domains/TorusModel.lean` has `periodic_ibp_1d`; the shared
interval proof instead uses Mathlib integration by parts with interior
derivatives and continuous endpoint values, fitting both boundary conditions.
A further dependency cross-check found TauCeti's
`eqOn_of_deriv_sub_laplacian_eq_of_eqOn_parabolicBoundary` in
`Analysis/PDE/MaximumPrinciple/Parabolic.lean`, and abstract weak-solution energy
uniqueness `HasWeakLineDerivOn.eqOn_of_gelfandDual` in
`Analysis/PDE/Parabolic/EnergyEstimate.lean`. These are related existing forward
results, not a missing-forward-uniqueness claim about TauCeti. No permitted
project interface exposes these APIs here; a weak/classical bridge would also
be needed for the latter. The classical integration-by-parts machinery is
shared with the new backwards proof. No backwards theorem was located there.
No Mathlib or TauCeti proof was copied.

Main reused APIs include:

- `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` and
  `tendsto_integral_filter_of_dominated_convergence`.
- `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt` and
  `integral_eq_sub_of_hasDerivAt_of_le`.
- `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`.
- `antitoneOn_of_deriv_nonpos`, `Set.EqOn.of_subset_closure`, geometric-power
  convergence and uniqueness of limits.
- `UniqueDiffOn.prod`, `ContDiffOn.fderivWithin`, and the coordinate-slice
  chain rule, for the standard-regularity bridge.
- `Function.Periodic.eq`, `.sub`, and `.exists_mem_Ico₀` for torus representatives.

## New definitions needing owner approval

All are in `EnergyUniqueness.lean`:

- `ClassicalSolution`: solution data and checked classical derivative witnesses.
- `zeroSolution`: the explicit zero solution, witnessing non-vacuity.
- `ClassicalSolution.sub`: difference with common forcing.
- `ClassicalSolution.restrictTime`: restriction to an earlier terminal time.

No new definition is introduced in the torus file, `Spec/` or `Interface/`.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- `lake env lean lean/PDEBase/Parabolic/EnergyUniqueness.lean`: passed without
  proof/linter warnings after all interval proofs and the regularity bridge.
- `lake build PDEBase.Parabolic.EnergyUniqueness
  PDEBase.Parabolic.EnergyUniquenessTorus check_axioms`: passed (9054 jobs).
  Only the repository-wide Mathlib module-system advisory was emitted.
- `lake exe check_axioms PDEBase.Parabolic.EnergyUniqueness
  PDEBase.Parabolic.EnergyUniquenessTorus`: passed, 74 declarations.
- Full-gate kernel replay: passed, 6912 declarations in 274 modules (61 seconds).
- `python3 tools/mfg.py check`: **passed, exit 0**. All library and paper-package
  builds passed; full axiom check passed for 6912 declarations; coherence reported
  430 notes and 0 problems. The two generated book PDFs were produced successfully.
  The tool emitted an informational note that 254 upstream declarations appearing
  in statements have no note yet; this was not a gate failure.
- Final branch remains `work/HEAT-ENERGY-UNIQUENESS`; final Git status contains
  exactly the four authorized files, all untracked because staging is blocked.
- Four proposal signatures match their Lean declarations.

## Remaining scope and delivery

No requested interval or optional one-dimensional torus result was omitted.
General smooth domains, higher-dimensional tori, existence and a reproduction of
Evans's logarithmic-convexity proof are outside this implementation. Owner
approval of the new definitions, independent challenge creation and formal
fidelity reviews remain pending. No mathematical uncertainty was identified by
the internal read-only proof review; that review is not a recorded project audit.

Commit status: **uncommitted because the sandbox blocks `.git` writes**.
Attempting to stage exactly the four allowed files with `git add` exited 128:
`Unable to create .../.git/index.lock: Operation not permitted`.
No commit or push was performed. Suggested commit subject for the owner:
`feat(parabolic): prove forward and backwards heat energy uniqueness`, with
trailer `Agent: codex`. The owner can use `commit-worker HEAT-ENERGY-UNIQUENESS`
from the main checkout after inspecting this report.
