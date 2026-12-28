# WAVE-ENERGY-1D report

Date: 2026-11-16. Branch verified before reading task files: `work/WAVE-ENERGY-1D`.

## Results implemented

Both requested results are proved in `lean/PDEBase/Hyperbolic/WaveEnergy.lean`,
namespace `PDEBase.Hyperbolic`, without proof placeholders or new axioms.
The module has 607 lines and all lines are at most 100 columns.

1. `wave_unique_interval`: Evans2010 §2.4.3, Theorem 5, printed p. 82, proof p. 83.
   Two C² functions on a closed bounded interval cylinder with a common wave operator,
   lateral boundary values, initial displacement, and initial velocity agree everywhere
   on the closed cylinder. The common wave operator allows arbitrary shared forcing.
   The initial velocity equality is required only on the open spatial interval.
   The proof applies the energy method to the difference: FTC and Fubini establish
   conservation of the integral of u_t² + u_x², zero initial energy forces both
   derivatives to vanish, and a final FTC argument gives equality of the solutions.
   Omitting the conventional factor 1/2 has no mathematical effect.
2. `wave_finite_propagation`: Evans2010 §2.4.3, Theorem 6, printed p. 84, cone p. 83.
   A C² solution on ℝ × [0,∞) with zero initial displacement and velocity on the open
   interval (x₀−t₀,x₀+t₀) vanishes on the full closed backwards cone. The result includes
   the base endpoints, lateral edges, and apex. The proof uses the one-dimensional
   characteristic quantities u_t+u_x and u_t−u_x instead of the source's shrinking-ball
   energy computation. It retains the source's regularity, initial data, and conclusion.

Both source statements are in n dimensions; this task deliberately specializes to one.
The source PDF was read at pages 98–100, corresponding to printed pages 82–84
(offset +16); rendered pages were inspected, including the proof on PDF page 99,
which did not have usable extracted text. No source statement or proof text was copied
into the repository. `docs/proposals/WAVE-ENERGY-1D.md` contains paraphrases,
proposed note names, and the exact implemented signatures.

## Regularity and non-vacuity

The statements use Mathlib's `ContDiffOn` on the closed cylinder or half-space.
There is no assumption of smoothness at negative times or outside the spatial interval.
Within-domain derivatives are unique because the rectangle has positive side lengths
and the half-space has the required unique-differentiation property. C² regularity
provides genuine first and second derivatives, their continuity, and mixed-partial
symmetry. The PDE is assumed only at the times and spatial points specified in the source;
continuity extends identities to boundary points when the energy proof needs them.

All energy integrability is proved from continuity on compact rectangles and intervals.
Pointwise vanishing follows from strict positivity of a nonzero continuous nonnegative
integrand, not from Lean's default value for a nonintegrable integral.
The derivative definitions were checked on constants and both coordinate functions;
the examples are included in the proposal. The zero function satisfies the finite-speed
hypotheses, and pairing a C² function with itself satisfies the uniqueness hypotheses.

## Search and reuse

Before stating the results, searched current Mathlib and `lean/` for wave-equation
uniqueness, energy, finite propagation, and domain of dependence. Neither target was
already present. The inventory entries for §2.4 Theorems 5 and 6 still describe missing
results; this report does not change that inventory or any review/status records.

`lean/PDEBase/Hyperbolic/DAlembert.lean` already constructs the explicit solution and
proves its PDE and initial traces. It does not prove these uniqueness or cone statements,
and is not imported here. No Mathlib or external proof was copied.

Substantial reused Mathlib tools include:

- `ContDiffOn.fderivWithin` and `ContDiffWithinAt.isSymmSndFDerivWithinAt`;
- within-derivative chain, sum, difference, and product rules;
- `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`;
- `MeasureTheory.integral_integral_swap` and continuous compact-set integrability;
- `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`;
- `Set.EqOn.of_subset_closure` for initial-data and PDE boundary limits.

## New definitions needing owner approval

- `PDEBase.Hyperbolic.waveDx`: evaluates `fderivWithin` at the spatial vector (1,0).
- `PDEBase.Hyperbolic.waveDt`: evaluates it at the temporal vector (0,1).

These are the only new definitions; no new solution predicate, structure, Spec,
Interface, challenge, note, or bibliography key was introduced. Their behavior examples
are in the proposal. The owner has not approved these definitions in this run.

## Validation

- `lake build PDEBase.Hyperbolic.WaveEnergy check_axioms`: passed, 9053 jobs.
  The only module warning is Mathlib's suggestion to adopt the new module system;
  this file follows the task's existing `import Mathlib` convention.
- `lake exe check_axioms PDEBase.Hyperbolic.WaveEnergy`: passed, 41 declarations.
- Exact textual comparison of each proposed and implemented signature: passed.
- Constant and coordinate derivative examples: checked against the compiled module.
- `python3 tools/mfg.py check`: passed (exit 0), including all library/challenge/paper
  package builds, kernel replay of 6,879 declarations in 273 modules, and the repository
  axiom check of 6,879 declarations. Both generated book PDFs were built. Coherence:
  430 notes, zero problems. The existing informational notice lists 254 upstream
  declarations without notes; it is not a gate failure.

A task-specific same-family source comparison found no substantive mismatch or
vacuity issue. This is not a recorded independent fidelity audit or human approval.
The work is implemented; it is not challenge checked or formally reviewed. No challenges
or notes were requested, and none were written. No approval or audit command was run.

## Remaining work and uncertainties

No requested mathematical result is omitted, and no proof gap remains. General spatial
dimensions and a shrinking-ball energy proof of finite propagation are outside this
one-dimensional implementation. The owner still needs to approve the two definitions,
and the normal note/challenge/independent-review workflow remains outstanding.
No out-of-scope instruction was acted on, and no unrelated result was changed.

## Delivery

Only the three authorized repository files have been created or changed. Nothing was
landed or pushed. Changes are left **uncommitted**: `git add` of exactly these three
paths failed with exit 128 because the sandbox could not create `.git/index.lock`
(`Operation not permitted`). No attempt was made to bypass the sandbox. The intended
commit is `feat(hyperbolic): prove wave uniqueness and finite propagation`, with trailer
`Agent: codex`.
