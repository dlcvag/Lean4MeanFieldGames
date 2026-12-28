# Report: TRAN-DISCOUNTED-UNIQUE

Agent: claude (Opus 5.5).

## Prerequisites

Checked in the clone: `lean/PDEBase/Control/DiscountedValue.lean` has
`theorem isControlledTrajectory_exists` (line 518) and `theorem abs_discountedValue_le_of_compact`
(line 538); `DiscountedViscosity.lean` and `HamiltonJacobi/StaticComparison.lean` exist.
`controlHamiltonian` is now defined in `PDEBase.Spec.Control.ControlHamiltonian` (same name), and
is reached through the import of `PDEBase.Control.ControlHamiltonian`.

## What is stated and proved

File `lean/PDEBase/Control/DiscountedValueUnique.lean`, namespace `PDEBase.Control`, with the
signatures of `docs/proposals/TRAN-DISCOUNTED-UNIQUE.md` character for character.

1. `discountedValue_isStaticViscositySolution_unique`: Theorem 2.3 (`thm:value function`,
   `chapter2-HJ.tex`, lines 144–154), exactly the suggested signature of TASK.md, unchanged.
2. `le_discountedValue_of_isStaticViscositySubsolution` and
   `discountedValue_le_of_isStaticViscositySupersolution`: the optional comparison of a `BUC`
   sub- or supersolution with the value function. No printed source; Theorem 1.18 applied as in
   Theorem 2.3. Both take `w` implicit and the hypotheses `hw_bdd`, `hw_uc`, `hw`, and conclude
   `∀ x, ...`.

No new definitions. Helpers are `private` and prefixed `discountedUnique_`: the two scalar
rescaling equivalences (restated from the private `mul_add_le_zero_iff` and
`zero_le_mul_add_iff` of `EffectiveHamiltonian.lean`, as asked), their lift to sub- and
supersolutions on `Set.univ`, the structure condition `con:H-Lip` for `H / λ` with constant
`C / λ`, and the boundedness of the range of `u`.

## Route

The book's, as TASK.md sets out: Theorem 2.9 (`abs_discountedValue_le_of_compact` turned into
`IsBounded` via `Metric.isBounded_iff_subset_closedBall`, and `uniformContinuous_discountedValue`),
Theorem 2.11 (`discountedValue_isStaticViscositySolution`), Theorem 2.4(b)
(`abs_controlHamiltonian_sub_space_le` with `L_b = L_f = C`, and
`abs_controlHamiltonian_sub_momentum_le`), and Corollary 1.20 (`staticViscosity_unique`) for
`u + H(x, Du)/λ = 0` after dividing by `λ`. Item 1 uses `staticViscosity_unique` directly (the
book's Corollary 1.20), not item 2. Item 2 uses `staticViscosity_comparison` (Theorem 1.18) in the
same way.

Alternative not used: `EffectiveHamiltonian.lean` has a private `discounted_comparison` for
`λ w + H(y, p + Dw)` under periodic coercive hypotheses with a Lipschitz supersolution; it does
not fit this setting and is private, so the rescaling was used, as asked.

## The uniqueness class

Read as `BUC(ℝⁿ)` (`Bornology.IsBounded (Set.range w) ∧ UniformContinuous w`), with the
counterexample of TASK.md (`n = 1`, `V = [-1, 1]`, `b = v`, `f = 0`, `w = -e^{λx}`) in the module
docstring, the theorem docstring and the proposal.

## Left, misprints, doubts

Nothing is left. No misprint found. The book's `C` is positive; the statements need only `0 ≤ C`,
which `hb_bound` gives.

## Checks

- `mfg.py elaborate lean/PDEBase/Control/DiscountedValueUnique.lean`: elaborates.
- `with-slot --light -- lake build PDEBase.Control.DiscountedValueUnique check_axioms`: success.
- `lake exe check_axioms PDEBase.Control.DiscountedValueUnique` (through `with-slot`):
  `check_axioms: OK (297 declarations)`.
- `mfg.py fix`: nothing to fix. `mfg.py preflight`: no problems found.
