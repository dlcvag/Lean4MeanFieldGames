# Report: TRAN-HBAR-ONE-DIM

## Summary

Formalized the explicit one-dimensional effective Hamiltonians of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-periodic.tex`: Example 4.17 (`H = |p|² - V`, lines
1058–1074, proof 1095–1137) and the formula of Proposition 4.44 (`H = |p| - V`, lines 2875–2891,
left as an exercise at line 2925). Everything is proved, with no `sorry`.

Files written:
- `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean`
- `docs/proposals/TRAN-HBAR-ONE-DIM.md`
- `delegated/TRAN-HBAR-ONE-DIM/REPORT.md`

## What was stated and proved

All in `PDEBase.HamiltonJacobi`:

1. `isPeriodicCoerciveHamiltonian_quadratic`, `isPeriodicCoerciveHamiltonian_norm`: the two
   Hamiltonians are continuous, `ℤ`-periodic and coercive.
2. `existsUnique_lambda_sqrt`: for `V ≥ 0` continuous and `⟨√V⟩ ≤ P` there is exactly one
   `λ ≥ 0` with `⟨√(λ + V)⟩ = P`. (Continuity of `λ ↦ ⟨√(λ+V)⟩` by parametric integrals, strict
   monotonicity on `[0, ∞)` by `integral_lt_integral_of_continuousOn_of_le_of_exists_lt`, and the
   intermediate value theorem on `[0, P²]` using `⟨√(λ+V)⟩ ≥ √λ`.)
3. `effectiveHamiltonian_quadratic_of_le_mean`: `H̄(p) = 0` for `|p| ≤ ⟨√V⟩`.
4. `effectiveHamiltonian_quadratic_of_integral_eq`: `H̄(p) = λ` whenever `λ ≥ 0` and
   `⟨√(λ + V)⟩ = |p|`.
5. `effectiveHamiltonian_quadratic`: the whole of Example 4.17 (items 2–4 together).
6. `effectiveHamiltonian_norm`: `H̄(p) = max(0, |p| - ⟨V⟩)` for `H = |p| - V`.

## The proofs

**Common tools** (private). `effectiveHamiltonian_eq_of_isCellConstant` turns any explicit periodic
viscosity solution into the value of `H̄`. A continuous function with one-sided derivatives
`dR ≤ dL` at every point is a viscosity solution of `G(y, v') = 0` if `G ≤ 0` on `[dR, dL]` and
`G = 0` where `dR = dL` (`isStaticViscositySolution_lift1D_of_oneSided`; it restates the two
`frechetSuper/SubdiffLift1D` bound lemmas of `CorrectorExamples.lean`). At a concave corner no test
function touches from below, and the superdifferential lies in the interval between the one-sided
derivatives. For `H = ψ(|q|) - V`, `isCellConstant_of_oneSided` moves this to `ℝ¹`.

**Flat part (`|p| ≤ ⟨s⟩`, `s = √V` or `s = V`), the book's construction.** With `y₀` a zero of
`s`, `S(y) = ∫_{y₀}^y s`, `m = ⟨s⟩` and `a = (p + m)/2 ∈ [0, m]`, the function
`piece(y) = -p (y - y₀) + a - |S(y) - a|` has derivative `-p + s` while `S < a` and `-p - s`
once `S > a`; the switching point `y₁` of the book (`S(y₁) = a`, given by the intermediate value
theorem) never has to be named, since `|S - a|` encodes it. Since `2a = p + m`, `piece(y₀+1) =
piece(y₀) = 0`, so the periodic extension `v(y) = piece(y - ⌊y - y₀⌋)` is continuous. Its one-sided
derivatives are `-p ± s(x)`, with `dR ≤ dL`; at a zero of `s` both equal `-p`, so `v` is `C¹` where
the periodic gluing happens (`exists_corner_function`). Then `ψ(|p+q|) ≤ ψ(s) = V` on `[dR, dL]`
gives the corner inequality, and the cell constant is `0`.

**Sloping part for `|p|² - V` (`|p| ≥ ⟨√V⟩`), the book's construction.** With `λ` from
`existsUnique_lambda_sqrt`, `v(y) = ∫_0^y (-p + sgn(p) √(λ + V))` is `C¹` and periodic, since
`⟨√(λ+V)⟩ = |p|`, and `(p + v')² - V = λ` pointwise (`isCellConstant_of_classical`).

**Proposition 4.44 (exercise).** For `|p| ≥ ⟨V⟩`: the primitive of `sgn(p)(V - ⟨V⟩)` is a periodic
solution with constant `|p| - ⟨V⟩`, reused from `cell_1d_primitive_isSolution_of_ge_mean`
(`CorrectorExamples.lean`). For `|p| ≤ ⟨V⟩`: the same corner construction with `s = V` (derivative
`-p ± V`, constant `0`). Both cases combine as `max(0, |p| - ⟨V⟩)`.

## What Mathlib or the library already had

- `cell_1d_primitive_isSolution_of_ge_mean` (CorrectorExamples) for Proposition 4.44 with
  `|p| ≥ ⟨V⟩`.
- `effectiveHamiltonian`, `effectiveHamiltonian_eq_of_isCellConstant` (CellProblemExistence).
- Mathlib: `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`,
  `integral_lt_integral_of_continuousOn_of_le_of_exists_lt`, `intermediate_value_Icc`,
  `Function.Periodic.intervalIntegral_add_eq`, `HasDerivWithinAt.congr_of_eventuallyEq`.
- The private helpers of `CorrectorExamples.lean` (`lift1D`, the Fréchet differential bounds at a
  corner) are restated here, as the task allows, rather than made public.

## What is left

Nothing: every item is proved, including the existence and uniqueness of `λ`.

## New definitions needing owner approval

`quadraticPotentialHamiltonian V = fun y p => ‖p‖ ^ 2 - V (y 0)` and
`normPotentialHamiltonian V = fun y p => ‖p‖ - V (y 0)`, on `EuclideanSpace ℝ (Fin 1)`.

## Deviations from the book and from `TASK.md`

- The hypothesis `min V = 0` is written `0 ≤ V` and `∃ y, V y = 0`. The sloping part of Example 4.17
  and `existsUnique_lambda_sqrt` use only `0 ≤ V`; only the flat parts need a zero of `V`. The
  statements are therefore slightly more general there.
- The statement of Example 4.17 is split into the flat part, the sloping part given `λ`, and the
  existence/uniqueness of `λ` (and combined in `effectiveHamiltonian_quadratic`), so the value of
  `H̄` is never stated through a junk `λ`.
- The book's switching point `y₁` is not introduced: the absolute value `|S - a|` is the same
  function (see above). The book's argument (derivative `-p ± √V`, total change `0`, intermediate
  value theorem for the change) is otherwise followed; the intermediate value theorem is used for
  `λ`, and its role for `y₁` is played by the explicit formula.
- For Proposition 4.44 the book gives no proof; the argument is above.

## Misprints

None found in these two statements.

## Doubts

- For `|p| = ⟨√V⟩` Example 4.17 gives `0` in both lines; consistent (`λ = 0`).
- `V` is a function on `ℝ` (continuous, `Function.Periodic V 1`) read at the coordinate, which is
  the torus `C(𝕋)` of the book without using the torus type, as in `CellProblem.lean`.
