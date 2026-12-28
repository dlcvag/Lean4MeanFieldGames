# Report: TRAN-MAXIMAL-SUBSOLUTION-EXAMPLES

## Stated and proved (all in `lean/PDEBase/HamiltonJacobi/MaximalSubsolutionExamples.lean`)

Signatures are in `docs/proposals/TRAN-MAXIMAL-SUBSOLUTION-EXAMPLES.md`.

Example 2.42 (`H = ‖p‖`):
- `isCoerciveStaticHamiltonian_norm_sub`, `isCoerciveStaticHamiltonian_norm`: coercivity of
  `‖p‖ - V(x)` for `V` bounded and uniformly continuous (supporting).
- `norm_mem_admissibleSubsolutionLevels_iff`: a Lipschitz subsolution of `‖Dv‖ = μ` exists iff
  `0 ≤ μ`. Forward: a Lipschitz function is differentiable somewhere (Rademacher), where the
  subsolution inequality gives `‖Dv‖ ≤ μ`. Backward: `v = 0`.
- `metricSubsolution_norm` (`m_μ(x, y) = μ‖x - y‖`) and `maximalSubsolution_norm`
  (`m_μ(x) = μ‖x‖`) for `μ ≥ 0`. Proof as the task suggests: every subsolution is
  `μ`-Lipschitz (the `C_μ` lemma of `MetricSubsolutions`), giving `≤`; and `μ‖x - y‖` is
  `μ`-Lipschitz and every supergradient of a `K`-Lipschitz function has norm `≤ K`, so it is a
  subsolution, giving `≥`.
- `norm_isStaticViscositySolution_eikonal_punctured`: `‖x‖` solves `‖Du‖ - 1 = 0` in `ℝⁿ ∖ {0}`
  (uses `EikonalExamples`). Not in the book's text as a formula; vacuous for `n = 0`.
- `norm_not_isStaticViscositySupersolution_eikonal_univ`: not a supersolution in `ℝⁿ`
  (from the existing ball version).

Proposition 2.43, case `V(0) > 0` (`V` bounded, uniformly continuous, `≥ 0`):
- `zero_mem_globalLipschitzSubsolutions_norm_sub`, `zero_mem_admissibleSubsolutionLevels_norm_sub`,
  `maximalSubsolution_norm_sub_nonneg`, `maximalSubsolution_norm_sub_zero`,
  `maximalSubsolution_norm_sub_not_isStaticViscositySupersolution`: the book's argument, with `0`
  touching `m₀` from below at `0`, `‖0‖ - V(0) < 0`.

## Not done
The case `V(0) = 0` (not asked).

## Existing code
`norm_isStaticViscositySubsolution_eikonal`, `frechetDifferentials_norm_of_ne_zero`,
`norm_not_isStaticViscositySupersolution_eikonal` (EikonalExamples) are reused. The lemma
"supergradient of a K-Lipschitz function has norm ≤ K" exists only as a `private` lemma in
`EikonalDistance.lean`; I duplicated it as a private lemma here
(`norm_le_of_mem_frechetSuperdiff_of_lipschitzWith'`). It should be made public and shared.
The Rademacher step is copied in shape from `admissibleSubsolutionLevels_bddBelow`.

## Deviations, new definitions, misprints
- No new definitions. No misprints found. No deviation from the book's argument; the book gives
  none for item 1.
- Levels are explicit: `0 ≤ μ` rather than `μ ≥ μ_*` (as in the earlier packet). The book's
  "`μ_* = 0`" is covered by `norm_mem_admissibleSubsolutionLevels_iff` and, for Prop. 2.43,
  `0 ∈ admissibleSubsolutionLevels`; the equality `sInf = 0` itself is not stated.
- No dimension hypothesis was needed anywhere (all statements hold, possibly vacuously, for n = 0).
- Prop. 2.43 states the PDE as `‖p‖ - V x` (the book's form) rather than `H x p - 0`.

## Doubts
None about the statements. `IsBounded (range V)` is used for "bounded".
