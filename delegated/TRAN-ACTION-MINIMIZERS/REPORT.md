# TRAN-ACTION-MINIMIZERS: report

## Proved (no `sorry`, no axioms)

File `lean/PDEBase/Control/PeriodicActionCompactness.lean`:
- `IsPeriodicTonelli` (standing assumption), `IsPeriodicTonelli.quadratic_bounds`, `fderiv_growth`,
  `tangent_le`, `taylor_lower`/`taylor_upper` (bounds of lines 27 to 35, convexity in `v`).
- `equiAbsolutelyContinuous_of_action_le` (Lemma D.5, lines 161 to 164).
- `lsc_of_weak` (the lower semicontinuity step), `exists_subseq_lsc` (Lemma D.3, lines 79 to 93).

File `lean/PDEBase/Control/PeriodicActionMinimizers.lean`:
- `exists_minimizer_fixedEndpoints` (Lemma D.2), `lowerSemicontinuous_fixedEndpointValue`
  (Lemma D.4), `exists_minimizer_initialCost` (Theorem D.1), plus the bound
  `value_le_straight` / `value_le_of_sq_le` / `sq_le_of_mem_cube` (book lines 69 to 75, with the
  unit-cube representative: `‖x₁ - x₀‖² ≤ n`).

Signatures are in `docs/proposals/TRAN-ACTION-MINIMIZERS.md`.

## What the library already had

`exists_minimizer` (TonelliExistence) was not usable: `IsTonelli` asks `L` Lipschitz in `x`
uniformly in `v`, which the standing assumption does not give (`D_xL` may grow faster than
quadratically in `v`), so I followed the book's proofs, as the task allows. I reused `Admissible`,
`path`, `path_congr`, `continuousOn_path_Icc`, `exists_subseq_weakly_tendsto_euclidean`,
`tendsto_integral_of_weak`. The existing weak lower semicontinuity files do not apply (they fix the
curve); the book's convexity argument is formalized in `lsc_of_weak`.

## Steps where I left the book

- The book states the liminf in Lemma D.3 over the whole sequence but its proof gives it along the
  subsequence. I prove the stated form by first passing to a subsequence realizing the liminf.
- Quadratic bounds are with constants `θ/4` and `θ⁻¹` instead of `θ/2` and `1/(2θ)` (the book makes
  `θ` smaller; the lower bound with `θ/2` needs this).
- Theorem D.1 is on `ℝⁿ`: instead of lower semicontinuity on a compact torus I use coercivity of
  `V` (quadratic growth from the action bound and Cauchy–Schwarz) and minimize on a closed ball.
  The periodicity of `g` is not used (it is a hypothesis, to match the torus problem).
- Fixed-endpoint value: the book's torus `V(x₀)` is the infimum over lifts of `x₀`; the Lean `V` is
  for fixed lifts of both endpoints (lemmas D.2 and D.4 on `ℝⁿ`), which suffices for Theorem D.1 as
  stated on `ℝⁿ`.

## New definitions (need the owner's approval)

`IsPeriodicTonelli`, `lagAction`, `gradL`, `EquiAbsolutelyContinuousOnInterval`,
`fixedEndpointValue`, `straightVelocity`.

## Misprints / gaps in the book

- Lemma D.3 as printed (liminf over the whole sequence) is not what the proof shows (see above).
- Lemma D.4 proof (line 133) writes `V(y_k) ≤ C` without saying why `C` is uniform; it follows from
  the bound at lines 72 to 75 since `y_k` converges. Lemma D.2 proof, line 105, likewise.
  No change to statements.

## Unsure

The unit-cube bound `‖x₁ - x₀‖² ≤ n` is only a lemma about lifts in the cube; the choice of lift
for the torus statement is not formalized (the torus `V` as infimum over lifts is not defined).
