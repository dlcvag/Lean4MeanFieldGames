# Report: TRAN-PARABOLIC-WHOLE-SPACE-COMPARISON

## Summary

Formalized the maximum and comparison principles on `ℝⁿ × [0, T]` for bounded classical solutions of
viscous parabolic equations, and Step 1 of Theorem 1.25 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`thm: gradient bounds by Bernstein`, `chapter1-HJ.tex`,
statement lines 1297 to 1304, Step 1 lines 1309 to 1336), in the rigorous form of TASK.md. All
three items are proved.

Files written:
- `lean/PDEBase/Parabolic/WholeSpaceComparison.lean` (namespace `PDEBase.Parabolic`)
- `docs/proposals/TRAN-PARABOLIC-WHOLE-SPACE-COMPARISON.md`
- `delegated/TRAN-PARABOLIC-WHOLE-SPACE-COMPARISON/REPORT.md`

## What was stated and proved

Item 1 (linear maximum principle; the book has no statement):
- `whole_space_maximum_principle`: `w_t - ε Δw + b·Dw ≤ 0`, `b` bounded, `w` bounded above,
  `w(·,0) ≤ M` implies `w ≤ M`.
- `whole_space_maximum_principle_zeroth_order`: with `+ c w`, `c ≥ 0`: `w ≤ max M 0`.
- `whole_space_maximum_principle_solution`: bounded solution, `m ≤ w(·,0) ≤ M` implies `m ≤ w ≤ M`.

Item 2 (comparison, `H` Lipschitz in `p` on balls uniformly in `x`):
- `viscous_hj_comparison`: `u` sub, `v` super, both bounded with bounded gradient,
  `u(·,0) - v(·,0) ≤ M` implies `u - v ≤ M`. This is sharper than the requested `sup (u-v)⁺`,
  which is the case `M = max (sup (u-v)(·,0)) 0`.
- `viscous_hj_comparison_abs`: `sup |u-v|(t) ≤ sup |u-v|(0)` for two solutions.
- `viscous_hj_unique`: uniqueness.
- `viscous_hj_comparison_of_deriv_bounds`: the same under the book's hypothesis (`D_pH` bounded on
  `ℝⁿ × B̄(0,R)`), by the mean value inequality.

Item 3 (Step 1, no extra regularity):
- `viscous_hj_initial_barrier`: `|u(x,t) - u₀(x)| ≤ C₀ t` (barriers `u₀ ± C₀ t`, `0 < ε < 1`).
- `viscous_hj_time_translate`: `|u(x,t+h) - u(x,t)| ≤ C₀ h` for `0 ≤ h < T`, `0 ≤ t ≤ T - h`,
  by comparing `u` with its time translate.
- `viscous_hj_time_derivative_bound`: if `s ↦ u(x,s)` has derivative `d` at `t ∈ (0,T)`, `|d| ≤ C₀`.

## Proof of the maximum principle (the route chosen)

A direct argument on `ℝⁿ × [0, T]`, not a reduction to bounded cylinders. If `w > m` somewhere, then
for small `δ > 0` the function `w - δ e^{K t}(1+|x|²)`, `K = |B| + 2εn + 1`, tends to `-∞` as
`|x| → ∞` (as `w` is bounded above), so it attains its maximum on `ℝⁿ × [0,T]`, above `m`. The
maximum is not at `t = 0`. At a point with `t > 0` the first-order conditions (one-sided in `t`),
`Dw = 2δe^{Kt}x` and `D²w(eᵢ,eᵢ) ≤ 2δe^{Kt}` (library lemma
`hessian_apply_self_nonpos_of_isLocalMax`) make the left side of the inequality at least
`δ e^{Kt}(1+|x|²) > 0`, a contradiction. The core is proved with the inequality required only where
`w > m`, which gives the `c ≥ 0` version with `m = max M 0` at once. Neither the continuity of `b`
nor the continuity of the derivatives of `w` nor boundedness of `c` is used, so none is assumed.

Item 2 applies this to `w = u - v`, with `b p` built pointwise (choice) as a vector of norm at most
`max L 0` with `⟪Du - Dv, b⟫ = H(x,Du) - H(x,Dv)`; it is `0` where `Du = Dv`.

## Deviations from TASK.md and the book

- The statements do not assume `0 < n`; they hold for `n = 0` trivially.
- The continuity of the derivatives, assumed in `WeakMaximumPrinciple.lean`, is not assumed (not
  needed). Other regularity hypotheses are in the same form (`hux`, `hut`, `huc`).
- Item 2 is stated with `≤ M`, stronger than `sup (u-v)⁺`.
- Item 3 is done as TASK.md asks (time translate and barriers), not by the book's differentiation of
  the equation in `t`; this is flagged in the docstrings. The time-translate statement is on the
  horizon `T` with `t ≤ T - h`, `h < T`, because both functions must live on a common cylinder.
- `C₀` is assumed to bound `|H(x,Du₀)| + |Δu₀|` directly, so no bound of `D²u₀` is assumed beyond that.
- Gradient bounds and sub/supersolution inequalities use `gradient` and `derivWithin` on `Ioc 0 T`.

## What Mathlib or the library already had

- Whole-space maximum principle: only for the heat equation (`heat_cauchy_maximum_principle`);
  nothing with drift and zeroth-order terms. Cylinder principles exist
  (`weak_maximum_principle`, `classical_comparison`) but were not used.
- `hessian_apply_self_nonpos_of_isLocalMax` (`PDEBase/SecondOrderTest.lean`) is used. The one-sided
  time-derivative test and the second-derivative-of-a-difference lemma are private in other files
  and were restated privately (`nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn'`,
  `fderiv_fderiv_sub_apply'`).

## What is left

Nothing from items 1 to 3. Theorem 1.25 itself (the gradient bound) is not asked.

## New definitions needing owner approval

None.

## Misprints

None found in the part of the book read (lines 1285 to 1340 of `chapter1-HJ.tex`).

## Doubts

- `viscous_hj_comparison` takes `H` Lipschitz on closed balls with a constant `L` possibly negative
  (then `L ≤ 0` forces `H x` constant on balls); `max L 0` is used. This is harmless.
- The file is about 1050 lines because each statement spells out its hypotheses; no definition was
  introduced to bundle them (none is allowed).
