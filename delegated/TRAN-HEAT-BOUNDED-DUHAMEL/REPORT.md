# REPORT: TRAN-HEAT-BOUNDED-DUHAMEL

Branch `work/TRAN-HEAT-BOUNDED-DUHAMEL`. File: `lean/PDEBase/Parabolic/HeatBoundedDuhamel.lean` (about 720
lines, compiles with `lean` against the main checkout's build, no `sorry`). Proposals:
`docs/proposals/TRAN-HEAT-BOUNDED-DUHAMEL.md`.

## What was followed
No book proves these in this form. The Lean follows the TASK's plan (kernel gradient integrable, derivative falls on `f`),
and the library's `heatCauchy` at time `s = ε t` (no second kernel). Every bound is stated at `s = ε t`.

## Proved
- Item 1: `heatCauchy_norm_le` (`‖S g‖ ≤ M`), `heatCauchy_fderiv_norm_le` (`c₁ = 2^{n/2}`, `‖D S g‖ ≤ c₁ s^{-1/2} M`),
  `heatCauchy_fderiv_fderiv_norm_le` (`c₂ = 5·2^{n/2}/2`, `‖D² S g‖ ≤ c₂ s^{-1} M`, with the Hessian existing). Pointwise, uniform in `x`;
  helper `norm_fderiv_fderiv_heatKernel_le` (new `L¹`-type pointwise bound on `D²Φ`), `hasFDerivAt_integral_smul_kernel`
  (differentiation under the convolution against a kernel dominated by `Φ`). Smoothness is `heatCauchy_contDiffOn`.
- Item 2: `fderiv_heatCauchy_eq` (`D S g = S Dg`, `‖D S g‖ ≤ sup‖Dg‖`), `fderiv_fderiv_heatCauchy_norm_le` (`‖D² S g‖ ≤ sup‖D²g‖`),
  `heatCauchy_sub_le_of_uniformContinuous` (uniform convergence as `s → 0⁺`, with an explicit `δ`-form).
- Item 4: `heat_viscous_uniqueness`: two bounded classical solutions of `u_t - ε Δu = f` on `ℝⁿ × [0,T]` with the same initial value
  agree (by `heat_cauchy_uniqueness` after the change of time `t ↦ ε t`). Needs `n > 0`, as the library theorem does.

## Not done: item 3 (Duhamel for bounded forcing)
Not started in Lean: the file is already ~720 lines, only one file is allowed, and item 3 needs about 1500 lines and many builds
(the build slot was contended for hours, each compile took 30 minutes or more). Plan, for a follow-up packet in its own file
(`HeatBoundedDuhamelForcing.lean`):
1. `v(x,t) = ∫₀ᵗ S(t-s) f_s (x) ds`, with `f` extended to all times by clamping, so the integrand is bounded and continuous.
   Joint continuity of `(x,t,s) ↦ S(ε(t-s)) f_s (x)` by dominated convergence (kernel form of `heatCauchy_eq_integral_sub`).
2. `Dv = ∫ D S f_s ds`, `D²v = ∫ D S(Df_s) ds` by `hasFDerivAt_integral_smul_kernel`/`fderiv_heatCauchy_eq` and
   `hasFDerivAt_integral_of_dominated_of_fderiv_le` on `(0,t)` with the integrable bound `c₁ (ε(t-s))^{-1/2}`;
   the three bounds follow from `∫₀ᵗ (ε(t-s))^{-1/2} ds = 2 (t/ε)^{1/2}`. `sup|v| ≤ t sup|f|` and `v → 0` are immediate.
3. Time derivative without `f_t`: show `v(x,t) = ∫₀ᵗ (f + εΔv)(x,σ) dσ` (Fubini on the triangle and the fundamental theorem in `σ`
   for `S(ε(σ-s)) f_s`, using `∂_s S = εΔ S` and `S(τ) f_s → f_s`), so `v_t = f + εΔv` is continuous and the equation holds.
   This avoids the singular Leibniz rule at `s = t`.

## Deviations, new definitions, misprints
- New definition (needs the owner's approval): `structure IsHeatRegular T u` (a `Prop`: the regularity class of `heat_cauchy_uniqueness`).
- Item 4 is stated as uniqueness of two solutions, not "equals `S g + v`", because `v` is item 3. Once item 3 exists, `S g + v` is one such solution.
- Constants: `c₁ = 2^{n/2}` (the library's), `c₂ = 5·2^{n/2}/2` (not sharp). Item 3's bounds with these constants are as in TASK.md.
- No misprint found. No doubt about the statements; `M` bounds are `‖g y‖ ≤ M` for all `y`.

## Checks
Compiled with `lean` (via the slot) against main's build: no errors, no `sorry`. `check_axioms` was run on a temporary copy (see the final reply). `mfg.py check` was not run, as instructed.
