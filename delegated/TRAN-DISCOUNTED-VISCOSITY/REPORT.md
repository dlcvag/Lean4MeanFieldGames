# Report: `TRAN-DISCOUNTED-VISCOSITY`

## Summary

Formalized Theorem 2.11 (`thm: Static Hamilton--Jacobi equation for the value function`,
`chapter2-HJ.tex`, lines 360–465) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, in `lean/PDEBase/Control/DiscountedViscosity.lean` (namespace `PDEBase.Control`),
together with the proposal in `docs/proposals/TRAN-DISCOUNTED-VISCOSITY.md`.

## What was stated and proved

In `lean/PDEBase/Control/DiscountedViscosity.lean` (675 lines, zero `sorry`, zero new axioms):

1. `PDEBase.Control.uniformContinuous_discountedValue`: Under the standing hypotheses of Tran
   Section 2.1, `discountedValue b lam f` is uniformly continuous on `ℝⁿ`.
2. `PDEBase.Control.continuous_discountedValue`: Continuity of `discountedValue b lam f` on `ℝⁿ`
   (immediate corollary of `uniformContinuous_discountedValue`), used to invoke the test-function
   characterization of static viscosity solutions.
3. `PDEBase.Control.discountedValue_isStaticViscositySolution` (Tran Theorem 2.11):
   `discountedValue b lam f` is a static viscosity solution (`IsStaticViscositySolution Set.univ`)
   of `λ u(x) + H(x, Du(x)) = 0` on `ℝⁿ`, where `H = controlHamiltonian b f`.

### Auxiliary private lemmas

- `exists_isControlledTrajectory`: packages `controlledODE_exists` and
  `intervalIntegrable_controlled_rhs` to discharge the trajectory-existence hypothesis `hex` of
  `discountedValue_dpp` and `abs_discountedValue_le`.
- `integrableOn_exp_neg_mul_Ici`: integrability and exact value `e^{-λ T} / λ` of
  `∫ s in Ici T, e^{-λ s}` for `λ > 0`.
- `continuous_gradient_of_contDiff`: continuity of `gradient φ` for `ContDiff ℝ 1 φ`.
- `discounted_test_ftc`: fundamental theorem of calculus for `s ↦ e^{-λ s} φ(y(s))` along any
  controlled trajectory `(v, y)` (with merely measurable control `v`) and any globally `C¹` test
  function `φ`, proved via `LipschitzOnWith.absolutelyContinuousOnInterval`,
  `ContDiffOn.exists_lipschitzOnWith`, `IntervalIntegrable.ae_hasDerivAt_integral`, and
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`.

## Reuse of existing modules

- `PDEBase.Control.DiscountedValue`: `IsControlledTrajectory`, `discountedCost`,
  `discountedValue`, `integrableOn_discountedCost`, `discountedValue_bddBelow`,
  `abs_discountedValue_le`, `discountedValue_dpp`.
- `PDEBase.Control.ControlledODE`: `intervalIntegrable_controlled_rhs`,
  `controlledODE_lipschitz_time`, `controlledODE_gronwall_initial`.
- `PDEBase.Control.ControlledODEExistence`: `controlledODE_exists` (discharging `hex`).
- `PDEBase.Control.ControlHamiltonian`: `controlHamiltonian`,
  `bddAbove_controlHamiltonian_family`, `continuous_controlHamiltonian`.
- `PDEBase.HamiltonJacobi.StaticViscosityTest`: `isStaticViscositySolution_iff_contDiff`.
  (Note: `TASK.md` referred to `StaticTestFunctions.lean`; in this repository the module is
  `lean/PDEBase/HamiltonJacobi/StaticViscosityTest.lean`.)

## Hypotheses and new definitions

- **Hypotheses:** `[Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]`,
  `hlam : 0 < lam`, `hb_cont : Continuous (Function.uncurry b)`, `hb_bound : ∀ z a, ‖b z a‖ ≤ C`,
  `hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖`,
  `hf_cont : Continuous (Function.uncurry f)`, `hf_bound : ∀ z a, |f z a| ≤ C`,
  `hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖`. These match the standing assumptions
  of Tran Section 2.1 (`chapter2-HJ.tex`, lines 51–64, 108–125).
- **New definitions:** None.

## Verification

1. Build and axiom check (via `with-slot`):
   ```
   lake build PDEBase.Control.DiscountedViscosity && lake exe check_axioms PDEBase.Control.DiscountedViscosity
   ```
   Output:
   ```
   Build completed successfully (9060 jobs).
   check_axioms: OK (168 declarations)
   ```
   Zero style warnings (only the repo-wide `import Mathlib` module-system notice).

2. Full repository check:
   ```
   python3 tools/mfg.py check
   ```
   Exit code `0`:
   ```
   check_replay: OK (22911 declarations in 1036 modules), in 246 s
   check_axioms: OK (18198 declarations)
   coherence: 986 notes, 0 problems
   ```
