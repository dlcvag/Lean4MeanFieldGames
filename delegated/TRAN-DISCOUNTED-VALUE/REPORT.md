# Report: TRAN-DISCOUNTED-VALUE

## Summary

All requested definitions and theorems from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, Section 2.1 lines 108–140, Theorem 2.9 first claim line 322, and Theorem 2.6 lines 222–228 with proof lines 230–301) have been stated in `docs/proposals/TRAN-DISCOUNTED-VALUE.md` and proved in `lean/PDEBase/Control/DiscountedValue.lean` (namespace `PDEBase.Control`), with no `sorry`, no extra axioms, and no metaprogramming.

## What was stated and proved

In `lean/PDEBase/Control/DiscountedValue.lean` (matching the exact signatures in `docs/proposals/TRAN-DISCOUNTED-VALUE.md`):

1. `isControlledTrajectory_shift`: shifting a controlled trajectory `y` and control `v` by `t ≥ 0` yields a controlled trajectory starting at `y t` (`chapter2-HJ.tex`, lines 239–245).
2. `measurable_glueControl`: gluing two measurable controls `v` and `w` at time `t` yields a measurable control (`chapter2-HJ.tex`, lines 262–267).
3. `isControlledTrajectory_glue`: gluing a controlled trajectory `y₁` (from `x` with control `v`) on `[0, t]` with a controlled trajectory `y₂` (from `y₁ t` with control `w`) shifted to `[t, ∞)` yields a controlled trajectory from `x` with control `glueControl t v w` (`chapter2-HJ.tex`, lines 269–275).
4. `integrableOn_discountedCost` and `abs_discountedCost_le`: for `λ > 0`, continuous bounded running cost `|f| ≤ C`, measurable `v`, and `y` continuous on `[0, ∞)`, `s ↦ e^{-λs} f(y(s), v(s))` is integrable on `[0, ∞)` and `|discountedCost lam f y v| ≤ C / λ`.
5. `discountedValue_bddBelow` and `abs_discountedValue_le` (Theorem 2.9, first claim, `chapter2-HJ.tex`, lines 322–325): the admissible cost set is bounded below by `-C / λ` (so `sInf` is not a junk value), and under `[Nonempty V]` and trajectory existence `hex`, `|discountedValue b lam f x| ≤ C / λ`.
6. `discountedValue_dpp` (Theorem 2.6, `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines 230–301): for all `x ∈ ℝⁿ` and `t ≥ 0` (in particular `t > 0`),
   `u(x) = inf_{(v, y)} (∫₀ᵗ e^{-λs} f(y(s), v(s)) ds + e^{-λt} u(y(t)))`.

## New definitions needing owner approval

Five new definitions are introduced in `lean/PDEBase/Control/DiscountedValue.lean` (none under `Spec/` or `Interface/`):

1. `PDEBase.Control.IsControlledTrajectory`: predicate for integral solutions `y t = x + ∫ τ in 0..t, b (y τ) (v τ)` continuous on `[0, ∞)` with `IntervalIntegrable` right-hand side on `[0, t]` for all `t ≥ 0`.
2. `PDEBase.Control.glueControl`: `if s ≤ t then v s else w (s - t)`.
3. `PDEBase.Control.glueTrajectory`: `if s ≤ t then y₁ s else y₂ (s - t)`.
4. `PDEBase.Control.discountedCost`: `∫ s in Set.Ici (0 : ℝ), Real.exp (-lam * s) * f (y s) (v s)`.
5. `PDEBase.Control.discountedValue`: `sInf {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)), Measurable v ∧ IsControlledTrajectory b x v y ∧ r = discountedCost lam f y v}`.

## Explicit hypothesis for trajectory existence

`lean/PDEBase/Control/ControlledODE.lean` proves uniqueness of trajectories (`controlledODE_unique`) but not existence for controls that are only measurable in time (since Mathlib's Picard–Lindelöf theorem assumes continuity in time). Tran's book asserts existence of trajectories for measurable controls without proof (`chapter2-HJ.tex`, lines 44–72). Following the task instructions, we take trajectory existence as one explicit hypothesis `hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V), Measurable v → ∃ y, IsControlledTrajectory b x v y` in `abs_discountedValue_le` and `discountedValue_dpp`, while defining `discountedValue` canonically over all admissible `(v, y)` pairs so that the definition does not depend on `hex`.

## What Mathlib and the library already had

- `PDEBase.Control.ControlledODE`: already contains `intervalIntegrable_controlled_rhs`, `controlledODE_lipschitz_time`, `controlledODE_gronwall_initial`, and `controlledODE_unique` (none of the definitions or theorems in this packet were already present).
- Mathlib: `integrableOn_exp_mul_Ioi`, `integral_exp_mul_Ioi`, `IntervalIntegrable.comp_add_right`, `IntervalIntegrable.comp_sub_right`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_add_adjacent_intervals`, `MeasureTheory.integral_add_right_eq_self`, `exists_lt_of_csInf_lt`, `csInf_le`, `le_csInf`.

## Deviations from the book's proof

None in mathematical substance; the proof of `discountedValue_dpp` follows Tran's proof (`chapter2-HJ.tex`, lines 230–301) step by step:
- Direction `RHS ≤ LHS` (lines 231–251): shift `(v, y)` by `t`, split the integral at `t` (`discountedCost_split`), bound the tail by `u(y(t))`, and take the infimum over admissible pairs.
- Direction `LHS ≤ RHS` (lines 256–300): for any `(v, y)` and `ε > 0`, pick `(w, y₂)` starting at `y(t)` with `J(y(t), w) < u(y(t)) + ε`, glue `(v, y)` and `(w, y₂)` at `t` using `glueControl` and `glueTrajectory`, split the glued cost at `t`, take the infimum over `(v, y)`, and let `ε → 0⁺`.

Minor formalization notes:
- In `chapter2-HJ.tex` lines 264–265, the piecewise definition of `v*` writes `s ∈ [0, t]` and `s ∈ [t, ∞)` with overlap at the single point `s = t`; `glueControl` uses `s ≤ t` vs. `¬ s ≤ t` (i.e. `(t, ∞)`), which agrees almost everywhere and is unambiguous as a function.
- `discountedValue_dpp` is proved for `t ≥ 0`, which includes `t > 0` as stated in Theorem 2.6.
- Because `∀ z a, |f z a| ≤ C` together with any control `v : ℝ → V` already forces `0 ≤ C` (and `V` empty makes `BddBelow ∅` trivial), `abs_discountedCost_le`, `discountedValue_bddBelow`, `abs_discountedValue_le`, and `discountedValue_dpp` do not need a separate `0 ≤ C` hypothesis.

## Misprints found

No new substantive misprints were found in the lines covered (`chapter2-HJ.tex`, lines 108–140, 222–301, 322–325), apart from the benign endpoint overlap `s ∈ [0, t]` / `s ∈ [t, ∞)` in the piecewise display for `v*` at lines 264–265 noted above.

## What is left / uncertainties

Nothing is left unproved for this packet. Note that `discountedValue` is defined as the infimum over pairs `(v, y)` satisfying `Measurable v ∧ IsControlledTrajectory b x v y`; when `b` satisfies the Lipschitz and boundedness hypotheses of `controlledODE_unique`, `y` is uniquely determined by `(x, v)`, so this agrees identically with `inf_v J(x, v)`.

## Verification

- `lake build PDEBase.Control.DiscountedValue check_axioms`: succeeded with zero errors and zero style warnings.
- `lake exe check_axioms PDEBase.Control.DiscountedValue`: `check_axioms: OK (43 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (17069 declarations in 726 modules)`, `check_axioms: OK (13468 declarations)`, `coherence: 986 notes, 0 problems`; the pre-existing `status_edition` LaTeX Unicode warning in `Fokker-Planck-Mass-Conservation.tex` is unrelated to this packet).
