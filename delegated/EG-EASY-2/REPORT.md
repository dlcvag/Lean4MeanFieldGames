# Report: EG-EASY-2

## Summary

All four requested results of Evans and Gariepy, *Measure Theory and Fine Properties of Functions*
(revised ed. 2015), have been stated, proved without `sorry` or extra axioms, and documented in
`docs/proposals/EG-EASY-2.md`.

## What was stated and proved

1. **`lean/AnalysisBase/BoundedVariation/MeasureTheoreticBoundary.lean`**
   (`namespace AnalysisBase.BoundedVariation`) — **Definition 5.13, Remark, and Lemma 5.9 (p. 250):**
   - Defined `measureTheoreticInterior`, `measureTheoreticExterior`, and `measureTheoreticBoundary`
     for subsets `s : Set (EuclideanSpace ℝ (Fin n))` using closed balls `Metric.closedBall x r` and
     Lebesgue measure `volume`.
   - Proved Borel measurability of all three sets (`measurableSet_measureTheoreticExterior`,
     `measurableSet_measureTheoreticInterior`, `measurableSet_measureTheoreticBoundary`) for
     arbitrary `s ⊆ ℝ^n`, by passing to the Borel hull `toMeasurable volume s`, reducing `r → 0⁺` to
     dyadic radii `2^{-j}`, and applying `measurable_measure_prodMk_left` and
     `measurableSet_tendsto`.
   - Proved `measure_symmDiff_measureTheoreticInterior` for `NullMeasurableSet s volume`
     (`volume (symmDiff s (measureTheoreticInterior s)) = 0`) using
     `Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet`.
   - Proved companion equivalence lemmas `mem_measureTheoreticExterior_iff_div_rpow`,
     `mem_measureTheoreticInterior_iff_div_rpow` (showing dividing by `volume (closedBall x r)`
     defines the exact same sets as dividing by `ENNReal.ofReal (r ^ n)` in every dimension `n : ℕ`),
     and `mem_measureTheoreticInterior_iff_tendsto_one` (characterizing `measureTheoreticInterior s`
     as density-`1` points when `NullMeasurableSet s volume`).

2. **`lean/AnalysisBase/Lp/LipschitzLevelSets.lean`**
   (`namespace AnalysisBase.Lp`) — **Theorem 3.3(i) (p. 107):**
   - Proved `ae_hasFDerivAt_zero_of_locallyLipschitz` (and unrestricted companion
     `ae_hasFDerivAt_zero_of_eq_zero`): for `hf : LocallyLipschitz f` with
     `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`, `HasFDerivAt f 0 x` holds for
     `volume.restrict {x | f x = 0}`-a.e. `x` (avoiding bare `fderiv` so differentiability is part
     of the conclusion).

3. **`lean/AnalysisBase/Lp/ApproximateContinuity.lean`**
   (`namespace AnalysisBase.Lp`) — **Definition 1.29 and Theorem 1.37 (p. 58):**
   - Defined `ApproxContinuousAt f x : Prop := HasApproxLimit f x (f x)` on top of
     `AnalysisBase.Lp.HasApproxLimit` (`lean/AnalysisBase/Lp/ApproximateLimits.lean`).
   - Proved `ae_approxContinuousAt`: every `AEMeasurable f volume` map
     `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` is approximately continuous
     `volume`-a.e.

4. **`lean/AnalysisBase/Sobolev/BallPotentialEstimate.lean`**
   (`namespace AnalysisBase.Sobolev`) — **Lemma 4.1 (p. 164):**
   - Proved `ball_potential_estimate_c1`: for each `n : ℕ` and `1 ≤ p` (`p : ℝ`), there exists
     `C > 0` depending only on `n` and `p` such that for every `x : EuclideanSpace ℝ (Fin n)`,
     `0 < r`, `z ∈ Metric.closedBall x r`, and `f : EuclideanSpace ℝ (Fin n) → ℝ` satisfying
     `∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 f y`,
     `∫ y in Metric.closedBall x r, |f y - f z| ^ p ≤ C * r ^ ((n : ℝ) + p - 1) * ∫ y in Metric.closedBall x r, ‖fderiv ℝ f y‖ ^ p * ‖y - z‖ ^ (1 - (n : ℝ))`.
   - Proved genuine `IntegrableOn` for both Bochner integrals (`integrableOn_closedBall_riesz_rpow`
     for `n ≥ 1`, and identically `0` for `n = 0`) so neither integral defaults to `0`.

## What Mathlib and the library already had

- **Lemma 5.9:** Mathlib had Lebesgue's density theorem
  (`Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet`), measurable Borel hulls
  (`measurableSet_toMeasurable`, `Measure.measure_toMeasurable_inter_of_sfinite`), slice
  measurability (`measurable_measure_prodMk_left`), and `measurableSet_tendsto`, but did not define
  the measure-theoretic interior, exterior, or boundary of a set.
- **Theorem 3.3(i):** Mathlib had Rademacher's theorem (`LipschitzOnWith.ae_differentiableWithinAt`),
  Lebesgue density points (`Besicovitch.ae_tendsto_measure_inter_div`), and rescaled intersections
  at density-`1` points (`Measure.eventually_nonempty_inter_smul_of_density_one`), which combine
  with linear approximation (`HasFDerivAt.isLittleO`) to give the level-set vanishing theorem.
- **Theorem 1.37:** Mathlib does not currently contain Lusin's theorem for measurable functions
  (only Lusin separation for analytic sets), the library's `LP-LUSIN` packet has not landed on this
  branch, and TauCeti must not be imported outside `lean/AnalysisBase/Interface/`. Instead, Theorem
  1.37 was proved cleanly via Mathlib's `VitaliFamily.ae_tendsto_lintegral_enorm_sub_div` on
  `Besicovitch.vitaliFamily volume` applied to the countable family of bounded radial clampings of a
  Borel representative `hf.mk f` (cf. Evans–Gariepy, Remark on p. 59).
- **Lemma 4.1 vs `MorreyC1.lean`:** `AnalysisBase.Sobolev.ball_average_potential_estimate_c1` in
  `lean/AnalysisBase/Sobolev/MorreyC1.lean` proves only the `p = 1`, center-point (`z = x`) open-ball
  average bound `⨍_{B^0(x,r)} |u(y) - u(x)| dy ≤ C ∫_{B^0(x,r)} ‖Du(y)‖ ‖y - x‖^{1-n} dy`. Lemma
  4.1 in Evans–Gariepy is strictly more general in two ways: it holds for all `1 ≤ p < ∞` and for
  arbitrary basepoints `z ∈ B(x, r)` (closed ball), which is the form needed to integrate in both
  `y` and `z` when proving Poincaré's inequality on balls. It was therefore stated and proved in
  full in `BallPotentialEstimate.lean` (via segment FTC, Hölder's inequality on `(0, 1]`, affine
  dilation `w = z + t • (y - z)`, and Tonelli's theorem).

## New definitions needing the owner's approval

Kept in their library modules (not under `Spec/`):
1. `AnalysisBase.BoundedVariation.measureTheoreticInterior`
   (`lean/AnalysisBase/BoundedVariation/MeasureTheoreticBoundary.lean`)
2. `AnalysisBase.BoundedVariation.measureTheoreticExterior`
   (`lean/AnalysisBase/BoundedVariation/MeasureTheoreticBoundary.lean`)
3. `AnalysisBase.BoundedVariation.measureTheoreticBoundary`
   (`lean/AnalysisBase/BoundedVariation/MeasureTheoreticBoundary.lean`)
4. `AnalysisBase.Lp.ApproxContinuousAt`
   (`lean/AnalysisBase/Lp/ApproximateContinuity.lean`)

## What was left out

Nothing from the four assigned results was left out. Part (ii) of Theorem 3.3 was explicitly outside
the scope of this task.

## Notes on design choices / potential review points

- In `measureTheoreticInterior` and `measureTheoreticExterior`, the ratio is normalized by
  `volume (closedBall x r)` (matching `AnalysisBase.Lp.HasApproxLimit` and Mathlib's Besicovitch
  density API) rather than `ENNReal.ofReal (r ^ n)` as printed in Definition 5.13; the file proves
  (`mem_measureTheoreticInterior_iff_div_rpow`, `mem_measureTheoreticExterior_iff_div_rpow`) that
  both normalizations define the exact same sets for every `n : ℕ` and every `s ⊆ ℝ^n`.
- In `ball_potential_estimate_c1`, the `C^1(B(x, r))` hypothesis is written
  `∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 f y`, matching the library's convention in
  `MorreyC1.lean` (`ball_average_potential_estimate_c1`, `morrey_inequality_c1`,
  `ball_poincare_c1`).

## Verification

- `lake build AnalysisBase.BoundedVariation.MeasureTheoreticBoundary AnalysisBase.Lp.LipschitzLevelSets AnalysisBase.Lp.ApproximateContinuity AnalysisBase.Sobolev.BallPotentialEstimate check_axioms` — passed.
- `lake exe check_axioms AnalysisBase.BoundedVariation.MeasureTheoreticBoundary AnalysisBase.Lp.LipschitzLevelSets AnalysisBase.Lp.ApproximateContinuity AnalysisBase.Sobolev.BallPotentialEstimate` — `check_axioms: OK (64 declarations)`.
- `python3 tools/mfg.py check` — passed.
