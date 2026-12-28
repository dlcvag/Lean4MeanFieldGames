# EG-APPROX-DIFFERENTIABILITY — Report

## Summary of what was stated and proved

All code is in `lean/AnalysisBase/Lp/ApproximateDifferentiability.lean` (`namespace AnalysisBase.Lp`),
with exact matching signatures and proposed note names in
`docs/proposals/EG-APPROX-DIFFERENTIABILITY.md`.

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015),
Section 6.1.3 (Definition 6.1 and Theorem 6.3, printed pp. 262–263; PDF pp. 278–279).

1. **Definitions (Definition 6.1, p. 262):**
   - `AnalysisBase.Lp.HasApproxFDerivAt f L x`: `L : EuclideanSpace ℝ (Fin n) →L[ℝ]
     EuclideanSpace ℝ (Fin m)` is an approximate derivative of
     `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` at `x`, stated without division by
     zero as Lebesgue density `0` at `x` (with respect to closed balls `Metric.closedBall x r`) of
     `{y | ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖}` for every `ε > 0` (equation `(⋆)` on p. 262).
   - `AnalysisBase.Lp.ApproxDifferentiableAt f x`: `∃ L, HasApproxFDerivAt f L x`.

2. **Theorem 6.3 (pp. 262–263):**
   - **First assertion — Uniqueness (`AnalysisBase.Lp.HasApproxFDerivAt.unique`):** if
     `HasApproxFDerivAt f L x` and `HasApproxFDerivAt f L' x`, then `L = L'` (for arbitrary
     `f : ℝ^n → ℝ^m`, with no measurability assumption, in all dimensions `n, m : ℕ`).
   - **Second assertion — Approximate derivative on `{f = 0}`:** Theorem 6.3 also states
     `"and, in particular, ap Df = 0 ℒⁿ-a.e. on {f = 0}"` (used in Theorem 6.13, p. 285; omitted
     from the brief summary in `paper_registry/inventory/EvansGariepy2015-map.csv`). Both
     mathematical facets are proved:
     - `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_nullMeasurableSet`: if
       `NullMeasurableSet {x | f x = 0} volume`, then `HasApproxFDerivAt f 0 x` holds for
       `volume.restrict {x | f x = 0}`-a.e. `x` (non-vacuously asserting both approximate
       differentiability and zero approximate derivative).
     - `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero` (and unrestricted companion
       `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_eq_zero`): specialization to `ℒⁿ`-measurable
       maps (`AEMeasurable f volume`).
     - `AnalysisBase.Lp.ae_eq_zero_of_hasApproxFDerivAt`: unconditionally for arbitrary
       `f : ℝ^n → ℝ^m` (requiring no measurability of `f` or `{f = 0}`), for `volume`-a.e. `x` with
       `f x = 0`, any approximate derivative `L` of `f` at `x` satisfies `L = 0`.

3. **Equivalence and compatibility companions:**
   - `AnalysisBase.Lp.hasApproxFDerivAt_iff_hasApproxLimit`: `HasApproxFDerivAt f L x` is equivalent
     to `AnalysisBase.Lp.HasApproxLimit (fun y => if y = x then 0 else
     ‖y - x‖⁻¹ • (f y - f x - L (y - x))) x 0`, where `‖y - x‖⁻¹` is evaluated only for `y ≠ x`
     (no division by `0`), valid for all `n, m : ℕ` including `n = 0`.
   - `AnalysisBase.Lp.HasApproxFDerivAt.approxDifferentiableAt`: `HasApproxFDerivAt f L x →
     ApproxDifferentiableAt f x`.
   - `AnalysisBase.Lp.HasFDerivAt.hasApproxFDerivAt`: classical Fréchet differentiability
     `HasFDerivAt f L x` implies `HasApproxFDerivAt f L x`.
   - `AnalysisBase.Lp.HasApproxFDerivAt.approxContinuousAt`: `HasApproxFDerivAt f L x` implies
     `AnalysisBase.Lp.ApproxContinuousAt f x`.

## What Mathlib or the library already had

- **Library (`lean/AnalysisBase/Lp/`):**
  - `AnalysisBase.Lp.HasApproxLimit` and `AnalysisBase.Lp.HasApproxLimit.unique` in
    `lean/AnalysisBase/Lp/ApproximateLimits.lean` (Definition 1.27 and Theorem 1.36, pp. 56–57).
  - `AnalysisBase.Lp.ApproxContinuousAt` and `AnalysisBase.Lp.ae_approxContinuousAt` in
    `lean/AnalysisBase/Lp/ApproximateContinuity.lean` (Definition 1.29 and Theorem 1.37, p. 58).
  - `AnalysisBase.Lp.ae_hasFDerivAt_zero_of_locallyLipschitz` in
    `lean/AnalysisBase/Lp/LipschitzLevelSets.lean` (Theorem 3.3(i), p. 107, classical Fréchet
    analogue for locally Lipschitz maps).
- **Mathlib / TauCeti:** Neither Mathlib nor TauCeti defines approximate differentiability or proves
  Theorem 6.3. Our proofs use Mathlib's Haar-measure ball scaling
  (`Measure.addHaar_closedBall'`), Lebesgue density theorem (`Besicovitch.ae_tendsto_measure_inter_div`
  and `Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet`), and rescaled-set density transfer
  (`Measure.tendsto_addHaar_inter_smul_one_of_density_one` and
  `Measure.tendsto_addHaar_inter_smul_zero_of_density_zero`).

## Findings on mathematical fidelity

- **Avoiding division by zero and `n = 0`:** Defining `HasApproxFDerivAt` via strict inequality
  `ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖` avoids relying on `0 / 0 = 0` at `y = x` and excludes
  `y = x` automatically (`0 < 0` is false). By contrast, an unpunctured non-strict inequality
  `ε * ‖y - x‖ ≤ ‖f y - f x - L (y - x)‖` would include `y = x` and fail at `n = 0` (where
  `volume ({x} : Set (EuclideanSpace ℝ (Fin 0))) = 1`), making even `f = 0` fail approximate
  differentiability. With strict `<` (equivalently `HasApproxLimit` on the punctured quotient),
  every `n : ℕ` behaves uniformly.
- **Measurability requirement for almost-everywhere existence on `{f = 0}`:** Without a junk-valued
  `approxFDeriv` defaulting to `0`, asserting `HasApproxFDerivAt f 0 x` `ℒⁿ`-a.e. on `{f = 0}`
  requires `{f = 0}` to be `ℒⁿ`-measurable. **Counterexample without measurability:** let
  `V ⊆ [0, 1] ⊆ ℝ` be a Vitali set (`0 < volume V`, every measurable subset of `V` has measure `0`),
  and let `f := Vᶜ.indicator 1 : ℝ → ℝ`. Then `{f = 0} = V` has positive outer measure, yet for
  every `x ∈ V` and `0 < r < 1`, every measurable cover `U ⊇ closedBall x r \ V` has
  `closedBall x r \ U ⊆ V` measurable and hence null, so `volume (closedBall x r \ V) =
  volume (closedBall x r) = 2r`. Since `1 * ‖y - x‖ ≤ r < 1 = ‖f y - f x‖` on `closedBall x r \ V`,
  the density ratio at `ε = 1` equals `1` for all `0 < r < 1`, so `HasApproxFDerivAt f 0 x` fails at
  every `x ∈ V`. Under `NullMeasurableSet {x | f x = 0} volume` (and hence for every
  `AEMeasurable f volume`), `HasApproxFDerivAt f 0 x` holds `ℒⁿ`-a.e. on `{f = 0}`, while
  unconditional locality (`HasApproxFDerivAt f L x → L = 0` `ℒⁿ`-a.e. on `{f = 0}`) holds for
  arbitrary `f` with no measurability assumption (`ae_eq_zero_of_hasApproxFDerivAt`).

## What is left

Nothing from this task was left out. (Theorem 6.4 on pp. 263–264, `BV_loc` approximate
differentiability `ℒⁿ`-a.e., belongs to a separate downstream result.)

## New public definitions needing the owner's approval

Both live in `lean/AnalysisBase/Lp/ApproximateDifferentiability.lean` (not under `Spec/`):
- `AnalysisBase.Lp.HasApproxFDerivAt`
- `AnalysisBase.Lp.ApproxDifferentiableAt`

## Uncertainties

- Whether a total `noncomputable def approxFDeriv` (defaulting to `0` where `¬ ApproxDifferentiableAt f x`,
  representing the book's notation `ap Df(x)`) will eventually be wanted alongside
  `HasApproxFDerivAt`: following `ApproximateLimits.lean` (which defines `HasApproxLimit` without a
  `0`-defaulting `approxLimit`) and the non-vacuity rule in `AGENTS.md`, we omitted a junk-defaulting
  function and stated all theorems with `HasApproxFDerivAt`.

## Verification

- `lake build AnalysisBase.Lp.ApproximateDifferentiability check_axioms` — passed.
- `lake exe check_axioms AnalysisBase.Lp.ApproximateDifferentiability` — `check_axioms: OK (61 declarations)`.
- `python3 tools/mfg.py check` — passed (`check_replay: OK (6876 declarations in 273 modules)`,
  `check_axioms: OK (6876 declarations)`, `coherence: 430 notes, 0 problems`).
