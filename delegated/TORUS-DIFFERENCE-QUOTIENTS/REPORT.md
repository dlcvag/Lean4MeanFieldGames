# Report: `TORUS-DIFFERENCE-QUOTIENTS`

## What I Did

1. **Checked Sources and Formulated Exact Lean 4 Statements (`docs/proposals/TORUS-DIFFERENCE-QUOTIENTS.md`):**
   - Inspected Evans, *Partial Differential Equations*, second edition (`Evans2010.pdf`, §5.8.2, Theorem 3, printed pp. 292–293, PDF pp. 307–308) and Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`Brezis2011.pdf`, Proposition 9.3, printed pp. 267–268, PDF pp. 282–283; Proposition 8.3, printed p. 206, PDF p. 221).
   - Proposed the three results in `namespace AnalysisBase.Sobolev` using only `Mathlib` and `AnalysisBase.Spec.Sobolev.Torus` (`torusMeasure`, `torusQuotient`, `Torus.W1p`, `Torus.value`, `Torus.gradient`), with translations stated on representatives via `eLpNorm` and `torusQuotient d`:
     - `Torus-Difference-Quotient-Criterion` (`torus_differenceQuotient_criterion`): for `1 < p < ∞`, `u : Lp ℝ p (torusMeasure d)`, and `0 ≤ C`, uniform coordinate difference-quotient bounds `eLpNorm (fun x => u (x + torusQuotient d (h • EuclideanSpace.single i 1)) - u x) p (torusMeasure d) ≤ ENNReal.ofReal (C * |h|)` yield `v : Torus.W1p d p` with `Torus.value v = u` and `∀ i, ‖Torus.gradient i v‖ ≤ C`.
     - `Torus-Difference-Quotient-Tendsto` (`torus_differenceQuotient_tendsto`): for `1 ≤ p < ∞`, `u : Torus.W1p d p`, and `i : Fin d`, the `Lᵖ` distance `eLpNorm (fun x => (Torus.value u (x + torusQuotient d (h • EuclideanSpace.single i 1)) - Torus.value u x) / h - Torus.gradient i u x) p (torusMeasure d)` converges to `0` along `𝓝[≠] 0`.
     - `Torus-Sobolev-Iff-Translation-Lipschitz` (`torus_sobolev_iff_translation_lipschitz`): for `1 < p < ∞` and `u : Lp ℝ p (torusMeasure d)`, `(∃ v : Torus.W1p d p, Torus.value v = u)` holds if and only if `∃ C : ℝ, 0 ≤ C ∧ ∀ h : EuclideanSpace ℝ (Fin d), eLpNorm (fun x => u (x + torusQuotient d h) - u x) p (torusMeasure d) ≤ ENNReal.ofReal (C * ‖h‖)`.

2. **Proved All Three Results (`lean/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean`):**
   - Proved a private copy of the forward translation estimate `dq_norm_torusTranslate_value_sub_le` for `1 ≤ p < ∞`.
   - Proved a uniform first-order Taylor bound `smooth_toTorus_diffQuot_sub_deriv_le` for smooth periodic functions using global boundedness of second coordinate derivatives on the torus and two applications of `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.
   - Proved `torus_differenceQuotient_criterion` using discrete integration by parts on the torus (`diffQuotLp_testPairing_eq`), weak sequential compactness in `Lp ℝ p (torusMeasure d)` (`AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp`), Hahn–Banach norm lower semicontinuity (`norm_le_of_weak_tendsto`), and `Torus.hasWeakDeriv_of_integral_eq`.
   - Proved `torus_differenceQuotient_tendsto` for all `1 ≤ p < ∞` by combining the uniform `Lᵖ` operator bound on difference quotients with smooth density (`TorusDensity.exists_smooth_norm_sub_lt`) and the smooth Taylor estimate.
   - Proved `torus_sobolev_iff_translation_lipschitz` from the forward translation estimate and `torus_differenceQuotient_criterion`.

## What I Am Unsure Of

- Nothing; all statements and proofs compile cleanly and pass `check_axioms` and `mfg.py check`.

## What Surprised Me

- Two potential formalization pitfalls with totalized operations had to be guarded explicitly in the statements:
  1. `ENNReal.ofReal` truncates negative real numbers to `0`, so without `0 ≤ C` in `torus_differenceQuotient_criterion`, `C = -1` and `u = 0` would satisfy `eLpNorm ... ≤ ENNReal.ofReal (C * |h|) = 0` while falsifying `‖Torus.gradient i v‖ ≤ C` in positive dimension.
  2. Division by `0` in `ℝ` returns `0`, so in `torus_differenceQuotient_tendsto` the limit as `h → 0` must use the punctured neighborhood filter `𝓝[≠] 0` rather than `𝓝 0`.
