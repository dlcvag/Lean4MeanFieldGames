# Report for `LAPLACE-METHOD`

## Summary

Completed `LAPLACE-METHOD` in `lean/AnalysisBase/Lp/LaplaceMethod.lean` (`namespace AnalysisBase.Lp`) and documented the proposed note and exact Lean signatures in `docs/proposals/LAPLACE-METHOD.md`.

## What Was Stated and Proved

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §4.5.2, Lemma (Asymptotics), printed p. 217 (PDF p. 233; offset +16).

Because the argument uses only properness of closed balls, positivity and finiteness of Lebesgue measure on open balls, and integrability of Gaussian majorants, the lemma goes through unchanged on `EuclideanSpace ℝ (Fin n)` for arbitrary `n : ℕ` (including `n = 0`). Both the general `EuclideanSpace ℝ (Fin n)` theorems and the direct one-dimensional `ℝ → ℝ` specializations were stated and proved without `sorry` or extra axioms:

1. **`AnalysisBase.Lp.tendsto_laplace_method`** (proposed note `Laplace-Method`): for continuous `k, l : EuclideanSpace ℝ (Fin n) → ℝ` such that `l` grows at most linearly (`∃ A B : ℝ, ∀ y, |l y| ≤ A * ‖y‖ + B`), `k` grows at least quadratically (`∃ c > 0, ∃ C : ℝ, ∀ y, c * ‖y‖ ^ 2 - C ≤ k y`), and `y₀` is the unique global minimum point of `k` (`∀ y, y ≠ y₀ → k y₀ < k y`),
   $$\lim_{\varepsilon \to 0^+} \frac{\int_{\mathbb{R}^n} l(y) e^{-k(y)/\varepsilon}\,dy}{\int_{\mathbb{R}^n} e^{-k(y)/\varepsilon}\,dy} = l(y_0)$$
   along `𝓝[>] 0`.
2. **Explicit non-vacuity theorems on `EuclideanSpace ℝ (Fin n)`:**
   - `AnalysisBase.Lp.integrable_exp_neg_div_of_quadratic_growth`: `Integrable (fun y => Real.exp (-k y / ε))` for every `ε > 0`.
   - `AnalysisBase.Lp.integral_exp_neg_div_pos_of_quadratic_growth`: `0 < ∫ y, Real.exp (-k y / ε)` for every `ε > 0` (the denominator is never zero).
   - `AnalysisBase.Lp.integrable_mul_exp_neg_div_of_linear_quadratic_growth`: `Integrable (fun y => l y * Real.exp (-k y / ε))` for every `ε > 0`.
3. **One-dimensional specializations on `ℝ`:**
   - `AnalysisBase.Lp.tendsto_laplace_method_real` (optional separate note `Laplace-Method-Real`),
   - `AnalysisBase.Lp.integrable_exp_neg_div_of_quadratic_growth_real`,
   - `AnalysisBase.Lp.integral_exp_neg_div_pos_of_quadratic_growth_real`,
   - `AnalysisBase.Lp.integrable_mul_exp_neg_div_of_linear_quadratic_growth_real`,
   proved by transporting `EuclideanSpace ℝ (Fin 1)` to `ℝ` via the measure-preserving isometry `euc1ToReal`.

### Differences from the Source's Wording and Non-Vacuity Notes

- **Limit filter `𝓝[>] 0`:** Evans writes $\lim_{\varepsilon \to 0}$ on p. 217, where $\varepsilon > 0$ is the viscosity parameter from (20)–(21) on p. 216 (and (25) explicitly assumes $\varepsilon > 0$). For $\varepsilon < 0$, e.g. $k(y) = y^2$ and $l(y) = 1$, $e^{-y^2/\varepsilon}$ is not integrable on $\mathbb{R}$, so Mathlib's Bochner integrals evaluate to `0 / 0 = 0 ≠ 1 = l(0)`.
- **Quadratic lower growth of `k` and linear upper growth of `l`:** Evans states that $l$ grows at most linearly and $k$ grows at least quadratically. Including the additive constant $-C$ in `c * ‖y‖ ^ 2 - C ≤ k y` (`0 < c`) is necessary even for shifted quadratics `(y - y₀)^2` ($y_0 \ne 0$) and for the Burgers kernel $K(x, y, t) = \frac{|x - y|^2}{2t} + h(y)$ with Lipschitz $h$ in (22), and for continuous $k$ on $\mathbb{R}^n$ it is equivalent to `∃ c' > 0, ∃ R, ∀ y, R ≤ ‖y‖ → c' * ‖y‖ ^ 2 ≤ k y`. Together with continuity and `|l y| ≤ A * ‖y‖ + B`, these hypotheses guarantee integrability of both integrands and strict positivity of the denominator for **every** `ε > 0` (whereas mere $k(y) \to +\infty$, such as $k(y) = \log(1 + \log(1 + y^2))$, fails integrability for all $\varepsilon > 0$).

## What Mathlib or the Library Already Had

- Neither Mathlib nor `lean/` contained Laplace's method or exponential-integral concentration asymptotics.
- Reused from Mathlib:
  - `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace` (via `Complex.reCLM.integrable_comp`) for Gaussian integrability of `y ↦ Real.exp (-b * ‖y‖ ^ 2)` on `EuclideanSpace ℝ (Fin n)` for `b > 0`.
  - `MeasureTheory.integral_pos_of_integrable_nonneg_nonzero` for strict positivity of `∫ y, Real.exp (-k y / ε)`.
  - `IsCompact.exists_isMinOn` on `closedBall 0 R \ ball y₀ δ` for the strict energy gap away from `ball y₀ δ`.
  - `volume_preserving_funUnique (Fin 1) ℝ` and `PiLp.volume_preserving_ofLp (Fin 1)` for the 1D bridge to `ℝ`.

## What Is Left

Nothing from this task was left unproved.

## New Definitions Needing Owner Approval

None. No new public definitions were introduced (`euc1ToReal` is `private` to `lean/AnalysisBase/Lp/LaplaceMethod.lean`).

## Uncertainties / Design Choices for Review

- Both the $n$-dimensional theorem `tendsto_laplace_method` (proposed note `Laplace-Method`) and the literal 1D theorem `tendsto_laplace_method_real` (optional note `Laplace-Method-Real`), as well as the explicit integrability and denominator-positivity lemmas, are included in `docs/proposals/LAPLACE-METHOD.md` with exact signatures so the owner can choose whether to track only `Laplace-Method` in the vault or also `Laplace-Method-Real`.

## Verification

Ran sequentially in `~/WorkLocal/lean4mfg/delegated/LAPLACE-METHOD`:

- `lake build AnalysisBase.Lp.LaplaceMethod check_axioms` — passed (0 errors, 0 tactic warnings).
- `lake exe check_axioms AnalysisBase.Lp.LaplaceMethod` — `check_axioms: OK (25 declarations)`.
- `python3 tools/mfg.py check` — passed (`check_replay: OK (9767 declarations in 422 modules)`, `check_axioms: OK (8928 declarations)`, `coherence: 440 notes, 0 problems`).
