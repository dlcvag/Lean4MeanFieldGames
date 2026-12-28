# LP-MINKOWSKI: Porting Report

## Verification Status

All required checks pass on Lean/Mathlib `v4.35.0`:

- `lake build AnalysisBase.Lp.MinkowskiIntegral` — **passed** (0 errors, 0 linter warnings under `weak.linter.mathlibStandardSet = true`).
- `lake build Challenges.AnalysisBase.Lp.MinkowskiIntegral check_challenge check_axioms` — **passed**.
- `lake exe check_challenge Challenges/AnalysisBase/Lp/MinkowskiIntegral.json` — **passed** (`PASS AnalysisBase.Lp.lintegral_Lp_lintegral_le`).
- `lake exe check_axioms AnalysisBase.Lp.MinkowskiIntegral` — **passed** (`check_axioms: OK (3 declarations)`).

## Mathlib Replacements & Proof Simplifications

Parametric Minkowski's integral inequality (`lintegral_Lp_lintegral_le`) is still absent from Mathlib `v4.35.0` (which only has finite/countable-sum versions such as `ENNReal.lintegral_Lp_add_le`), so the theorem itself was ported and substantially refactored using Mathlib `v4.35.0` lemmas:

1. **Hölder step (`ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow`):** Replaced the manual slice-wise `ENNReal.lintegral_mul_le_Lp_mul_Lq` calculation and manual `(p - 1) * q = p` exponent algebra (`lines 87, 120–138` of the source) with a single direct call to `ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow`.
2. **Conjugate exponent construction (`Real.HolderConjugate.conjExponent`):** Replaced two duplicated 12-line `field_simp; linarith` blocks (`lines 76–86` and `172–182` of the source) with `Real.HolderConjugate.conjExponent hp1`.
3. **Product-set indicator truncation (`Set.indicator` on `Aμ N ×ˢ Aν N` + `lintegral_indicator_const`):** Replaced the triple product `((F x y) ⊓ N) * (Aμ N).indicator 1 x * (Aν N).indicator 1 y` with `(Aμ N ×ˢ Aν N).indicator (fun z => F z.1 z.2 ⊓ N) (x, y)`, collapsing ~130 lines of indicator-product measurability, monotonicity, pointwise limit (`Filter.Tendsto.min`), and finiteness calculations into ~45 lines using `lintegral_indicator_const`.
4. **Multiplicative cancellation (`ENNReal.mul_le_mul_iff_left`):** Replaced two duplicated 25-line `ℝ≥0∞`-division blocks (`ENNReal.div_le_iff`, `ENNReal.div_self`, `mul_div_assoc`) with a single 15-line private helper `rpow_one_div_le_of_le_mul_rpow` cancelling `* I ^ (1 / q)` directly.

## Line Counts & What Broke Against Mathlib `v4.35.0`

- **Original source (`delegated/LP-MINKOWSKI/source/MinkowskiIntegral.lean`):** **482 lines**
- **Refactored solution (`lean/AnalysisBase/Lp/MinkowskiIntegral.lean`):** **161 lines** (67% reduction)

Testing the unrefactored `v4.29.0` source directly against Lean/Mathlib `v4.35.0` surfaced five breakages and two warnings:

1. **`import LpSpaces.LpOnSet`:** Local wrapper dependency dropped in favor of `import Mathlib` (nothing from `LpOnSet` was used).
2. **`zero_le _` (4 errors):** `zero_le`'s argument changed from explicit `(a)` to implicit `{a}`, causing `"Function expected at zero_le"` wherever `zero_le _` was applied.
3. **`mul_le_mul_right'` (1 error):** Removed/renamed in `Algebra.Order.Monoid` (`Unknown identifier 'mul_le_mul_right''`).
4. **`simpa [inf_top_eq] using (continuous_min.tendsto ...).comp hprod` (1 error):** `simpa` no longer unfolds `Function.comp` (`∘`) automatically, leaving a type mismatch between `((fun p => min p.1 p.2) ∘ ...)` and `fun N => min (F x y) ↑N`; replaced cleanly by `Tendsto.min`.
5. **Warnings:** `push_neg` is deprecated in `v4.35.0` in favor of `push Not`, and `simp [setLIntegral_one]` triggered `linter.unusedSimpArgs`.

## Observations & Potential Further Improvements

- **Unifying the finite and infinite `I` cases:** The biggest structural surprise in the source proof was that it proved the `I = ⊤` truncation argument *by contradiction* (assuming `R < ⊤` and `I = ⊤`, proving `I_N ≤ R ^ p`, and passing to the limit) and *then* repeated the `I ^ (1 / q)` cancellation separately for `0 < I < ⊤`, alongside outer `by_cases` splits on `R = ⊤` and `I = 0`. Because the truncated integrals `I_N` always satisfy `I_N < ⊤`, `I_N ^ (1 / p) ≤ R_N ≤ R`, and `I_N ^ (1 / p) → I ^ (1 / p)` unconditionally, passing to the limit via `le_of_tendsto'` proves `I ^ (1 / p) ≤ R` in **one unified pass** across `R = ⊤`, `I = 0`, `0 < I < ⊤`, and `I = ⊤` with zero outer case splits.
- **`[SFinite]` generalization (not needed here, noted for upstreaming):** Although the source docstring mentioned `[SFinite μ] [SFinite ν]`, both the challenge and the proof use `[SigmaFinite μ] [SigmaFinite ν]` (for `spanningSets` in the truncation step; Tonelli `lintegral_lintegral_swap` works for `[SFinite]`). Since `[SigmaFinite]` can be reduced from `[SFinite]` via `sum` decomposition (`sfiniteSeq`), an upstream Mathlib PR could eventually generalize `[SigmaFinite]` to `[SFinite]`.

## Unfinished Items

None — everything is complete and verified.
