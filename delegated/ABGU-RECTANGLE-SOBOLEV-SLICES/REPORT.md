# Report: ABGU-RECTANGLE-SOBOLEV-SLICES

## What Was Stated and Proved

Created [RectangleZeroSlices.lean](~/WorkLocal/lean4mfg/delegated/ABGU-RECTANGLE-SOBOLEV-SLICES/lean/AnalysisBase/Sobolev/RectangleZeroSlices.lean) (`AnalysisBase.Sobolev.RectangleZeroSlices`), proving all four groups of results for `RectW1p0 hab hcd q` on an open rectangle $\Omega = (a, b) \times (c, d)$ ($a < b$, $c < d$, $1 \le q \le \infty$) without `sorry` or extra axioms:

1. **Slice Fundamental Theorem of Calculus (Result 1):**
   - `RectW1p0.ae_slice_integral_snd`: for a.e. $t \in (a, b)$, $y \mapsto u_x(t, y)$ is integrable on $(c, d)$ and for a.e. $x \in (c, d)$, $u(t, x) = \int_c^x u_x(t, y)\,dy = -\int_x^d u_x(t, y)\,dy$.
   - `RectW1p0.ae_slice_integral_fst`: symmetric $t$-slice counterpart ($u(t, x) = \int_a^t u_t(s, x)\,ds = -\int_t^b u_t(s, x)\,ds$).
2. **Poincaré inequalities in $L^q$ and $L^1$ (Result 2):**
   - `RectW1p0.norm_valueMap_le_mul_norm_derivSndMap` and `RectW1p0.norm_valueMap_le_mul_norm_derivFstMap`: $\|u\|_{L^q(\Omega)} \le (d - c)\|u_x\|_{L^q(\Omega)}$ and $\|u\|_{L^q(\Omega)} \le (b - a)\|u_t\|_{L^q(\Omega)}$ for all $1 \le q \le \infty$.
   - `RectW1p0.integral_abs_valueMap_le_mul_derivSndMap` and `RectW1p0.integral_abs_valueMap_le_mul_derivFstMap`: $\int_\Omega |u| \le (d - c)\int_\Omega |u_x|$ and $\int_\Omega |u| \le (b - a)\int_\Omega |u_t|$.
3. **One-sided linear boundary barriers (Result 3, Prop. 3.21, lines 1323–1331):**
   - `RectW1p0.ae_bounds_of_derivSnd_ge_neg`: $u_x \ge -C$ a.e. $\implies -C(x - c) \le u(t, x) \le C(d - x)$ a.e.
   - `RectW1p0.ae_bounds_of_derivFst_ge_neg`: $u_t \ge -C$ a.e. $\implies -C(t - a) \le u(t, x) \le C(b - t)$ a.e.
4. **BV embedding and variation bound (Result 4, Cor. 3.20, lines 1309–1311):**
   - `RectW1p0.memBV_and_variation_le`: under the canonical coordinate equivalence `x ↦ (x 0, x 1)` from `E 2 = EuclideanSpace ℝ (Fin 2)` to `ℝ × ℝ`, every $u \in W^{1,q}_0(\Omega)$ belongs to `AnalysisBase.BoundedVariation.MemBV` on the open rectangle with `variation ≤ ENNReal.ofReal (∫_Ω |u_t| + ∫_Ω |u_x|)`.

Nothing was left out. No new public definitions were introduced.

## Reuse of Mathlib and Existing Library Code

- **From `ABGU-RECTANGLE-SOBOLEV` (`RectangleZero.lean`):** Used `RectW1p0`, `rectMeasure`, `rectC1Jet`, `rectC1ZeroSubmodule`, `RectW1p0.valueMap`, `RectW1p0.derivFstMap`, `RectW1p0.derivSndMap`, `RectW1p0.ibp_fst`, and `RectW1p0.ibp_snd`.
- **From `RectangleParts.lean`:** Used `AnalysisBase.Domains.rect_frontier_eq` and `AnalysisBase.Domains.rect_continuousOn_partials`.
- **From `RectangleDerivative.lean`:** Reused `AnalysisBase.BoundedVariation.rectangle_bv_derivatives_of_weakDeriv` directly to establish `MemBV` and the isotropic variation bound in ~45 lines.
- **From Mathlib:** Used `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, Tonelli/Fubini (`lintegral_prod`, `lintegral_prod_symm`, `integral_prod`, `integral_prod_symm`, `Integrable.prod_right_ae`, `Integrable.prod_left_ae`), `Measure.ae_prod_iff_ae_ae`, `Measure.measurePreserving_swap`, and `closure_minimal`.

## Extra Detail Needed Beyond the Paper's Argument

1. **Fast geometric `C¹` approximation for slice FTC:** Rather than taking an arbitrary $W^{1,q}_0$ approximating sequence and extracting nested subsequences, `exists_fast_c1_zero_approx` chooses $w_k \in C^1(\overline{\Omega})$ with $\|w_k - u\|_{W^{1,q}} < 2^{-k}$, so $\sum_k \int_\Omega |w_k - u| < \infty$ and $\sum_k \int_\Omega |\partial_x w_k - u_x| < \infty$. Tonelli then gives both a.e. pointwise convergence of $w_k$ and a.e.-slice $L^1$ convergence of $\partial_x w_k$ simultaneously, which passes the 1D FTC identity to the limit on a.e. slice.
2. **Measurable representative for `Measure.ae_prod_iff_ae_ae`:** Mathlib's `Measure.ae_prod_iff_ae_ae` requires a `MeasurableSet` (rather than `NullMeasurableSet`). In `ae_bounds_of_derivSnd_ge_neg` and `ae_bounds_of_derivFst_ge_neg`, we replace the `Lp` representative `w_u` by its strongly measurable version `(Lp.aestronglyMeasurable _).mk w_u`, apply Fubini's a.e.-product criterion, and transport back via `ae_eq_mk`.
3. **The $q = \infty$ case in $L^q$ Poincaré:** Handled directly via openness of $\{z \in \Omega \mid \mathrm{essSup} < |\partial_x w(z)|\}$ and positivity of Lebesgue measure on nonempty open sets, so the $L^q$ Poincaré inequalities hold uniformly for all $1 \le q \le \infty$.
4. **Linking `fderivWithin` and `fderiv` in `memBV_and_variation_le`:** Used `fderivWithin_of_mem_nhds` on the open interior $\Omega \subseteq \overline{\Omega}$ to convert `RectW1p0.ibp_fst`/`ibp_snd` (which use `fderivWithin` on `[a, b] × [c, d]`) into the global `fderiv` hypothesis of `rectangle_bv_derivatives_of_weakDeriv`.

## Proposal

Wrote [ABGU-RECTANGLE-SOBOLEV-SLICES.md](~/WorkLocal/lean4mfg/delegated/ABGU-RECTANGLE-SOBOLEV-SLICES/docs/proposals/ABGU-RECTANGLE-SOBOLEV-SLICES.md) proposing nine vault notes with exact Lean signatures matching `RectangleZeroSlices.lean`.

## Verification

- `lake build AnalysisBase.Sobolev.RectangleZeroSlices check_axioms`: succeeded (9060 jobs, zero warnings in `RectangleZeroSlices.lean` apart from the standard `imports Mathlib` notice).
- `lake exe check_axioms AnalysisBase.Sobolev.RectangleZeroSlices`: `check_axioms: OK (376 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (11174 declarations in 467 modules)`, `check_axioms: OK (10335 declarations)`, `coherence: 456 notes, 0 problems`).

## Uncertainties

None. All four requested result groups are proved in full generality for $1 \le q \le \infty$ on any non-degenerate open rectangle $(a, b) \times (c, d)$.
