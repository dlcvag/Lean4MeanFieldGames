# ABGU-COMPACTNESS: report

Stated and proved, with no `sorry`, in `Existence/Compactness.lean`:
`CompactnessLimit` (bundle), `exists_compactness_limit` (Corollary 3.20, l. 1305-1314) and helpers
`compact_*`.

Uses: `exists_uniform_estimates`; `RectW1p0.integral_abs_valueMap_le_mul_derivSndMap` (Poincare,
the L1 bound on psi that the paper uses silently); `RectW1p0.memBV_and_variation_le`;
`bv_box_compactness`; `exists_rectangle_bv_derivatives`, `rectangle_bv_derivatives_tendsto`,
`rectangle_bv_deriv_x_add_density_nonneg_of_tendsto`, `rectangle_bv_derivatives_of_weakDeriv`;
Mathlib's `tendstoInMeasure_of_tendsto_eLpNorm` and `exists_seq_tendsto_ae` for the a.e. subsequence.

New definitions: `compact_pt`, `compact_mu` (the signed measure `f dz` on the open rectangle),
`CompactnessLimit`.

Library gap: the bridge between `E 2` boxes and `Ioo ×ˢ Ioo` in `ℝ × ℝ` (measure preserving map,
eLpNorm and integrability transfer) is private in `RectangleDerivative.lean`; redone in a few lines
(`compact_measurePreserving`, `compact_eLpNorm_plane`, `compact_integrable_plane`).
A public version would be reusable.

Deviations from the paper: the a.e. convergent subsequence is extracted by a second subsequence
(paper does not need it); weak convergence is stated against continuous compactly supported tests
in Omega, in the library's form; `ε_k ≤ 1` is assumed (as in the estimates). The paper's step
"bounded in W^{1,1}_0 hence in BV" needs the Poincare bound, added. Otherwise none.
Not done: nothing. Not run: `mfg.py check`.
