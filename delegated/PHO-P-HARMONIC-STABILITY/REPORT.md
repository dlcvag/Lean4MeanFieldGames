# Report: PHO-P-HARMONIC-STABILITY

Clean room: I did not open, fetch, search or read na0b/phigherorder-lean or its declaration names.

All in `lean/PDEBase/Elliptic/PHarmonicStability.lean` (no `sorry`; `lake build
PDEBase.Elliptic.PHarmonicStability check_axioms` passes; `lake exe check_axioms
PDEBase.Elliptic.PHarmonicStability`: OK, 433 declarations; `mfg.py fix` and `preflight` clean).

## Proved

1. Flux bounds (the `PHO-P-LAPLACE-FLUX` module did not contain them and is not in the allowed
   files, so they are in this file):
   - `norm_pFlux_sub_le_of_two_le`: `2 ≤ p`, `‖F ξ - F η‖ ≤ (p-1)(‖ξ‖+‖η‖)^(p-2) ‖ξ-η‖`
     (mean value inequality on a closed ball, using `hasFDerivAt_pFlux_zero`: `pFlux p` has
     derivative 0 at 0 for `p > 2`).
   - `norm_pFlux_sub_le_of_two_le'`: splitting form with constant `(p-1) 4^(p-2)` and
     `‖η‖^(p-2)‖ξ-η‖ + ‖ξ-η‖^(p-1)`, what Hölder needs.
   - `norm_pFlux_sub_le_of_lt_two`: `1 < p < 2`, `‖F ξ - F η‖ ≤ 2^(3-p) ‖ξ-η‖^(p-1)` (direct
     algebraic proof, no derivatives).
   - extended-norm versions `enorm_pFlux_sub_le_of_two_le`, `…_of_lt_two`.
2. `tendsto_lintegral_enorm_pFlux_sub`: finite `μ`, `gs i → g` in `L^p(μ)`, `g ∈ L^p` gives
   `pFlux p ∘ gs i → pFlux p ∘ g` in `L¹(μ)` (Hölder). Only `L¹` convergence of fluxes is needed
   against a bounded test gradient, so `L^{p'}` is not proved.
3. `IsPHarmonic.of_tendsto_lintegral` (item 1): `IsPHarmonic p Ω (us i) (gs i)`, `1 < p`, `Ω`
   open, `∫⁻ x in K, ‖us i x - u x‖ₑ → 0` and `∫⁻ x in K, ‖gs i x - g x‖ₑ ^ p → 0` for each
   compact `K ⊆ Ω`, `u`, `g` a.e. strongly measurable on `Ω` ⟹ `IsPHarmonic p Ω u g` (so `g` is
   a weak gradient of `u`).
4. `IsPHarmonic.of_tendstoUniformlyOn` (item 2): same with `TendstoUniformlyOn` for `us i → u`,
   `gs i → g` on each compact `K ⊆ Ω`; measurability of `u`, `g` is derived. Not obtained
   literally as a corollary of 3 by a one-line call, but through
   `tendsto_lintegral_rpow_of_tendstoUniformlyOn` and 3.
   Helpers: `integrable_of_tendsto_lintegral`, `lintegral_rpow_lt_top_of_tendsto`,
   `tendsto_lintegral_of_tendsto_lintegral_rpow`, `tendsto_integral_of_enorm_le`,
   `IsPHarmonic.limit_integrable_on_compact`.

## Generalizations

Arbitrary filter `l` (nontrivial; countably generated in item 2) instead of sequences; any
finite-dimensional real inner product space, any `p > 1`.

## Added hypothesis

`u`, `g` a.e. strongly measurable on `Ω` in item 1 (needed to make sense of `L^p` convergence;
the eLpNorm of a non-measurable function can be small). Convergence is stated via `∫⁻ ‖·‖ₑ`
(`L¹`) and `∫⁻ ‖·‖ₑ ^ p` (`L^p`), equivalent to `eLpNorm → 0`.

## Already available / not used

Mathlib: Hölder (`ENNReal.lintegral_mul_le_Lp_mul_Lq`), `tendsto_integral_of_L1`, mean value
inequality. Nothing for the flux estimates. TauCeti not consulted. New definitions: none.

## Left out

Nothing from the brief. The `L^{p'}(K)` convergence of fluxes mentioned in the brief is replaced
by the weaker `L¹(K)` convergence, which suffices.

## Unsure

The sharp constants are not optimized. `norm_pFlux_sub_le_of_two_le'` is stated with a
non-symmetric reference point `η`.
