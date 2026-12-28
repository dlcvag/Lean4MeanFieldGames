# TORUS-CALDERON-ZYGMUND Report

Branch: `work/TORUS-CALDERON-ZYGMUND`

## Summary of Work

All five requested results (`GilTru` Theorems 9.9, 7.28, and 9.11 on the flat torus `UnitAddTorus (Fin d)`) and their thin TauCeti interface dependencies have been formalized and proved in full with zero `sorry`, zero custom axioms, zero metaprogramming, zero raised `maxHeartbeats`, and zero compiler warnings on the new files (excluding the repository-wide `imports Mathlib` notice).

### Files Created

- [`lean/PDEBase/Interface/LaplacianProduct.lean`](../../lean/PDEBase/Interface/LaplacianProduct.lean) (43 lines): the sole new module allowed to import `TauCeti`, thinly re-exporting:
  - `PDEBase.Elliptic.laplacian_fun_mul` (upstream: `ContDiffAt.laplacian_fun_mul`)
  - `PDEBase.Elliptic.laplacian_eq_sum_fderiv_fderiv_apply` (upstream: `TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`)
- [`lean/PDEBase/Elliptic/TorusCalderonZygmund.lean`](../../lean/PDEBase/Elliptic/TorusCalderonZygmund.lean) (1,395 lines; below the ~1,400-line split threshold, so `TorusCalderonZygmundLaplacian.lean` was not created): proves all five main results in `namespace PDEBase.Elliptic` without importing `TauCeti`:
  1. `torus_calderon_zygmund_hessian_smoothPeriodic` — smooth periodic Hessian bound `‖∂ᵢ∂ⱼ φ‖_{L^p} ≤ C ‖Δ φ‖_{L^p}` for `1 < p < ∞` and all `d : ℕ`.
  2. `torus_calderon_zygmund_hessian` and `torus_calderon_zygmund_hessian_norm` — `W^{2,p}(\mathbb{T}^d)` coordinatewise and full supremum-norm Hessian bounds `‖hessian i j u‖ ≤ C ‖laplacian u‖` and `‖fun j i => hessian i j u‖ ≤ C ‖laplacian u‖`.
  3. `torus_w2p_gradient_norm_interpolation` and `torus_w2p_gradient_interpolation` — `W^{2,p}(\mathbb{T}^d)` gradient interpolation in full supremum norm and coordinatewise forms for all `1 ≤ p < ∞` and all `d : ℕ`.
  4. `torus_w2p_elliptic_estimate` — global variable-coefficient elliptic `W^{2,p}(\mathbb{T}^d)` a priori estimate with constant `C ≥ 0` depending only on `d, p, lam, Mb, Mc` quantified before `a, b, c, u, f`.
  5. `torus_w2p_elliptic_estimate_of_continuous` — corollary for continuous positive `a` taking `lam = min_{𝕋ᵈ} a > 0`.
- [`docs/proposals/TORUS-CALDERON-ZYGMUND.md`](../../docs/proposals/TORUS-CALDERON-ZYGMUND.md): proof-first proposal document matching all 9 public theorem signatures verbatim (`match=True` verified for all 9 declarations).

### Unchanged / Left Out

- `lean/PDEBase/Elliptic/TorusCalderonZygmundLaplacian.lean`: not created (`TorusCalderonZygmund.lean` stays under 1,400 lines at 1,395 lines).
- `bibliography/proposed.bib`: left untouched; canonical keys `GilTru` and `evansPartialDifferentialEquations2010` are already present in `bibliography/mfgv10_nn.bib`.
- Nothing is left unproved.

## Generalizations, Dropped Hypotheses, and Follow-ups

1. **All dimensions `d : ℕ` (`d = 0` included) via dummy-variable lift `m = d + 3`.** Because `PDEBase.Elliptic.calderon_zygmund_hessian_schwartz_real` requires Euclidean dimension `3 ≤ n`, Result 1 lifts every `φ : SmoothPeriodic d` to `Φ(z) = φ(projDummy d z)` on `EuclideanSpace ℝ (Fin (d + 3))` (`3 ≤ d + 3` for all `d : ℕ`, rather than case-splitting on `d < 3` vs `3 ≤ d`). Splitting cube integrals via `PiLp.volume_preserving_toLp` / `_ofLp`, `volume_measurePreserving_piCongrLeft`, and `volume_measurePreserving_sumPiEquivProdPi` treats `d = 0` uniformly (where `Fin 0` is empty and the inequalities hold vacuously/trivially).
2. **`1 ≤ p < ∞` in Result 3 (gradient interpolation).** Proved via an Ehrling contradiction argument using `torus_rellich_subsequence` and `torus_exists_of_strong_weak_limit` applied to `TorusW2p.gradW1p j`, which yields `torus_w2p_gradient_norm_interpolation` and `torus_w2p_gradient_interpolation` for the full exponent range `1 ≤ p < ∞` (rather than only `1 < p < ∞`).
3. **Dropped continuity, modulus of continuity, and measurability hypotheses on scalar `a, b, c` in Result 4.** For the scalar nondivergence operator `a(x) Δu(x) + ∑ᵢ bᵢ(x) ∂ᵢu(x) + c(x) u(x) = f(x)`, dividing pointwise a.e. by `a x ≥ lam > 0` gives `‖Δu x‖ ≤ lam⁻¹ (‖f x‖ + Mb ∑ᵢ ‖∂ᵢu x‖ + Mc ‖u x‖)` a.e. Because `TorusW2p.laplacian u`, `TorusW2p.gradient i u`, `TorusW2p.value u`, and `f` already belong to `Lp ℝ p (torusMeasure d)`, monotonicity of `eLpNorm` (`eLpNorm_mono_ae_real`) absorbs the estimate without assuming continuity, a modulus of continuity, or even measurability of `a`, `b`, or `c` — only the a.e. inequalities `lam ≤ a x`, `‖b x‖ ≤ Mb`, `|c x| ≤ Mc` and the a.e. PDE identity are used. Result 5 (`torus_w2p_elliptic_estimate_of_continuous`) recovers the continuous positive leading-coefficient form with `lam = min_{𝕋ᵈ} a > 0`.
4. **Matrix-coefficient follow-up note.** A modulus of continuity on the leading coefficients is genuinely needed only for variable-matrix nondivergence operators `∑ᵢⱼ aᵢⱼ(x) ∂ᵢ∂ⱼ u` (via frozen-coefficient perturbation), which is not part of this scalar-coefficient task and remains a separate follow-up.

## Reused Code & Design Notes

- **Mathlib:** `Real.smoothTransition`, `contDiff_piLp_apply`, `HasCompactSupport.toSchwartzMap`, `SchwartzMap.laplacian_apply`, `PiLp.volume_preserving_toLp` / `PiLp.volume_preserving_ofLp`, `volume_measurePreserving_piCongrLeft`, `volume_measurePreserving_sumPiEquivProdPi`, `iteratedFDeriv_two_apply`, `Filter.EventuallyEq.iteratedFDeriv`, `Filter.EventuallyEq.fderiv_eq`, `fderiv_comp_smul`, `eLpNorm_mono_ae`, `eLpNorm_mono_ae_real`, `eLpNorm_add_le`, `eLpNorm_sum_le`, `eLpNorm_const_smul_le`, `eLpNorm_const'`, `tendsto_const_div_atTop_nhds_zero_nat`.
- **TauCeti (solely via `PDEBase.Interface`):** `ContDiffAt.laplacian_fun_mul` and `TauCeti.laplacian_eq_sum_fderiv_fderiv_apply` via `PDEBase.Interface.LaplacianProduct`; `calderon_zygmund_hessian_schwartz_real` via `PDEBase.Interface.HessianLp`.
- **Library:** `AnalysisBase.Domains.TorusModel` (`euclideanCell`, `piCell`, `toLp_cell_measurePreserving`, `quotient_eLpNorm`), `AnalysisBase.Domains.TorusWeakDerivative` (`continuous_boundedOn_cell`), `AnalysisBase.Sobolev.TorusW2p` (`W2p`, `toW1p`, `gradW1p`, `value`, `gradient`, `hessian`, `laplacian`, `norm_eq`, `ofSmooth`, `hessian_ofSmooth`, `laplacian_ofSmooth`, `smoothPartialDeriv`, `smoothSecondDerivToTorus`, `smoothLaplacian`, `smoothLaplacianToTorus`), `AnalysisBase.Sobolev.TorusMollifier.tendsto_mollify_W2p`, `AnalysisBase.Sobolev.torus_rellich_subsequence`, `AnalysisBase.Sobolev.torus_exists_of_strong_weak_limit`, `Torus.value_injective`.
- **`W2pContinuousCoefficients.lean`:** Consulted for the `Real.smoothTransition` cutoff pattern and for quantifying `C` before `a, b, c, u, f`; nothing from it was imported since the scalar case reduces directly to the Laplacian without freezing coefficients.
- **New public definitions:** None. All helper definitions (`eta1D`, `closedBox`, `openBox`, `box`, `cubeCutoff`, `scaledCutoff`, `piBox`, `projDummy`, `ellipticConst`) are `private`.

## Verifications

- **Slotted build:**
  `python3 tools/mfg.py with-slot --light --purpose "build torus Calderon-Zygmund modules and check_axioms" -- lake build PDEBase.Interface.LaplacianProduct PDEBase.Elliptic.TorusCalderonZygmund check_axioms`
  -> exited `0` (`Build completed successfully (9253 jobs).`), with 0 errors and 0 compiler warnings on both files (excluding the repository-wide `imports Mathlib` notice).
- **Axiom check:**
  `python3 tools/mfg.py with-slot --light --purpose "check axioms for TorusCalderonZygmund" -- lake exe check_axioms PDEBase.Interface.LaplacianProduct PDEBase.Elliptic.TorusCalderonZygmund`
  -> `check_axioms: OK (762 declarations)` (standard axioms only).
- **Line counts, 100-column limit, and static hygiene:**
  - `lean/PDEBase/Interface/LaplacianProduct.lean`: `43` lines, `0` lines > 100 chars.
  - `lean/PDEBase/Elliptic/TorusCalderonZygmund.lean`: `1395` lines, `0` lines > 100 chars.
  - Static grep for `sorry`/`axiom`/`native_decide`/`maxHeartbeats`/`implemented_by`/`unsafe`/`extern`/`run_cmd`/`elab`/`macro`/`syntax`/`initialize`/`#eval`/`import Lean`: `hygiene_clean`.
- **Proposal verbatim signature check:** All 9 public theorem signatures verified to match character-for-character (`match=True`).
- **Pre-flight check:** `python3 tools/mfg.py preflight` -> `Pre-flight: no problems found.` (non-failing length note on 1,395 lines > 1,000).
