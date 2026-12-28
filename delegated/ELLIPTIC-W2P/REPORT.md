# Report: `ELLIPTIC-W2P`

Branch: `work/ELLIPTIC-W2P`  
Tasks completed: `TAUCETI-HESSIAN-LP-INTERFACE`, `TAUCETI-GRADIENT-INTERPOLATION-INTERFACE`, `ELLIPTIC-W2P-CONTINUOUS-COEFFICIENTS`

## Summary of Deliverables

All three tasks in `ELLIPTIC-W2P` are complete (11 public theorems proved across three Lean modules, documented proof-first in `docs/proposals/ELLIPTIC-W2P.md`, with 0 `sorry`s and only standard axioms).

### 1. `TAUCETI-HESSIAN-LP-INTERFACE` (`lean/PDEBase/Interface/HessianLp.lean`)
Thin interface restating TauCeti's $L^p$ Calderón–Zygmund Hessian estimates in `PDEBase.Elliptic`:
- `PDEBase.Elliptic.calderon_zygmund_hessian_schwartz` (from `TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian`)
- `PDEBase.Elliptic.calderon_zygmund_hessian_schwartz_real` (from `TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real`)
- `PDEBase.Elliptic.calderon_zygmund_hessian_constCoeff_schwartz` (from `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv`)
- `PDEBase.Elliptic.calderon_zygmund_hessian_constCoeff_schwartz_real` (from `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv_real`)
- `PDEBase.Elliptic.calderon_zygmund_hessian_constCoeff_w2p` (from `TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq`)
- `PDEBase.Elliptic.calderon_zygmund_hessian_smallOsc_w2p` (from `TauCeti.PDE.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq_of_abs_sub_le`)
- `PDEBase.Elliptic.calderon_zygmund_hessian_localized_w2p` (from `TauCeti.PDE.exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le`)

### 2. `TAUCETI-GRADIENT-INTERPOLATION-INTERFACE` (`lean/AnalysisBase/Interface/Sobolev/Interpolation.lean`)
Thin interface restating TauCeti's $W^{2,p}$ gradient interpolation theorems (Gilbarg–Trudinger, Theorem 7.28, p. 173) in `AnalysisBase.Sobolev`:
- `AnalysisBase.Sobolev.wkp_norm_gradient_le_of_mem_wkp0Submodule` (from `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule`)
- `AnalysisBase.Sobolev.wkp_norm_gradient_le_wholeSpace` (from `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le`)

### 3. `ELLIPTIC-W2P-CONTINUOUS-COEFFICIENTS` (`lean/PDEBase/Elliptic/W2pContinuousCoefficients.lean`)
Proves the interior $W^{2,p}$ estimate (Gilbarg–Trudinger, Theorem 9.11, p. 235) via quadratic radial cutoffs (`Real.smoothTransition`), weighted interior gradient interpolation on concentric balls using `wkp_norm_gradient_le_of_mem_wkp0Submodule`, localized small-oscillation estimates (`calderon_zygmund_hessian_localized_w2p`), absorption on balls (`ball_small_oscillation_s2_step`, `ball_small_oscillation_w2p_estimate`), and finite compact covering of $\overline{\Omega'}$:
- `PDEBase.Elliptic.interior_w2p_estimate_of_modulus`: quantifies $C \ge 0$ before $a, b, c, u, f$, so one constant holds uniformly across any coefficient family sharing $n, p, \lambda, \Lambda, \mathrm{modCont}, M_b, M_c, \Omega', \Omega$.
- `PDEBase.Elliptic.interior_w2p_estimate_of_continuousOn`: direct statement for continuous leading coefficients `ContinuousOn a Ω` and essentially bounded measurable `b, c`.

## Generalizations and Retained Hypotheses

- **Retained dimension bound `3 ≤ n`:** Kept explicitly in all $L^p$ Hessian and interior $W^{2,p}$ statements because TauCeti's Calderón–Zygmund theorem relies on the $n \ge 3$ Newtonian kernel representation.
- **No symmetry assumption on $a$:** TauCeti's constant-coefficient Calderón–Zygmund estimate uses only the lower quadratic-form ellipticity $\lambda \|\xi\|^2 \le (a(x))\text{.toQuadraticForm' }\xi$, so symmetry $a = a^T$ is omitted.
- **Weakened regularity and global boundedness assumptions on coefficients:** Lower-order coefficients $b, c$ need only be `AEStronglyMeasurable` with a.e. bounds $\|b\| \le M_b$ and $|c| \le M_c$. In `interior_w2p_estimate_of_continuousOn`, $a$ need only satisfy `ContinuousOn a Ω` (rather than continuity up to $\overline{\Omega}$ or a global upper bound on $\Omega$); compactness of a closed thickening $L \subseteq \Omega$ around $\overline{\Omega'}$ supplies both the local coefficient bound $\Lambda$ and the uniform modulus of continuity radius.
- **Identifier note (`modCont`):** `ContDiff` opens scoped notation `ω` for analytic smoothness, so the modulus parameter in `interior_w2p_estimate_of_modulus` is named `modCont` in Lean and `docs/proposals/ELLIPTIC-W2P.md`.

## Existing Library / Upstream Coverage and Bibliography

- **TauCeti (`1f9b4414`):** Already contained all 7 Calderón–Zygmund $L^p$ Hessian theorems (`Hessian/{Lp,ConstantCoefficient,Sobolev,VariableCoefficient,Localization}.lean`) and both gradient interpolation theorems (`Wkp/Interpolation.lean`), restated through the interface files. `Wkp`, `W1p`, `w1p0Submodule`, `W1p0` were already re-exported in `lean/AnalysisBase/Interface/Sobolev/WholeSpace.lean`.
- **Mathlib:** Supplied `Real.smoothTransition`, `IsCompact.exists_thickening_subset_open`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.elim_nhds_subcover`, uniform continuity on compacts, `Matrix.matrix_eq_sum_single`, and `Lp` / `eLpNorm` infrastructure.
- **Bibliography:** Keys `GilTru` and `evansPartialDifferentialEquations2010` already exist in `bibliography/mfgv10_nn.bib`, so `bibliography/proposed.bib` required no edits.

## New Definitions Requiring Owner Approval

In `lean/AnalysisBase/Interface/Sobolev/Interpolation.lean`, namespace `AnalysisBase.Sobolev`:
1. `AnalysisBase.Sobolev.wkp0Submodule` (`abbrev` of `TauCeti.wkp0Submodule`)
2. `AnalysisBase.Sobolev.Wkp0` (`abbrev` of `TauCeti.Wkp0`)
3. `AnalysisBase.Sobolev.wkp_restrictL` (`abbrev` of `TauCeti.Wkp.restrictL`)

No new public definitions were introduced in `lean/PDEBase/Interface/HessianLp.lean` or `lean/PDEBase/Elliptic/W2pContinuousCoefficients.lean`.

## What Is Left / Notes

- Nothing is left unproved across `ELLIPTIC-W2P`.
- `lean/PDEBase/Elliptic/W2pContinuousCoefficients.lean` is 1,477 lines: `preflight` prints a non-blocking warning that it exceeds ~1,000 lines (it is under the 1,500-line refusal threshold and could be split into cutoffs/ball-estimate and covering-assembly modules later if desired).

## Verification Results

All checks ran after the final Lean and proposal edits:

1. **Build + Axiom Checker** (via `python3 tools/mfg.py with-slot --light`):
   ```
   lake build PDEBase.Interface.HessianLp AnalysisBase.Interface.Sobolev.Interpolation PDEBase.Elliptic.W2pContinuousCoefficients check_axioms && lake exe check_axioms PDEBase.Interface.HessianLp AnalysisBase.Interface.Sobolev.Interpolation PDEBase.Elliptic.W2pContinuousCoefficients
   ```
   - Output: `Build completed successfully (9235 jobs).` and `check_axioms: OK (94 declarations)` (exit code `0`, standard axioms only, 0 `sorry`s, 0 unused-variable/linter warnings in added code).
2. **Pre-flight Check:**
   - `python3 tools/mfg.py preflight` exited `0` (`Pre-flight: no problems found.`, 1 non-blocking line-count warning on `W2pContinuousCoefficients.lean` at 1,477 lines; 0 lines > 100 columns across all 3 Lean files).
3. **Proposal Signature Check:**
   - Verified all 11 Lean theorem signatures in `docs/proposals/ELLIPTIC-W2P.md` match the compiled Lean files character-for-character (`11 / 11` exact matches).
