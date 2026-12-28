# Report: `TORUS-W2P-REGULARITY-UPGRADE`

Completed all core results (1–4, including the consistency companion lemma) and optional result 5 in [lean/PDEBase/Elliptic/TorusW2pRegularity.lean](lean/PDEBase/Elliptic/TorusW2pRegularity.lean) (399 lines), with matching proposals in [docs/proposals/TORUS-W2P-REGULARITY-UPGRADE.md](docs/proposals/TORUS-W2P-REGULARITY-UPGRADE.md) (259 lines), zero `sorry`, zero custom axioms, and no new public definitions.

## 1. What Was Stated and Proved

All six theorems live in `PDEBase.Elliptic` (`lean/PDEBase/Elliptic/TorusW2pRegularity.lean`) and hold uniformly for every dimension `d : ℕ` (`d = 0` included):

1. `torus_w2p_norm_le_laplacian` (Result 1, core, `1 < p < ∞`): `‖w‖ ≤ C * (‖TorusW2p.laplacian w‖ + ‖TorusW2p.value w‖)` for all `w : TorusW2p.W2p d p`, proved by specializing `torus_w2p_elliptic_estimate` to `lam = 1`, `Mb = Mc = 0`, `a = 1`, `b = 0`, `c = 0`, `f = TorusW2p.laplacian w`. (Checked `TorusCalderonZygmund.lean`: it did not already state this norm-by-Laplacian bound, publicly or privately, so it is stated cleanly here.)
2. `torus_exists_w2p_of_hasWeakLaplacian` (Result 2, core, `1 < p < ∞`; uniqueness noted via `TorusW2p.value_injective`): if `u, g : Lp ℝ p (torusMeasure d)` satisfy `TorusW2p.HasWeakLaplacian u g`, there exists `w : TorusW2p.W2p d p` with `TorusW2p.value w = u`, `TorusW2p.laplacian w = g`, and `‖w‖ ≤ C * (‖g‖ + ‖u‖)`, with `C` quantified before `u` and `g`. Proved by closedness of the range of `w ↦ (Δw, w)` via `ContinuousLinearMap.antilipschitz_of_bound` and `AntilipschitzWith.isClosed_range` (factored over abstract Banach spaces in `private lemma isClosed_range_prod_of_bound`) together with canonical mollifier approximation `TorusMollifier.torusMollifier d ε`, `TorusMollifier.smoothLaplacian_smoothConvolution_of_hasWeakLaplacian`, and `TorusMollifier.tendsto_mollify_Lp`.
3. `torus_exists_w2p_of_weak_elliptic` (Result 3, core, `1 < p < ∞`; uniqueness noted via `TorusW2p.toW1p_injective`): variable-coefficient upgrade from `u : Torus.W1p d p`, `f : Lp ℝ p (torusMeasure d)`, and `TorusW2p.HasWeakLaplacian (Torus.value u) (fun x => (f x - ∑ i, b x i * Torus.gradient i u x - c x * Torus.value u x) / a x)` under `lam ≤ a` a.e., `‖b‖ ≤ Mb` a.e., `|c| ≤ Mc` a.e. (no continuity or measurability on `a, b, c`), yielding `w : TorusW2p.W2p d p` with `TorusW2p.toW1p w = u`, the a.e. elliptic PDE, and `‖w‖ ≤ C * (‖f‖ + ‖Torus.value u‖)` with `C` quantified before `a, b, c, u, f`.
4. `torus_hasWeakLaplacian_of_elliptic_ae` (Result 3 companion consistency lemma, generalized to `1 ≤ p ≤ ∞`): every `w : TorusW2p.W2p d p` solving `a Δw + b · ∇w + c w = f` a.e. with `a ≠ 0` a.e. satisfies the `HasWeakLaplacian` hypothesis of Result 3 verbatim.
5. `torus_exists_w2p_of_weak_elliptic_of_continuous` (Result 4, core, `1 < p < ∞`): continuous everywhere-positive `a` specialization of Result 3 taking `lam = min_{𝕋ᵈ} a > 0` via `isCompact_univ.exists_isMinOn`.
6. `torus_exists_w2p_of_weak_elliptic_no_drift` (Result 5, optional, `1 < p < ∞`): drift-free (`b = 0`) variable-coefficient upgrade directly from `u, f : Lp ℝ p (torusMeasure d)` satisfying `HasWeakLaplacian u ((f - c u) / a)`.

## 2. Weak Formulation for Result 3 and Genuine Hypotheses

- **Why divide by `a`:** For `a` only continuous (or measurable bounded below), `a Δu` has no meaning when `Δu` is only a distribution, because a second-order distribution cannot be multiplied by a continuous function. The adjoint form `∫ u (Δ(aφ) - div(bφ) + cφ)` would require `a ∈ C²` and `b ∈ C¹`, and the divergence form `∫ a ∇u · ∇φ` is a different operator (`div(a ∇u) = a Δu + ∇a · ∇u`). Dividing by `a ≥ λ > 0` states `a Δu + b · ∇u + c u = f` weakly as `Δu = (f - b · ∇u - c u) / a` (`TorusW2p.HasWeakLaplacian`), requiring no derivatives, continuity, or measurability on `a, b, c` (`HasWeakLaplacian` carries integrability, hence a.e. strong measurability, of the quotient) and avoiding division by `0` a.e. Consistency with a.e. `W^{2,p}` solutions is proved in `torus_hasWeakLaplacian_of_elliptic_ae`.
- **Why `u ∈ W^{1,p}(𝕋ᵈ)` in Results 3 & 4:** Because `b · ∇u` requires `∇u` as a function rather than a first-order distribution (which a merely bounded `b` cannot multiply), `u ∈ Torus.W1p d p` is genuinely needed when `b ≠ 0`. When `b = 0` (`torus_exists_w2p_of_weak_elliptic_no_drift`), `u ∈ Lp ℝ p (torusMeasure d)` suffices.
- **Why `1 < p < ∞`:** Genuinely required for Results 1–5 because the Calderón–Zygmund Hessian estimate fails at the endpoints `p = 1` and `p = ∞`.

## 3. Generalizations

- `torus_hasWeakLaplacian_of_elliptic_ae` was generalized from `1 < p < ∞`, `lam ≤ a` a.e., bounded `b, c`, and `f : Lp` to all `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`), any `a` with `a x ≠ 0` a.e., arbitrary `b, c`, and arbitrary `f : UnitAddTorus (Fin d) → ℝ`.
- All results handle every dimension `d : ℕ`, including `d = 0`.

## 4. Existing Code Found in Search & Reused

`python3 tools/mfg.py search` confirmed that neither Mathlib, TauCeti, nor `lean/` already contained a `W^{2,p}` regularity upgrade for `HasWeakLaplacian` on the torus or `torus_w2p_norm_le_laplacian`. Reused primitives:

- **Mathlib:** `ContinuousLinearMap.antilipschitz_of_bound`, `AntilipschitzWith.isClosed_range`, `ContinuousLinearMap.prod`, `ContinuousLinearMap.prod_apply`, `MeasureTheory.MemLp.of_le_mul`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.norm`, `IsCompact.exists_isMinOn`, `mem_closure_of_tendsto`, `nhdsWithin_Ioi_neBot`, `PiLp.norm_apply_le`.
- **Library:** `PDEBase.Elliptic.torus_w2p_elliptic_estimate` (`lean/PDEBase/Elliptic/TorusCalderonZygmund.lean`); `TorusW2p.W2p`, `TorusW2p.HasWeakLaplacian`, `TorusW2p.hasWeakLaplacian`, `TorusW2p.hasWeakLaplacian_congr`, `TorusW2p.toW1p`, `TorusW2p.value`, `TorusW2p.gradient`, `TorusW2p.laplacian`, `TorusW2p.ofSmooth`, `TorusW2p.laplacian_ofSmooth`, `CompleteSpace (W2p d p)` (`lean/AnalysisBase/Sobolev/TorusW2p.lean`); `TorusMollifier.torusMollifier`, `TorusMollifier.smoothConvolutionLp`, `TorusMollifier.smoothConvolutionLp_ae`, `TorusMollifier.smoothConvolutionLp_eq_value_ofSmooth_w2p`, `TorusMollifier.tendsto_mollify_Lp`, `TorusMollifier.smoothLaplacian_smoothConvolution_of_hasWeakLaplacian` (`lean/AnalysisBase/Sobolev/TorusMollifier.lean`); `TorusDensity.smoothConvolution`, `TorusDensity.torusQuotient_isOpenQuotientMap` (`lean/AnalysisBase/Sobolev/TorusDensity.lean`); `Torus.W1p`, `Torus.value`, `Torus.gradient`, `Torus.value_injective` (`lean/AnalysisBase/Spec/Sobolev/Torus.lean`, `lean/AnalysisBase/Sobolev/Torus.lean`).
- **TauCeti:** Not imported (all Calderón–Zygmund machinery enters via `PDEBase.Elliptic.TorusCalderonZygmund`).

## 5. Remaining Work, New Definitions, and Uncertainties

- **Remaining work:** None (core Results 1–4, companion consistency lemma, and optional Result 5 all proved).
- **New public definitions:** None (`private` helper lemmas only: `laplacian_ofSmooth_smoothConvolution_of_hasWeakLaplacian`, `isClosed_range_prod_of_bound`, `exists_w2p_of_hasWeakLaplacian_elliptic_aux`, `weak_elliptic_dom_memLp`, `weak_elliptic_num_le`, `weak_elliptic_pde_ae`).
- **Uncertainties:** `literature/` is not present in this clone, so `GilTru` (§9.4–9.5: Theorem 9.9, Theorem 9.11, Lemma 9.16) numbering is cited "per `TASK.md`, to be checked" without invented page numbers; `GilTru` and `evansPartialDifferentialEquations2010` keys were verified in `bibliography/mfgv10_nn.bib`.

## 6. Verification

- `python3 tools/mfg.py preflight` -> `Pre-flight: no problems found.` (0 warnings)
- `python3 tools/mfg.py with-slot --light --purpose "Build TorusW2pRegularity and check_axioms" -- lake build PDEBase.Elliptic.TorusW2pRegularity check_axioms` -> `Build completed successfully (9255 jobs).` (exit code 0, zero warnings on `TorusW2pRegularity.lean` declarations)
- `python3 tools/mfg.py with-slot --light --purpose "Verify axioms on TorusW2pRegularity" -- lake exe check_axioms PDEBase.Elliptic.TorusW2pRegularity` -> `check_axioms: OK (776 declarations)` (exit code 0)
- Proposal signature check -> all 6 `theorem` signatures in `docs/proposals/TORUS-W2P-REGULARITY-UPGRADE.md` verified to match `lean/PDEBase/Elliptic/TorusW2pRegularity.lean` byte for byte (`VERIFIED 6 SIGNATURE BLOCKS BYTE_FOR_BYTE_OK`).
