# TORUS-W2P Report

Branch: `work/TORUS-W2P`  
Tasks: `TORUS-W2P`, `TORUS-MOLLIFIER-WEAK-DERIVATIVES`

## Deliverables Written

1. **`docs/proposals/TORUS-W2P.md`**
   Proof-first specification citing `evansPartialDifferentialEquations2010` and `GilTru`, documenting all 110 named public declarations across both new modules character-for-character (`Total=110 Quoted=110 Mismatched=0 Unlisted=0`).
2. **`lean/AnalysisBase/Sobolev/TorusW2p.lean`** (828 lines, max column width `≤ 100`)
   68 named public declarations (`18 def`, `2 abbrev`, `48 theorem`) plus the `CompleteSpace (W2p d p)` instance.
3. **`lean/AnalysisBase/Sobolev/TorusMollifier.lean`** (996 lines, max column width `≤ 100`)
   42 named public declarations (`2 def`, `40 theorem`).

---

## Summary of What Was Stated and Proved

### 1. Second-order Sobolev space `W^{2,p}(𝕋ᵈ)` (`AnalysisBase.Sobolev.TorusW2p`)

Built directly from the existing reviewed `AnalysisBase.Sobolev.Torus.W1p d p` rather than a parallel duplicate structure:

- **Smooth periodic tests (`smoothPartialDeriv`, `smoothSecondDerivToTorus`, `smoothLaplacian`, `smoothLaplacianToTorus`):**
  - Classical Schwarz symmetry on Euclidean space and torus quotients (`partialDeriv_smoothPartialDeriv_comm`, `smoothSecondDerivToTorus_comm`).
- **Weak Hessian & distributional Laplacian relations (`HasWeakHessian`, `HasWeakLaplacian`):**
  - Test-function uniqueness on the torus via `TorusDensity`/`TorusBump` (`ae_eq_of_forall_integral_smoothPeriodic_eq`), a.e. invariance (`hasWeakHessian_congr`, `hasWeakLaplacian_congr`), uniqueness (`hasWeakHessian_unique`, `hasWeakLaplacian_unique`), and weak Schwarz symmetry `h i j =ᵐ h j i` (`hasWeakHessian_symm`).
- **Space `W2p d p` (`1 ≤ p ≤ ∞`):**
  - Closed consistency graph submodule `weakHessianGraph d p ⊆ Torus.W1p d p × (Fin d → Torus.W1p d p)` enforcing `Torus.value (u.2 j) = Torus.gradient j u.1` (`mem_weakHessianGraph_iff`, `weakHessianGraph_closed`), yielding `CompleteSpace (W2p d p)`.
  - Continuous linear projections `toW1p`, `gradW1p`, `value`, `gradient`, `hessian`, `laplacian`, weak relations (`gradW1p_value`, `hasWeakDeriv_gradient`, `hasWeakDeriv_hessian`, `hasWeakHessian`), `hessian_comm` (`∂ᵢ∂ⱼ u = ∂ⱼ∂ᵢ u`), norm controls & exact norm characterization (`norm_toW1p_le`, `norm_gradW1p_le`, `norm_value_le`, `norm_gradient_le`, `norm_hessian_le`, `norm_eq`), injectivity (`toW1p_injective`, `value_injective`), constructor `ofWeakHessian`, and smooth embedding `ofSmooth` (`value_ofSmooth`, `gradient_ofSmooth`, `hessian_ofSmooth`, `laplacian_ofSmooth`).
- **Strong & weak limits, reflexivity, separability, and compactness:**
  - Filter-general weak and strong closure of `HasWeakHessian` (`hasWeakHessian_of_weak_limit`, `hasWeakHessian_of_strong_limit`, `1 ≤ p ≤ ∞`).
  - Separability for `1 ≤ p < ∞` (`separableSpace`).
  - For `1 < p < ∞`: reflexivity (`reflexive`), dual separability (`separableSpace_dual`), weak compactness of bounded sequences (`exists_subseq_weakly_tendsto`), and bounded weak-limit containment in `W2p d p` (`exists_w2p_of_bounded_weak_limit`).
- **Monotone exponent embeddings (`1 ≤ p ≤ q ≤ ∞`):**
  - Continuous probability-space embeddings `monoExponentLp`, `monoExponentW1p`, and `monoExponent : W2p d q →L[ℝ] W2p d p`, with injectivity, a.e. preservation, and norm contraction (`norm_monoExponent_le`).
- **Trace identity for the weak Laplacian:**
  - `integral_value_mul_laplacian_eq` (`∫ u Δφ = ∫ (∑ᵢ ∂ᵢ∂ᵢ u) φ`), `hasWeakLaplacian`, and the Euclidean cell form `integral_cell_value_mul_laplacian_eq`.

### 2. Smooth periodic mollifiers (`AnalysisBase.Sobolev.TorusMollifier`)

Reuses `TorusDensity.smoothConvolution`, `Lp.young_convolution`, `Torus.W1p`, and `TorusW2p`:

- **(a) Smoothness & `L^p` packaging (`1 ≤ p ≤ ∞`):** `smoothConvolution_toTorus`, `smoothConvolution_eq_of_ae`, `smoothConvolution_toTorus_eq_of_ae`, `smoothConvolution_contDiff`, `smoothConvolution_continuous_toTorus`, `smoothConvolutionLp`, `smoothConvolutionLp_ae`, and agreement with `torusAverage` for `p ≠ ⊤` (`smoothConvolutionLp_eq_torusAverage`).
- **(b) Young `L^p` convolution bounds (`1 ≤ p ≤ ∞`):** `eLpNorm_smoothConvolution_le`, `eLpNorm_smoothConvolution_le_of_nonneg`, `norm_smoothConvolutionLp_le`, and `norm_mollify_le` (`‖ρ_ε ⋆ u‖_p ≤ ‖u‖_p`).
- **Canonical approximate identity:** `torusMollifier d ε` (`torusMollifier_pos`, `torusMollifier_nonneg`, `integral_torusMollifier`, `tendstoUniformlyOn_torusMollifier_compl`).
- **(c) Convergence:**
  - Filter-general and canonical `L^p` convergence for `1 ≤ p < ∞` (`tendsto_smoothConvolution_Lp`, `tendsto_mollify_Lp`).
  - Filter-general and canonical uniform convergence on `UnitAddTorus (Fin d)`, lifted to `EuclideanSpace ℝ (Fin d)`, and for `C(UnitAddTorus (Fin d), ℝ)` at any `1 ≤ p ≤ ∞` (`tendstoUniformly_smoothConvolution`, `tendstoUniformly_smoothConvolution_lift`, `tendstoUniformly_mollify`, `tendstoUniformly_mollify_lift`, `tendstoUniformly_mollify_continuousMap`).
- **(d) Commutation with weak derivatives & Sobolev norm convergence:**
  - Weak gradients of `W^{1,p}` / `W^{2,p}` functions for all `1 ≤ p ≤ ∞` (`derivToTorus_smoothConvolution_eq`, `partialDeriv_smoothConvolution_eq`, `gradient_ofSmooth_smoothConvolution_eq`, `gradient_ofSmooth_smoothConvolution_w2p_eq`).
  - Arbitrary integrable functions with `HasWeakDeriv` (`partialDeriv_smoothConvolution_of_hasWeakDeriv`).
  - Weak Hessians & Laplacians of `W^{2,p}` functions for all `1 ≤ p ≤ ∞` (`secondDeriv_smoothConvolution_eq`, `secondDerivToTorus_smoothConvolution_eq`, `hessian_ofSmooth_smoothConvolution_eq`, `laplacian_smoothConvolution_w2p_eq`, `laplacian_ofSmooth_smoothConvolution_eq`).
  - Distributional Laplacians (`HasWeakLaplacian`) for integrable functions and `L^p` elements (`1 ≤ p ≤ ∞`) (`smoothLaplacianToTorus_smoothConvolution_of_hasWeakLaplacian`, `smoothLaplacian_smoothConvolution_of_hasWeakLaplacian`).
  - `W^{1,p}` / `W^{2,p}` norm bounds (`1 ≤ p ≤ ∞`) and convergence (`1 ≤ p < ∞`) (`norm_ofSmooth_smoothConvolution_W1p_le`, `norm_ofSmooth_smoothConvolution_W2p_le`, `tendsto_mollify_W1p`, `tendsto_mollify_W2p`).

---

## Generalizations and Necessary Hypotheses

- **Full exponent range `1 ≤ p ≤ ∞` and dimension `d = 0`:** Construction, `CompleteSpace`, `norm_eq`, Schwarz symmetry, limit closure, Young bounds, uniform convergence, and all weak-derivative/Hessian/Laplacian commutation results hold for all `1 ≤ p ≤ ∞` (including `p = ∞`) and all `d : ℕ` (including `d = 0`).
- **Where finite/reflexive exponents are genuinely needed:**
  - `p ≠ ⊤` is required for `separableSpace`, `tendsto_smoothConvolution_Lp`, `tendsto_mollify_Lp`, `tendsto_mollify_W1p`, and `tendsto_mollify_W2p` because `L^∞(𝕋ᵈ)` is nonseparable and smooth approximations do not converge in `L^∞` for discontinuous functions (e.g., step functions).
  - `1 < p < ∞` is required for `reflexive`, `separableSpace_dual`, `exists_subseq_weakly_tendsto`, and `exists_w2p_of_bounded_weak_limit` because `L^1` and `L^∞` (hence `W^{2,1}` and `W^{2,∞}`) are nonreflexive.
  - `Continuous u` is required in `tendstoUniformly_smoothConvolution` / `tendstoUniformly_mollify`, since uniform limits of continuous functions must be continuous.
- **Filter generality:** Weak/strong limit closure (`hasWeakHessian_of_weak_limit`, `hasWeakHessian_of_strong_limit`), `tendsto_smoothConvolution_Lp`, `tendstoUniformly_smoothConvolution`, and `tendstoUniformly_smoothConvolution_lift` are stated over an arbitrary `[NeBot l]` / filter `l` rather than only sequences.

---

## Dropped / Existing Items & Reuse

- **Task 2(e) dropped:** The requirement "smooth periodic test functions suffice for weak derivatives: if `∫ u ∂ᵢφ = −∫ v φ` for all smooth periodic `φ`, then `v` is the weak derivative in the library's sense" is already proved in `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_integral_eq` (`lean/AnalysisBase/Sobolev/Torus.lean:346`). As instructed, it is not duplicated here and is instead reused together with `TorusDensity`.
- **Reused library and Mathlib results:**
  - `AnalysisBase.Sobolev.Torus` (`W1p`, `weakGradientGraph`, `testPairing`, `hasWeakDeriv_of_weak_limit`, `reflexive`, `separableSpace`, `separableSpace_dual`, `ofSmooth`, `norm_eq`).
  - `AnalysisBase.Sobolev.TorusDensity` (`smoothConvolution`, `torusSmoothPeak`, `torusAverage_ae_eq_smoothConvolution`, `torusAverage_tendsto`, `gradient_ofSmooth_smoothConvolution`, `continuous_convolution`).
  - `AnalysisBase.Domains.TorusSmoothing` / `TorusModel` / `TorusWeakDerivative` (`ae_eq_of_integral_smoothPeriodic_eq`, `torusQuotient_isOpenQuotientMap`, `integral_lift`, `HasWeakDeriv.integral_eq`).
  - `AnalysisBase.Lp.Young` (`young_convolution`) and `AnalysisBase.FunctionalAnalysis.Reflexive` (`reflexive_pi`, `reflexive_prod`, `reflexive_of_isClosed`, `exists_subseq_weakly_tendsto`).
  - Mathlib (`IsSymmSndFDerivAt`, `UniformContinuous`, `Measure.measurePreserving_neg`, `integral_integral_swap`).

---

## New Public Definitions Requiring Owner Approval

### Namespace `AnalysisBase.Sobolev.TorusW2p`
- `smoothPartialDeriv`, `smoothSecondDerivToTorus`, `smoothLaplacian`, `smoothLaplacianToTorus`
- `HasWeakHessian`, `HasWeakLaplacian`
- `Ambient`, `weakHessianGraph`, `W2p`
- `toW1p`, `gradW1p`, `value`, `gradient`, `hessian`, `laplacian`
- `ofWeakHessian`, `ofSmooth`
- `monoExponentLp`, `monoExponentW1p`, `monoExponent`

### Namespace `AnalysisBase.Sobolev.TorusMollifier`
- `smoothConvolutionLp`, `torusMollifier`

---

## Verification

All checks ran cleanly on the final committed files with zero `sorry`, zero custom axioms, zero errors, and zero warnings in either file beyond Mathlib's standard `imports Mathlib` module-system notice:

1. **Lean build & axiom check** (`python3 tools/mfg.py with-slot --light --purpose "build TORUS-W2P and check_axioms" -- sh -c 'lake build AnalysisBase.Sobolev.TorusW2p AnalysisBase.Sobolev.TorusMollifier check_axioms && lake exe check_axioms AnalysisBase.Sobolev.TorusW2p AnalysisBase.Sobolev.TorusMollifier'`):
   - `Build completed successfully (9069 jobs).`
   - `check_axioms: OK (601 declarations)`
2. **Line & column check:**
   - `lean/AnalysisBase/Sobolev/TorusW2p.lean: 828 lines, over100=[]`
   - `lean/AnalysisBase/Sobolev/TorusMollifier.lean: 996 lines, over100=[]`
3. **Proposal signature check:**
   - `Proposal check: Total=110 Quoted=110 Mismatched=0 Unlisted=0`
4. **Pre-flight (`python3 tools/mfg.py preflight`):**
   - `Pre-flight: no problems found.`
5. **Leftover / uncertainty:**
   - Nothing left unproved or unsure; `TorusW2p.monoExponent` / `monoExponentLp` / `monoExponentW1p` were added in `TorusW2p.lean` so `W^{2,q} ⊂ W^{2,p}` and `L^1` mollification bridges in `TorusMollifier.lean` work uniformly without modifying `Sobolev/Torus.lean`.
