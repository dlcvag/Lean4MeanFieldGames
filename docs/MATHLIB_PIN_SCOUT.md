# Mathlib Pin Scout: Post-`v4.35.0` Releases, `master`, and Upgrade Impact

Date: 12 November 2026. Agent: Antigravity. Task: `MATHLIB-PIN-SCOUT`.
Clone baseline: `0199b38d1c334d2a8f6f5aa31301946b363c2aed`, branch `work/MATHLIB-PIN-SCOUT`.
Surveyed without running `lake update` or modifying `lean-toolchain`, `lake-manifest.json`, or any Mathlib store.

---

## 1. Executive Summary & Release Status

### 1.1 Upstream Release Timeline (as of 12 November 2026)

| Target | Toolchain / Tag | Mathlib Commit | Date (UTC) | Status & Relationship to Lean4MFG |
|---|---|---|---|---|
| **Clone pin (`lake-manifest.json`)** | `v4.35.0` | `56a005855ea17e0b0958f73ec801ae140b0a1679` | 2026-10-13 | Latest official **stable** release (`prerelease = false`) of both Lean 4 (`2026-10-12`) and Mathlib4 |
| **Current `main` pin (with TauCeti)** | `v4.35.0` | `074063781836922cb02701cd12943c9f51731afa` | 2026-10-14 | 36 commits after `v4.35.0`, matching `TauCeti` tag `v4.35.0` (`1f9b4414105d`; see `docs/DEPENDENCY_PROBE.md`) |
| **Mathlib `v4.36.0-rc1`** | `v4.36.0-rc1` | `625d8914199bc567cca9b91f90e8e5afafa5ae51` | 2026-10-16 | Pre-release (`TauCeti` tag `v4.36.0-rc1`: `cebc9b6046b1`) |
| **Mathlib `v4.36.0-rc2`** | `v4.36.0-rc2` | `9d581dfff2e41de989072ea63abf3daf69311520` | 2026-10-28 | Latest pre-release (`TauCeti` tag `v4.36.0-rc2`: `e0610cce4004`, which pins Mathlib `1b1ccf4b088b`) |
| **Mathlib `master` HEAD surveyed** | `v4.36.0-rc2` | `e1545ebed97594477bbd88b2fe948ffce56e5af2` | 2026-11-12 | `+112` new `.lean` files, `-32` deleted expired-deprecation `.lean` files, `~6,108` modified `.lean` files relative to `v4.35.0` |

### 1.2 Headline Conclusions for the `Mathlib-upgrade` Task (`plan.md` §12)

1. **No new stable release has shipped yet.** Both `leanprover/lean4` and `leanprover-community/mathlib4` are at `v4.36.0-rc2` (pre-release). Under `plan.md` §12 (*"The library follows each stable Mathlib release"*), no upgrade is due until **stable `v4.36.0`** (and `TauCeti`'s corresponding `v4.36.0` tag) is published.
2. **None of Lean4MFG's proved `AnalysisBase` or `PDEBase` modules are superseded on `master`.** Full-tree comparison of `v4.35.0` (`10,781` blobs) against `v4.36.0-rc2` (`10,803` blobs) and `master` (`10,861` blobs), together with declaration-level diffs across `344` modified/new files in `Analysis/`, `MeasureTheory/`, `Probability/`, `Topology/`, and `Data/EReal/`, confirms that Mathlib still lacks:
   - weak-derivative Sobolev spaces $W^{1,p}(\Omega)$, $W_0^{1,p}(\Omega)$, $W^{k,p}(\Omega)$ on open sets, the torus, or cylinders;
   - multidimensional distributional $BV(\Omega)$, coarea, and perimeter theory;
   - Fenchel conjugates, biconjugation (Fenchel–Moreau), Fenchel–Rockafellar duality, and infimal convolution;
   - $L^p$ duality $(L^p(\mu))^* \simeqₗᵢ L^q(\mu)$ (`1 ≤ p < ∞`), $L^p$ reflexivity, Clarkson's inequalities, $L^p$ uniform convexity, Minkowski's integral inequality, and Kolmogorov–Riesz compactness;
   - Banach-space reflexivity (`IsReflexive`), Eberlein–Šmulian sequential weak compactness, and Radon–Riesz;
   - monotone variational inequalities (Minty, Stampacchia, Browder–Minty) and second-order elliptic, parabolic, HJB, or Fokker–Planck PDE theory.
3. **Valuable new upstream additions to adopt on upgrade (`v4.36.0`):**
   - `Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean` (**new**): density of $C_c^\infty(\mathbb{R}^d)$ in Schwartz space $\mathcal{S}(\mathbb{R}^d; F)$ (`SchwartzMap.dense_hasCompactSupport`);
   - `Mathlib/Analysis/Fourier/AddCircle.lean`: 6 new differentiability and `HasSum`/`tsum` Fourier-coefficient inversion theorems on `AddCircle T`;
   - `Mathlib/Topology/Connected/HausdorffMeasure.lean` (**new** in `rc2`): 10 1D Hausdorff measure lower bounds and compactness criteria on connected sets;
   - `Mathlib/Analysis/Convex/TriangleEquality.lean` (**new**): equality characterization $\bigl\|\sum_i v_i\bigr\| = \sum_i \|v_i\|$ via `SameRay ℝ`;
   - `Mathlib/Data/EReal/Basic.lean` & `DedekindCut.lean` (**new**): `Real.coeOrderEmbedding` and rational-cut inequality characterizations on `EReal`;
   - `Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean` (**new**): the **Kolmogorov extension theorem** (`projectiveLimit`, `isProbabilityMeasure_projectiveLimit`) for stochastic processes;
   - `Mathlib/MeasureTheory/Measure/TotalVariation/Basic.lean`: exact Radon–Nikodym + singular-part formula for total-variation distance `etvDist`.
4. **Two high-impact breaking/definitional changes to handle in the upgrade task:**
   - **`MeasureTheory.UniformIntegrable` changed from a `def` (`∧` + `∃ C : ℝ≥0, …`) to a `structure` (`unifIntegrable`, `iSup_eLpNorm_lt`)** in `rc2`/`master`: breaks proof construction in `lean/AnalysisBase/Lp/DunfordPettis.lean` (and any tuple projections in `lean/AnalysisBase/Lp/ValleePoussin.lean`), and alters a Mathlib definition inside the public statement closure of `Challenges/AnalysisBase/Lp/ValleePoussin.lean` and `Challenges/AnalysisBase/Lp/DunfordPettis.lean`.
   - **Library-wide `enorm` → `eNorm` (`2026-11-06`) and `nnnorm` → `nnNorm` (`2026-10-31`) rename:** adds deprecation warnings across **34 files on `main` (`enorm`)** and **5 files on `main` (`nnnorm`)**, making `v4.36.0` an ideal batch-cleanup pass (`plan.md` §12 step 5).
5. **One active open PR (`#45868`, opened `2026-11-10`) directly overlaps `Spec/Convex/Basic.lean`:**
   - `feat(Geometry/Convex): add subgradients` introduces `Convexity.effectiveDomain`, `Convexity.IsProper`, and `Convexity.subdifferential` for `WithBot (WithTop R)` (= `EReal` when `R = ℝ`), plus Fermat's rule and sum/pullback rules. If merged before a future upgrade, replacing `AnalysisBase.Convex.IsProper` and `AnalysisBase.Convex.subdifferential` will require cross-family re-audit and owner re-approval under `plan.md` §12 step 6.

---

## 2. Detailed Survey by Mathematical Area

### 2.1 Sobolev Spaces

#### Already in `v4.35.0` (baseline check)
- **`Mathlib/Analysis/Distribution/Sobolev.lean`** (Moritz Doll, 2026): defines whole-space Fourier/Bessel-potential Sobolev spaces `TemperedDistribution.besselPotential`, `TemperedDistribution.MemSobolev`, and `BesselPotentialSpace` on finite-dimensional real inner product spaces (`F` a complex normed space), proving `SchwartzMap.memSobolev`, `memSobolev_two_iff_fourier`, `MemSobolev.lineDerivOp`, and `MemSobolev.laplacian`.
- **`Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`** (van Doorn–Macbeth): proves the Euclidean Gagliardo–Nirenberg–Sobolev inequalities `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` ($q^{-1} = p^{-1} - n^{-1}$, $1 \le p < n$) and `eLpNorm_le_eLpNorm_fderiv_of_le` on compactly supported $C^1$ functions.

#### Added or Changed in `v4.36.0-rc2` and `master`
1. **Circle Fourier differentiability and `HasSum` coefficient inversion (`Mathlib/Analysis/Fourier/AddCircle.lean`, `rc2` + `master`):**
   - New theorems: `differentiableAt_fourier`, `differentiable_fourier`, `fourierCoeff_const`, `fourierCoeff_eq_of_hasSum_of_summable_norm`, `fourierCoeff_eq_of_hasSum`, `fourierCoeff_tsum_fourier_smul`.
   - Plus `FourierTransform.fourier_sub` and `fourierInv_sub` in `Mathlib/Analysis/Fourier/Notation.lean` (post-`rc2` `master`).
   - **Affected files / plans:** `lean/AnalysisBase/Sobolev/TorusFourier.lean`, `docs/TORUS_SOBOLEV.md`, and `docs/ELLIPTIC_PLAN.md` (Fourier multiplier / $H^2(\mathbb{T}^d)$ regularity proofs on the torus).
2. **Module-system visibility change on GNS constants (`Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`, post-`rc2` `master`):**
   - `lintegralPowLePowLIntegralFDerivConst`, `eLpNormLESNormFDerivOneConst`, `SNormLESNormFDerivOfEqConst`, and `eLpNormLESNormFDerivOfLeConst` changed from `irreducible_def` to `@[no_expose] def`. Theorem signatures `eLpNorm_le_eLpNorm_fderiv_of_eq` and `eLpNorm_le_eLpNorm_fderiv_of_le` are unchanged.
   - **Affected files / plans:** `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean`, `lean/AnalysisBase/BoundedVariation/SobolevInequalities.lean`, `docs/SOBOLEV_PORT_PLAN.md` (check that neither file unfolds the old `*_def` irreducible equation lemmas).
3. **Pointwise convolution bound rename (`Mathlib/Analysis/Convolution.lean`, post-`rc2` `master`):**
   - `MeasureTheory.enorm_convolution_le` renamed to `MeasureTheory.eNorm_convolution_le` (`@[deprecated (since := "2026-11-06")]` alias kept).
   - **Affected files / plans:** `lean/AnalysisBase/Lp/Young.lean`, `lean/AnalysisBase/Lp/KolmogorovRiesz.lean` (both call `enorm_convolution_le` directly), `lean/AnalysisBase/Domains/PeriodicConvolution.lean`, `lean/AnalysisBase/Sobolev/TorusDensity.lean`, `lean/AnalysisBase/Sobolev/CylinderDensity.lean`.

#### Still Absent on `master` and in Open PRs
- Weak-derivative Sobolev spaces $W^{1,p}(\Omega)$, $W_0^{1,p}(\Omega)$, $W^{k,p}(\Omega)$ on open sets $\Omega \subseteq \mathbb{R}^d$, Meyers–Serrin density, Stampacchia chain/lattice rules, difference quotients, Rellich–Kondrachov, Morrey's inequality, and boundary trace operators.
- **Impact:** Confirms `docs/SOBOLEV_PORT_PLAN.md`, `docs/EXTERNAL_SOURCES_PLAN.md` (importing `TauCeti.Analysis.Sobolev.*` via `Interface/`), and our `lean/AnalysisBase/Sobolev/{Torus*,Cylinder*,Box*}` modules remain completely non-redundant. (`TemperedDistribution.BesselPotentialSpace` is complex-valued and whole-space Fourier-based, so it should **not** replace our real closed-graph `W1p` specifications.)

---

### 2.2 Distributions and Schwartz Spaces

#### Already in `v4.35.0` (baseline check)
- `Mathlib/Analysis/Distribution/TestFunction.lean`: bundled $C_c^n(\Omega; F)$ (`TestFunction Ω F n`, notation `𝓓^{n}(Ω, F)`, `𝓓(Ω, F)`) with canonical LF topology.
- `Mathlib/Analysis/Distribution/Distribution.lean`: vector-valued distributions `Distribution Ω F n` (`𝓓'^{n}(Ω, F) := 𝓓^{n}(Ω, ℝ) →L_c[ℝ] F`), `Distribution.ofFun`, `Distribution.mapCLM`.
- `Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean` & `BumpFunction/Convolution.lean`: fundamental lemma of the calculus of variations `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
- `Mathlib/Analysis/Distribution/TemperedDistribution.lean`: `𝓢'(E, F)` with distributional `fderivD`, `lineDerivOp`, `laplacian`, and `fourierTransformCLM`.

#### Added or Changed in `v4.36.0-rc2`, `master`, and Open PRs
1. **Density of $C_c^\infty$ in Schwartz space (`Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean`, NEW on post-`rc2` `master`):**
   - Adds `SchwartzMap.tendsto_seminorm_smulLeftCLM_comp_smul_sub`, `SchwartzMap.tendsto_smulLeftCLM_comp_smul`, and `SchwartzMap.dense_hasCompactSupport : Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)}`.
   - **Affected files / plans:** `docs/SOBOLEV_PORT_PLAN.md` (bridges whole-space Schwartz/Fourier identities to compactly supported smooth test functions $C_c^\infty(\mathbb{R}^d)$) and future harmonic-analysis / Calderón–Zygmund interfaces.
2. **Typeclass cleanup on `TestFunction` (`Mathlib/Analysis/Distribution/TestFunction.lean`, post-`rc2` `master`):**
   - `IsZeroApply`, `IsAddApply`, `IsNegApply`, `IsSubApply`, and `IsSMulApply` instances updated to the simplified single-type parameter signature (`IsAddApply 𝓓^{n}(Ω, F)`).
3. **Relevant open PRs in flight (not yet merged):**
   - **PR `#37350`** (`feat(Analysis/Distribution): define the map from test functions to Schwartz functions`): continuous linear inclusion `𝓓(Ω, F) →L[ℝ] 𝓢(E, F)`, needed to restrict `𝓢'(E, F)` to `𝓓'(Ω, F)` and prove injectivity via `dense_hasCompactSupport`.
   - **PR `#45482`** (`the Schwartz space on a finite-dimensional space is separable`, updated `2026-10-29`).
   - **PR `#36595`** (`polynomially bounded locally integrable functions define tempered distributions`, updated `2026-10-05`).
   - **PR `#41634`** (`scalar multiplication as a CLM on classical distributions`, updated `2026-10-07`).

#### Still Absent on `master`
- Distributional differentiation (`fderiv` / `lineDeriv` / `div`) on classical open-set distributions `𝓓'(Ω, F)` (`Distribution.lean` still notes *"Right now, this file contains very few mathematical statements"*), positive distributions = Radon measures (Riesz–Schwartz), and periodic distributions on $\mathbb{T}^d$.
- **Impact:** `docs/BV_PLAN.md`, `docs/BV_CYLINDER_SPEC_PLAN.md`, and `docs/SOBOLEV_PORT_PLAN.md` should keep direct `ContDiff` + `HasCompactSupport` test-function predicates in `Spec/` rather than coupling public statements to `TestFunction Ω ℝ ⊤` / `Distribution Ω ℝ ⊤`.

---

### 2.3 Bounded Variation (BV), Vector Measures, and Geometric Measure Theory

#### Added or Changed in `v4.36.0-rc2`, `master`, and Open PRs
1. **Connectedness & 1D Hausdorff measure (`Mathlib/Topology/Connected/HausdorffMeasure.lean`, NEW in `v4.36.0-rc2`):**
   - Adds 10 theorems bounding `edist` and `ediam` by `μH[1] s` on preconnected sets (`IsPreconnected.edist_le_hausdorffMeasure`, `IsPreconnected.ediam_le_hausdorffMeasure`, `IsPreconnected.le_hausdorffMeasure_of_le_edist`) and deducing total boundedness / compactness when `μH[1] s < ∞` (`IsPreconnected.totallyBounded_of_hausdorffMeasure_lt_top`, `IsPreconnected.isCompact_of_hausdorffMeasure_lt_top_isComplete`) and total disconnectedness when `μH[d] s < ∞` for $d < 1$.
   - **Affected files / plans:** `AnalysisBase/GeometricMeasure`, `docs/LIPSCHITZ_DOMAIN_PLAN.md`, and `docs/BV_PLAN.md` (1D curve/rectifiability and boundary measure infrastructure).
2. **Relaxed scalar-tower assumptions in 1D BV (`Mathlib/Analysis/BoundedVariation.lean`, post-`rc2` `master`):**
   - `eVariationOn_bilinear_comp_le`, `BoundedVariationOn.bilinear_comp`, and `LocallyBoundedVariationOn.bilinear_comp` drop `[IsScalarTower ℝ 𝕜 F]`.
   - **Affected files / plans:** `lean/AnalysisBase/BoundedVariation/Sectional.lean`, `SectionalBridge.lean`, `lean/AnalysisBase/Sobolev/SobolevLines.lean` (harmless hypothesis removal; simplifies call sites if used).
3. **Total-variation distance via Radon–Nikodym + singular part (`Mathlib/MeasureTheory/Measure/TotalVariation/Basic.lean`, `rc2` + `master`):**
   - Adds `etvDist_eq_lintegral_eNorm_rnDeriv_of_ac` and `etvDist_eq_lintegral_eNorm_rnDeriv_add_singularPart` ($d_{\mathrm{TV}}(\mu, \nu) = \int \|1 - d\mu/d\nu\|_e\,d\nu + \mu_{\perp}(\Omega)$), plus `sum_eNorm_setIntegral_le_variation_withDensity` in `VectorMeasure/WithDensityVec.lean`.
   - **Affected files / plans:** `lean/AnalysisBase/BoundedVariation/VariationDensity.lean`, `DerivativeInterface.lean`, `docs/BV_PLAN.md` §2.2 (anisotropic cylinder Lebesgue decomposition into `rnDeriv` + `singularPart`), and `AnalysisBase/Transport`.
4. **`enorm` → `eNorm` rename across `Mathlib/MeasureTheory/VectorMeasure/*` (post-`rc2` `master`, deprecated `2026-11-06`):**
   - `VectorMeasure.enorm_measure_le_variation` → `eNorm_measure_le_variation`; `VectorMeasure.enorm_integral_le_lintegral_enorm` → `eNorm_integral_le_lintegral_eNorm`; `enorm_setIntegral_le_*` → `eNorm_setIntegral_le_*`; `variation_le_of_forall_enorm_le` → `variation_le_of_forall_eNorm_le`.
   - **Affected files:** All **8** proved BV modules on `main`: `lean/AnalysisBase/BoundedVariation/{BoxCompactness,Coarea,DerivativeInterface,SmoothVariation,SmoothVariationLemmas,SobolevInequalities,VariationDensity,WeakApproximation}.lean` (`111` total `enorm_*` occurrences across those 8 files).
5. **Active open PR `#42103` (`prove finiteness of variation of vector measures in finite-dimensional spaces`):**
   - Registers `instance IsFiniteMeasure μ.variation` for any `μ : VectorMeasure X V` when `[FiniteDimensional ℝ V]`.
   - **Affected files / plans:** Directly simplifies finite-variation arguments in `lean/AnalysisBase/BoundedVariation/{DerivativeInterface,VariationDensity,WeakApproximation}.lean` and `docs/BV_PLAN.md` §2.1 (where `HasBVGradient` currently tracks finite total variation explicitly; note that `Spec/BoundedVariation/Basic.lean` itself remains clean).

---

### 2.4 Convex Analysis and Convex Conjugates

#### Added or Changed in `v4.36.0-rc2`, `master`, and Open PRs
1. **Triangle-equality characterization (`Mathlib/Analysis/Convex/TriangleEquality.lean`, NEW on post-`rc2` `master`, + `Normed/Module/Normalize.lean`):**
   - Adds `norm_sum_eq_iff_pairwise_sameRay`, `norm_sum_eq_iff_exists_smul`, `norm_sum_eq_of_pairwise_sameRay`, `normalize_eq_of_pairwise_sameRay`, and `sameRay_iff_normalize_eq`.
   - **Affected files / plans:** Strict-convexity and equality-case arguments in `lean/AnalysisBase/FunctionalAnalysis/RadonRiesz.lean` and `lean/AnalysisBase/Lp/{Clarkson,ClarksonSecond,DualitySaturation}.lean`.
2. **Extended-real order embeddings and rational cuts (`Mathlib/Data/EReal/Basic.lean` & `DedekindCut.lean`, post-`rc2` `master`):**
   - Adds `Real.coeOrderEmbedding : ℝ ↪o EReal`, `EReal.le_of_forall_lt_ratCast_imp_le`, `EReal.le_of_forall_ratCast_lt_imp_le`, and `EReal.dedekindCutOrderIso : DedekindCut ℚ ≃o EReal`.
   - Note: `SMul ℝ EReal` is **still absent** on `master`, confirming the design in `docs/CONVEX_DUALITY_PLAN.md` and `lean/AnalysisBase/Spec/Convex/Basic.lean`.
   - **Affected files / plans:** Can shorten `EReal` `sSup`/`sInf` approximation proofs in `lean/AnalysisBase/Convex/{Conjugate,Biconjugation,Duality,FenchelRockafellar}.lean`.
3. **Extended Minkowski gauge & Hahn–Banach local continuity (`EGauge.lean`, `Topology/Algebra/Module/FiniteDimension.lean`, `rc2` + `master`):**
   - Adds `le_smul_of_le_egauge_unitBall_le_mul`, `egauge_unitBall_le_mul_of_le_smul`, and renames `LinearMap.continuous_of_nonzero_on_open` → `LinearMap.continuous_of_ne_zero_on_open` (deprecated `2026-10-13`).
   - Deprecates `minCardFinsetOfMemConvexHull*` in `Mathlib/Analysis/Convex/Caratheodory.lean` (`2026-10-14`, 0 hits in `lean/`).
4. **CRITICAL Open PR Watch — PR `#45868` (`feat(Geometry/Convex): add subgradients`, opened `2026-11-10`, non-draft):**
   - Adds `Mathlib/Geometry/Convex/Fun/Proper.lean` (`Convexity.effectiveDomain`, `Convexity.IsProper`) and `Mathlib/Geometry/Convex/Fun/Subgradient/Basic.lean` (`Convexity.subdifferentialWithin` and `Convexity.subdifferential` along a bilinear pairing `p : M →ₗ[R] N →ₗ[R] R` for `f : M → WithBot (WithTop R)`, proving `isConvexSet_subdifferentialWithin`, sum/pullback calculus, and Fermat's rule `Convexity.IsProper.zero_mem_subdifferential_iff`). Note also open PR `#39168` (`subgradient characterization for |·| and ℓ¹`).
   - **Comparison with Lean4MFG:** Since `EReal` is `WithBot (WithTop ℝ)`, `Convexity.IsProper` (`∀ x, ⊥ < f x` and `{x | f x < ⊤}.Nonempty`) is mathematically equivalent to `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean:26`), and `Convexity.subdifferential` specialized to the canonical pairing `(StrongDual ℝ E) →ₗ[ℝ] E →ₗ[ℝ] ℝ` matches `AnalysisBase.Convex.subdifferential` (`Basic.lean:30`). However, Mathlib still has **no** Fenchel `conjugate`, Fenchel–Moreau biconjugation, Fenchel–Rockafellar duality, or `infConvolution`.
   - **Affected files / plans:** `lean/AnalysisBase/Spec/Convex/Basic.lean`, `lean/AnalysisBase/Convex/{Subgradients,Optimality,Calculus,Interfaces}.lean`, `Challenges/AnalysisBase/Convex/*.lean`, and `docs/CONVEX_DUALITY_PLAN.md`. Under `plan.md` §12 step 6, if `#45868` merges into a future stable Mathlib release, migrating `Spec/Convex/Basic.lean` to `Convexity.IsProper` / `Convexity.subdifferential` will alter formal challenge types and require cross-family re-audit and owner re-approval.

---

### 2.5 Weak Topologies and Functional Analysis

#### Added or Changed in `v4.36.0-rc2`, `master`, and Open PRs
1. **Removal of 6-month-expired `deprecated_module` stubs (post-`rc2` `master`):**
   - Deleted files:
     - `Mathlib/Topology/Algebra/Module/WeakDual.lean` (canonical path: `Mathlib/Topology/Algebra/Module/Spaces/WeakDual.lean`)
     - `Mathlib/Topology/Algebra/Module/StrongTopology.lean` (canonical path: `Mathlib/Topology/Algebra/Module/Spaces/StrongDual.lean` / `UniformConvergenceCLM.lean`)
     - `Mathlib/Analysis/Normed/Operator/Compact.lean` (canonical path: `Mathlib/Analysis/Normed/Operator/Compact/*.lean`)
     - `Mathlib/Analysis/Normed/Operator/FredholmAlternative.lean` (canonical path: `Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean`)
   - Also removed expired aliases `ContinuousLinearMap.toWOT_apply`, `continuous_toWOT`, `toWOTCLM` from `Mathlib/Analysis/LocallyConvex/WeakOperatorTopology.lean` (`rc2`).
   - **Affected files / plans:** Zero Lean build breakage in `lean/` or `Challenges/` because every file uses `import Mathlib` (verified: 0 specific `import Mathlib.*` lines in `lean/`, `Challenges/`, or `examples/`). Update file-path citations in `docs/CONVEX_DUALITY_PLAN.md` if regenerated.
2. **Bundled point-evaluation map & Banach–Steinhaus / finite-dimensional completeness (`rc2` + `master`):**
   - `ContinuousLinearMap.applyₗ : E →ₛₗ[σ₁₂] (E →SL[σ₁₂] F) →L[𝕜₂] F` (`Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean`, `rc2`).
   - `NormedSpace.equicontinuous_tfae` (`Operator/NormedSpace.lean`), `WithSeminorms.equicontinuous_tfae` (`LocallyConvex/WithSeminorms.lean`), `banach_steinhaus_iSup_nnNorm` (`Operator/BanachSteinhaus.lean`), and `nonlinearRightInverseOfSurjective` (`Operator/Banach.lean`).
   - `FiniteDimensional.complete` → `FiniteDimensional.completeSpace`, `Submodule.closed_of_finiteDimensional` → `Submodule.isClosed_of_finiteDimensional`, `AffineSubspace.closed_of_finiteDimensional` → `AffineSubspace.isClosed_of_finiteDimensional` (deprecated `2026-10-29` / `2026-11-03`).
   - **Affected files:** `lean/AnalysisBase/BoundedVariation/SmoothVariationLemmas.lean` (calls `FiniteDimensional.complete`, 1 hit); `lean/AnalysisBase/FunctionalAnalysis/{Reflexive,ReflexiveGeneral,WeakClosure,WeakConvergence}.lean` (can optionally simplify evaluation maps with `ContinuousLinearMap.applyₗ`).
3. **Open PRs in flight:**
   - **PR `#33134`** (`feat(Normed/Module/WeakDual): add Goldstine lemma`): directly overlaps weak-* density of the canonical unit-ball image in `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean`.
   - **PR `#26339`** (`Banach Dieudonné Lemma` in `Analysis/Normed/Module/WeakDual.lean`) and **PR `#45494`** (`cylinder σ-algebra on the weak dual`).

#### Still Absent on `master`
- Normed-space reflexivity (`IsReflexive`), Eberlein–Šmulian sequential weak compactness on reflexive spaces, Kakutani's theorem, Milman–Pettis, and Radon–Riesz (`lean/AnalysisBase/FunctionalAnalysis/{Reflexive,ReflexiveGeneral,WeakClosure,WeakConvergence,RadonRiesz}.lean` remain wholly needed).

---

### 2.6 $L^p$ Spaces, $L^p$ Duality, and Uniform Integrability

#### Still Absent on `master` and in Open PRs
- **Zero overlap with our proved $L^p$ theorems:** Mathlib `master` still has no $(L^p(\mu))^* \simeqₗᵢ L^q(\mu)$ duality equivalence (`1 ≤ p < ∞`, finite or $\sigma$-finite), no $L^p$ reflexivity, no Clarkson's first or second inequality, no `UniformConvexSpace (Lp ℝ p μ)`, no Minkowski integral inequality, no Kolmogorov–Riesz compactness theorem, no Nemytskii continuity theorem, no de la Vallée-Poussin criterion, and no Dunford–Pettis theorem. (Open PR `#41474` proves separability of the measure space descends from nontrivial `Lp`, and `#45445` detects finite `PiLp` norms via conjugate pairings.)

#### Breaking & Deprecation Changes in `MeasureTheory/Function/*` (`rc2` + `master`)
1. **`MeasureTheory.UniformIntegrable` refactored from `def` to `structure` (`Mathlib/MeasureTheory/Function/UniformIntegrable.lean`, `rc2` + `master`):**
   - **Old (`v4.35.0` & `07406378`):**
     `def UniformIntegrable {_ : MeasurableSpace α} (f : ι → α → β) (p : ℝ≥0∞) (μ : Measure α) : Prop := UnifIntegrable f p μ ∧ ∃ C : ℝ≥0, ∀ i, eLpNorm (f i) p μ ≤ C`
   - **New (`rc2` & `master`):**
     `structure UniformIntegrable (f : ι → α → β) (p : ℝ≥0∞) (μ : Measure α) : Prop where` with fields `protected unifIntegrable : UnifIntegrable f p μ` and `protected iSup_eLpNorm_lt : ⨆ i, eLpNorm (f i) p μ < ∞`.
   - Also in `UniformIntegrable.lean`:
     - `UnifIntegrable` and `UniformIntegrable` drop the explicit-implicit `{_ : MeasurableSpace α}` binder before `f` (inferring `[MeasurableSpace α]` before `μ : Measure α`);
     - `UnifIntegrable.add` drops `(hp : 1 ≤ p)`;
     - `UnifIntegrable.mk_iff` is deprecated (`2026-10-10`) for `unifIntegrable_iff_tendsto`;
     - `tendsto_Lp_finite_of_tendsto_ae_of_meas` is **removed** (superseded by the `AEStronglyMeasurable` Vitali theorem `tendsto_Lp_finite_of_tendsto_ae`);
     - `uniformIntegrable_of_isEmpty` is added.
   - **Affected files (will break or change elaborated statement closure on upgrade):**
     - `lean/AnalysisBase/Lp/DunfordPettis.lean` (line 157 constructs `UniformIntegrable f 1 μ := ⟨hui, ⟨⟨B, hB0⟩, fun n => …⟩⟩`, which **breaks** because field 2 is now `⨆ i, eLpNorm (f i) 1 μ < ∞` rather than `∃ C : ℝ≥0, …`; lines 147, 225 also mention `UnifIntegrable`);
     - `lean/AnalysisBase/Lp/ValleePoussin.lean` (lines 32–38, 111–195 prove and consume `UniformIntegrable f 1 μ`; any `.1` / `.2` destructuring must switch to `.unifIntegrable` / `.iSup_eLpNorm_lt`);
     - `Challenges/AnalysisBase/Lp/ValleePoussin.lean` (lines 24, 35) and `Challenges/AnalysisBase/Lp/DunfordPettis.lean` (line 26): both challenges have `{_ : MeasurableSpace α}` and `UniformIntegrable` / `UnifIntegrable` in their **public signatures**. Check implicit binder order with `CheckChallenge.lean`, and note that their Mathlib dependency closure changes (`plan.md` §12 line 910).
     - `lean/AnalysisBase/Lp/AeLimits.lean` (lines 38, 46, 214) and `lean/AnalysisBase/Lp/Vitali.lean` (line 71): use `UnifIntegrable` (check binder order if `@UnifIntegrable` is ever applied explicitly).
2. **Egorov theorem strengthened to `AEStronglyMeasurable` / `AEMeasurable` (`Mathlib/MeasureTheory/Function/Egorov.lean`, `rc2` + `master`):**
   - `tendstoUniformlyOn_of_ae_tendsto'` drops limit measurability `hg` and weakens `hf` to `AEStronglyMeasurable`; adds `tendstoUniformlyOn_of_ae_tendsto_of_aemeasurable_edist` and `tendstoUniformlyOn_of_ae_tendsto_of_aemeasurable_edist'` on `NullMeasurableSet s μ`.
   - **Affected files:** `lean/AnalysisBase/Lp/Vitali.lean:44` (already encountered and patched during the 36-commit bump to `07406378` on `main`, per `docs/DEPENDENCY_PROBE.md`; on a future statement cleanup `Vitali` can drop its now-unused `hg` hypothesis).
3. **`SimpleFunc.ofMonotone` / `ofAntitone` (`Mathlib/MeasureTheory/Function/SimpleFunc.lean`, `rc2` + `master`):**
   - Constructs `SimpleFunc` directly from monotone/antitone finite-range functions on linear orders; minor convenience for layer-cake / truncation proofs in `AnalysisBase/Lp` and `BoundedVariation`.
4. **Systematic `enorm` → `eNorm` and `nnnorm` → `nnNorm` deprecations (`LpSeminorm/*`, `LpSpace/*`, `L1Space/*`, `Holder.lean`, `LocallyIntegrable.lean`, `PiLp.lean`, `ProdLp.lean`):**
   - Deprecates `Lp.enorm_def`, `eLpNorm_one_eq_lintegral_enorm`, `eLpNorm_eq_lintegral_rpow_enorm_toReal`, `lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top`, `eLpNorm_le_of_ae_enorm_bound`, `eLpNormEssSup_le_of_ae_enorm_bound`, `eLpNorm_mono_enorm_ae`, `enorm_integral_le_lintegral_enorm`, `ofReal_integral_norm_eq_lintegral_enorm`, `PiLp.enorm_apply_le`, etc., in favor of `eNorm` / `nnNorm` spelling.
   - **Affected files:** **34 files on `main` (`12` in this clone)** — full inventory in Section 3.2 below.

---

### 2.7 PDE, Spectral Theory, Stochastic Processes, and Fixed Points

1. **Finite-dimensional & compact self-adjoint spectral bases (`Mathlib/Analysis/InnerProductSpace/Spectrum.lean`, `rc2` + `master`, and draft PR `#45543`):**
   - `Spectrum.lean` adds `ContinuousLinearMap.IsSymmetric.eigenvalues` and `eigenvectorBasis : OrthonormalBasis (Fin n) 𝕜 E` (and `Rayleigh.lean` adds `IsSelfAdjoint.spectralRadius_eq_nnNorm`).
   - Draft **PR `#45543`** (`Add eigenvectorBasis for compact self-adjoint operators`, updated `2026-11-01`) constructs a Hilbert `OrthonormalBasis` of eigenvectors for compact self-adjoint operators on infinite-dimensional Hilbert spaces.
   - **Affected files / plans:** `docs/ELLIPTIC_PLAN.md` §1.4 (Hilbert basis of eigenfunctions of $-\operatorname{div}(A\nabla\cdot)$ on $L^2(\mathbb{T}^d)$) and the queued `FA-SPECTRAL-COMPACT` packet (`docs/EXTERNAL_SOURCES_PLAN.md` line 140). If `#45543` lands before `FA-SPECTRAL-COMPACT` runs, much of `FA-SPECTRAL-COMPACT` reduces to a thin wrapper.
2. **Kolmogorov Extension Theorem (`Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean` & `Measure/AddContent/CompactSystem.lean`, NEW on post-`rc2` `master`):**
   - Adds `MeasureTheory.projectiveLimit`, `isProjectiveLimit_projectiveLimit`, `isFiniteMeasure_projectiveLimit`, and `isProbabilityMeasure_projectiveLimit` for projective families of inner-regular finite/probability measures on arbitrary index sets `ι`.
   - **Affected files / plans:** `AnalysisBase/Stochastic` (`book/structure.toml`), `MARKOV-PROBE` (`docs/EXTERNAL_SOURCES_PLAN.md` lines 99, 152), and probabilistic/McKean–Vlasov MFG foundations (removes the need to vendor or prove Kolmogorov extension when constructing canonical path-space laws).
3. **Brouwer's Fixed-Point Theorem in Flight (open PR `#36770`, non-draft):**
   - Formalizes Brouwer's fixed-point theorem and invariance of domain on $\mathbb{R}^n$.
   - **Affected files / plans:** `AnalysisBase/FixedPoints` (currently unbuilt; upstream of Schauder/Schaefer/Kakutani fixed-point theorems), `MFG/FiniteState` Nash-equilibrium existence, `docs/STATIONARY_EXISTENCE_PLAN.md`, and `docs/TIME_DEPENDENT_EXISTENCE_PLAN.md`.
4. **Linear-quadratic / Gaussian / ODE status (`Gaussian/Multivariate.lean`, `ODE/PicardLindelof.lean`, `Matrix/*`):**
   - `Gaussian/Multivariate.lean` had only a 4-line `CFC.sqrt_of_not_nonneg` proof simplification; Mathlib still lacks the explicit Lebesgue `withDensity` PDF of `multivariateGaussian` for `S.PosDef` and still has zero matrix Riccati modules (`Analysis/Matrix/Order.lean` deprecated `posSemidef_is_closed` in favor of `isClosed_setOfPred_posSemidef` on `2026-10-28`).
5. **PDE & Variational Inequalities:**
   - Still zero elliptic, parabolic, Hamilton–Jacobi, Fokker–Planck, or monotone variational inequality modules in Mathlib (`LaxMilgram.lean` had zero declaration changes). All of `lean/AnalysisBase/Monotone/*`, `lean/PDEBase/*`, `TauCeti`, `EllipticPDE`, and `vendor/` remain unaffected as mathematical targets.

---

## 3. Operational Feed for the `Mathlib-upgrade` Task (`plan.md` §12)

### 3.1 Dependency Lockstep Constraint (`TauCeti`, `EllipticPDE`, Paper Packages)

- **`TauCeti` pin alignment:** `TauCeti`'s release tags do **not** pin Mathlib's exact release tag SHA: `TauCeti` `v4.35.0` pinned Mathlib `074063781836` (36 commits after Mathlib `v4.35.0`), and `TauCeti` `v4.36.0-rc2` (`e0610cce4004`) pins Mathlib `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` (`inputRev: "master"`, rather than Mathlib `v4.36.0-rc2` `9d581dfff2e4`). When stable `v4.36.0` is released, the `Mathlib-upgrade` task must read `TauCeti`'s `v4.36.0` `lake-manifest.json` first and build the new read-only store `~/WorkLocal/lean4mfg/mathlib-store/v4.36.0-<rev>/` at **`TauCeti`'s exact Mathlib commit**.
- **`EllipticPDE` compatibility:** Check whether `EllipticPDE` has published a `v4.36.0`-compatible tag incorporating the `EllipticPdes/Embedding/Morrey.lean:546` fix (`docs/DEPENDENCY_PROBE.md` line 37), and audit `UniformIntegrable` / `enorm` / `nnnorm` occurrences if patching locally.
- **Paper packages:** After updating the root `lean-toolchain` and `lake-manifest.json` in the upgrade worktree, run `python3 tools/mfg.py sync-packages` so every `examples/<Slug>/` manifest stays synchronized.

### 3.2 Exact Project Files Requiring Edits or Review on Upgrade to `v4.36.0`

| Impact Category | Project Files Affected (on `main`) | Action in `Mathlib-upgrade` Task |
|---|---|---|
| **Hard compile break (`UniformIntegrable` `def` → `structure`)** | `lean/AnalysisBase/Lp/DunfordPettis.lean` (L157); check `lean/AnalysisBase/Lp/ValleePoussin.lean` (L37, L113+) | Replace `⟨hui, ⟨⟨B, hB0⟩, …⟩⟩` with `{ unifIntegrable := hui, iSup_eLpNorm_lt := … }` (or `uniformIntegrable_iff` constructor helper) and replace `.1`/`.2` with `.unifIntegrable`/`.iSup_eLpNorm_lt` |
| **Public statement closure change (`UniformIntegrable` / `UnifIntegrable`)** | `Challenges/AnalysisBase/Lp/ValleePoussin.lean`, `Challenges/AnalysisBase/Lp/DunfordPettis.lean` | Verify `CheckChallenge.lean` binder matching (`{_ : MeasurableSpace α}` order) and flag both notes for full re-audit / re-approval rather than automatic closure carry-over |
| **Already patched between `56a00585` and `07406378`** | `lean/AnalysisBase/Lp/Vitali.lean:44`, `lean/AnalysisBase/Convex/CouplingPrimitive.lean:45` | Already applied on `main` (`07406378`); later consider dropping unused limit-measurability `hg` in `Vitali` |
| **`FiniteDimensional.complete` deprecation (`2026-10-29`)** | `lean/AnalysisBase/BoundedVariation/SmoothVariationLemmas.lean` | Rename to `FiniteDimensional.completeSpace` |
| **`enorm` → `eNorm` deprecations (`2026-11-06`, 34 files on `main`)** | `lean/AnalysisBase/BoundedVariation/{BoxCompactness,Coarea,DerivativeInterface,SmoothVariation,SmoothVariationLemmas,SobolevInequalities,VariationDensity,WeakApproximation}.lean` (8 files); `lean/AnalysisBase/Domains/{BoxGreen,BoxIntegrationByParts,PeriodicConvolution}.lean` (3 files); `lean/AnalysisBase/Lp/{CaratheodoryComposition,Clarkson,ClarksonSecond,DualitySaturation,DualitySigmaFinite,GrowthExponents,KolmogorovRiesz,Lyapunov,MinkowskiIntegral,MinkowskiIntegralTop,Nemytskii,NemytskiiTop,Young}.lean` (13 files); `lean/AnalysisBase/Monotone/{OperatorCalculus,PowerMap}.lean` (2 files); `lean/AnalysisBase/Sobolev/{BoxPoincare,BoxRellich,BoxTrace,CylinderDensity,CylinderRepresentative,CylinderTrace,MorreyC1,TorusPoincare}.lean` (8 files) | Batch rename Mathlib `enorm` lemmas to `eNorm` (`eLpNorm_one_eq_lintegral_eNorm`, `eNorm_integral_le_lintegral_eNorm`, `Lp.eNorm_def`, `VectorMeasure.eNorm_measure_le_variation`, `eNorm_convolution_le`, etc.); statements are unchanged so no mathematical re-review is needed beyond the pin batch |
| **`nnnorm` → `nnNorm` deprecations (`2026-10-31`, 5 files on `main`)** | `lean/AnalysisBase/Lp/KolmogorovRiesz.lean`, `lean/AnalysisBase/Sobolev/{CylinderDensity,TorusChainRule,TorusLattice,TorusLipschitz}.lean` | Rename `enorm_eq_nnnorm` → `eNorm_eq_nnNorm`, `coe_nnnorm` → `coe_nnNorm` (check whether `lipschitzWith_of_nnnorm_*` in `Analysis/Calculus/MeanValue` was also aliased before editing) |

### 3.3 Candidates Worth Contributing Upstream to Mathlib (`plan.md` §12 Step 7)

Because Mathlib `master` and open PRs still lack them, Lean4MFG already holds clean, general-measure / general-Banach formalizations that are strong upstream contribution candidates:
1. **$L^p$ Riesz representation & reflexivity (`lean/AnalysisBase/Lp/Duality*.lean`, `Reflexive.lean`):** $(L^p(\mu))^* \simeqₗᵢ L^q(\mu)$ for $1 \le p < ∞$ on $\sigma$-finite measures and reflexivity for $1 < p < ∞$.
2. **Clarkson's inequalities & `UniformConvexSpace (Lp ℝ p μ)` (`lean/AnalysisBase/Lp/Clarkson*.lean`).**
3. **Minkowski's integral inequality & Kolmogorov–Riesz compactness (`MinkowskiIntegral*.lean`, `KolmogorovRiesz.lean`).**
4. **Fenchel conjugate, Fenchel–Moreau biconjugation, Fenchel–Rockafellar duality, and infimal convolution (`lean/AnalysisBase/Convex/*.lean`):** coordinate with upstream PR `#45868` (`Convexity.IsProper` / `Convexity.subdifferential`) once `#45868` lands.
5. **Minty's lemma, Stampacchia, and Browder–Minty variational inequalities (`lean/AnalysisBase/Monotone/*.lean`).**
