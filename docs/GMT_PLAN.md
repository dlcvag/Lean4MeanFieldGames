# Geometric Measure Theory Plan (`AnalysisBase/GeometricMeasure`)

This document plans the geometric measure theory (GMT) infrastructure for `Lean4MFG` from L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (`evansgariepy2015`, `literature/books/foundations/EvansGariepy2015.pdf`), aligned with:
- the 150-item classified re-inventory on branch `work/EG-REINVENTORY` (`paper_registry/inventory/EvansGariepy2015-classified.csv` and `docs/BOOK_COVERAGE.md`),
- the bounded-variation plan in `docs/BV_PLAN.md`,
- the paper proof graphs in `paper_registry/analysis/` and `paper_registry/ROADMAP.md`, and
- the abstraction and dependency rules in `plan.md` §2 and §14.

---

## 1. What the Papers Need (with Line Citations)

Four paper families in `paper_registry/ROADMAP.md` rely directly on results from Evans–Gariepy (2015) in `AnalysisBase/GeometricMeasure`, `AnalysisBase/Sobolev`, and `AnalysisBase/BoundedVariation`:

### 1.1 `GomesUcer2026` (`literature/papers/GomesUcer2026/main.tex`; mapped in `paper_registry/analysis/GomesUcer2026-graph.md`)

1. **Tietze extension and Lusin's theorem on the time-torus cylinder (`sec:meas-bv`, lines 1189–1248)**:
   - `lem:dense.restr-cont` (lines 1196–1248) constructs a bounded continuous function on $[0,T] \times \mathbb{T}^d$ that agrees with a measurable target on a prescribed compact set $K$ of small complement measure and approximates it in $L^1$.
   - Uses `evansgariepy2015` §1.2 Theorem 1.13 (Tietze extension, printed p. 16) and Theorems 1.14–1.15 (Egoroff and Lusin theorems, printed pp. 16–17), together with inner/outer regularity of Borel Radon measures (§1.1 Theorem 1.4, printed p. 7).

2. **Maximal inequality, Vitali/Besicovitch covering, and adapted (forward-in-time) Lebesgue differentiation (`sec:meas-bv`, lines 1250–1338)**:
   - `lem:HL-max-analogue-weak-1-1` (lines 1252–1285) proves the weak-$(1,1)$ maximal inequality for forward-in-time cylinder averages $A_r f(t,x) = \frac{1}{|Q_r^+(t,x)|} \int_{t}^{t+r^2} \int_{B_r(x)} |f(s,y)|\,dy\,ds$ via a Vitali covering argument (`evansgariepy2015` §1.5.1 Theorem 1.24, printed p. 30; §1.5.2 Theorem 1.27, printed p. 33).
   - `lem:mollification-convergence-with-adapted.Lebesgue` (lines 1287–1338) proves that almost every $(t,x) \in (0,T) \times \mathbb{T}^d$ is a forward-in-time Lebesgue point and that shifted parabolic mollifications converge pointwise at every such point (`evansgariepy2015` §1.7.1 Theorem 1.32–1.34, printed pp. 43–46, noncentered/regular-family Lebesgue differentiation).

3. **Radon–Nikodym and Lebesgue decomposition of signed time-derivative measures (`sec:note` lines 500–525, `weak.exists` line 359, `weak-sol-mu-borel-ac` line 2208)**:
   - Decomposes the distributional time derivative $\partial_t u \in \mathcal{M}((0,T)\times\mathbb{T}^d)$ into an absolutely continuous density $(\partial_t u)_{ac}\,dt\,dx$ and a mutually singular part $(\partial_t u)_s$ (`evansgariepy2015` §1.6.1 Theorem 1.28, §1.6.2 Theorem 1.30–1.31, printed pp. 38–42).

4. **Volpert's BV chain rule, level-set locality, and the maximum of BV subsolutions (`lem:bv-chain` line 1373, `cor:bv-chain` line 1403, `max-of-subsolutions` lines 3204–3218)**:
   - `lem:bv-chain` (lines 1373–1401) states Volpert's chain rule for $f \circ u$ with $f : \mathbb{R}^m \to \mathbb{R}$ Lipschitz and $u \in BV(U;\mathbb{R}^m)$, decomposing $D(f \circ u)$ into its diffuse part $\nabla f(u)\,D^c u$ and jump part $(f(u^+) - f(u^-))\nu_u\,\mathcal{H}^{n-1}\llcorner J_u$ (`evansgariepy2015` §5.9 Theorem 5.19 fine properties of BV functions, printed p. 235; §5.10 Theorems 5.21–5.22 essential variation on lines, printed pp. 240–241).
   - `cor:bv-chain` (lines 1403–1439) and `max-of-subsolutions` (lines 3204–3218) deduce that for $u_1, u_2 \in BV(U)$, $D(\max(u_1,u_2)) = h\,Du_1 + (1-h)\,Du_2$ for a Borel function $h : U \to [0,1]$ with $h = 1$ on $\{u_1 > u_2\}$ and $h = 0$ on $\{u_1 < u_2\}$ (at Lebesgue/approximate-continuity points), using level-set locality of weak/approximate derivatives on $\{u_1 = u_2\}$ (`evansgariepy2015` §3.1.2 Theorem 3.3, printed p. 109; §4.2.2 Theorem 4.4(iv), printed p. 153; §6.1.3 Theorem 6.3, printed p. 266).
   - As recorded in `docs/BV_PLAN.md` §5, for the anisotropic space-time cylinder class ($Du \in L^1$, $\partial_t u$ a signed Radon measure), 1D temporal slicing (`evansgariepy2015` §5.10 Theorems 5.21–5.22) combined with spatial $W^{1,1}$ level-set locality (`evansgariepy2015` §4.2.2 Theorem 4.4(iv)) provides a direct proof route for `max-of-subsolutions` without waiting on full multidimensional jump-set rectifiability (`evansgariepy2015` §5.7–5.9).

### 1.2 `GomesRicciardi2026` (`literature/papers/GomesRicciardi2026/final_version.tex`; mapped in `paper_registry/analysis/GomesRicciardi2026-graph.md`)

1. **Hausdorff surface measure $\mathcal{H}^{N-1}$ on $\partial\Omega$ and boundary/lateral traces (`standing:domain` lines 376–379, 535–543; `var1` line 463; `pro33` line 974; `thm:duality` line 1334; `pro:ex_relax` line 1846)**:
   - Integrates boundary inflow data $j$ and traces of $v \in W^{1,r}((0,T)\times\Omega)$ and $u \in BV((0,T)\times\Omega)$ against the lateral surface measure $dt \otimes \mathcal{H}^{N-1}\llcorner\partial\Omega$.
   - Uses Hausdorff measure properties (`evansgariepy2015` §2.1 Theorems 2.1–2.2, §2.2 Theorem 2.5, §2.4 Theorem 2.8, printed pp. 75–98), the area formula for Lipschitz boundary charts (`evansgariepy2015` §3.3.2 Theorem 3.8, printed p. 116), Sobolev traces (`evansgariepy2015` §4.3 Theorem 4.6, printed p. 158), and BV traces / Gauss–Green (`evansgariepy2015` §5.3 Theorems 5.6–5.7, printed pp. 199, 204).

2. **Lipschitz / bi-Lipschitz change of variables and Rademacher calculus (`def:tubular` lines 674–691; `lem:regularization` lines 1345–1561, `eq:last` line 1465; `lem:regularization2` lines 2357–2405)**:
   - Flattens the $C^2$ boundary tubular neighborhood (`def:tubular` lines 674–691) and reflects across flat and rectangular boundaries (`lem:regularization` lines 1390–1470, `lem:regularization2` lines 2357–2405).
   - Uses Rademacher's theorem (`evansgariepy2015` §3.1.2 Theorem 3.2, printed p. 104), Lipschitz composition in $W^{1,p}$ (`evansgariepy2015` §4.2.3 Theorem 4.5, printed p. 155), and the Lipschitz change-of-variables / area formula (`evansgariepy2015` §3.3.2 Theorem 3.8 Corollary 1, §3.3.3 Theorem 3.9 Corollary 2, printed pp. 119, 122) with $|\det D\Phi| = 1$ a.e. on reflection cells.

3. **Riesz representation, Lebesgue decomposition, and disintegration of Radon measures (`dualityA` lines 1124–1211, `Pstar` line 1168, line 1255, `lem81` line 2232)**:
   - Identifies the dual of $C(\overline{Q})$ and $C(\overline{Q};\mathbb{R}^{N+1})$ with signed/vector Radon measures (`evansgariepy2015` §1.8 Theorem 1.38, printed p. 54), decomposes measures into absolutely continuous and singular parts (`evansgariepy2015` §1.6.2 Theorem 1.31, printed p. 42), and disintegrates space-time measures along time slices (`evansgariepy2015` §1.9.4 Theorem 1.45, printed p. 73).

### 1.3 `FerreiraGomesUcer2025` (`literature/papers/FerreiraGomesUcer2025/Well-posedness of stationary first-order.tex`; mapped in `paper_registry/analysis/FerreiraGomesUcer2025.md`)

1. **Local Lipschitz continuity, Rademacher differentiability, and $W^{1,\infty}$ membership of convex / semiconcave functions (`Section 2`, `Section 5`)**:
   - Infimal convolution regularizations $u_\varepsilon$ are semiconcave (hence locally Lipschitz on $\mathbb{T}^d$), differentiable almost everywhere by Rademacher's theorem (`evansgariepy2015` §3.1.2 Theorem 3.2, printed p. 104; §6.3 Theorem 6.7, printed p. 281), and belong to $W^{1,\infty}(\mathbb{T}^d)$ (`evansgariepy2015` §4.2.3 Theorem 4.5, printed p. 155).
2. **Uniform integrability and Dunford–Pettis weak $L^1$ compactness (`Section 6`)**:
   - Uses uniform integrability criteria (`evansgariepy2015` §1.9.3 Theorem 1.43 and Application, printed pp. 70–72; already formalized in `lean/AnalysisBase/Lp/`).

### 1.4 `FerreiraGomesTada2021`, `GomesPimentelSanchezMorgado2015`, and `GomesPimentelSanchezMorgado2016`

- Rely on Sobolev embeddings (Gagliardo–Nirenberg–Sobolev `evansgariepy2015` §4.5.1 Theorem 4.8, Morrey `evansgariepy2015` §4.5.3 Theorem 4.10) and Rellich–Kondrachov compactness (`evansgariepy2015` §4.6 Theorem 4.11), which belong to `AnalysisBase/Sobolev`.

---

## 2. Inventory of Existing Coverage in Mathlib, `lean/`, `TauCeti`, and Siblings

The table below cross-references every GMT-relevant section of `evansgariepy2015` (all 64 rows assigned to `AnalysisBase/GeometricMeasure` in `paper_registry/inventory/EvansGariepy2015-classified.csv` on `work/EG-REINVENTORY`, plus the fine-property rows of Chapters 4, 5, and 6) against:
- **Mathlib** (`.lake/packages/mathlib/Mathlib`),
- **`lean/`** on `main` (`lean/AnalysisBase/`), and
- **pinned `TauCeti`** (`.lake/packages/TauCeti/TauCeti`).

### 2.1 Chapter 1: Measure Theory, Covering, Differentiation, and Riesz Representation

| EG2015 Item | Topic | Status & Exact Declarations |
|---|---|---|
| §1.1 Defs & Thms 1.1–1.5 (pp. 1–10) | Outer measures, Carathéodory measurability, Borel/Radon regularity | **In Mathlib**: `MeasureTheory.OuterMeasure`, `MeasureTheory.OuterMeasure.isCaratheodory_iff_le`, `MeasureTheory.OuterMeasure.IsMetric.borel_le_caratheodory`, `MeasureTheory.OuterMeasure.toMeasure`, `MeasureTheory.Measure.InnerRegular`, `MeasureTheory.Measure.OuterRegular`. |
| §1.2 Thms 1.6–1.12 (pp. 12–15) | Measurable functions, monotone/dominated convergence, Fatou | **In Mathlib**: `Measurable.ae_stronglyMeasurable`, `MeasureTheory.lintegral_iSup`, `MeasureTheory.lintegral_liminf_le`, `MeasureTheory.tendsto_integral_of_dominated_convergence`. |
| §1.2 Thms 1.13–1.15 (pp. 16–17) | Tietze extension, Egoroff's theorem, Lusin's theorem | **In Mathlib**: ` BoundedContinuousFunction.exists_extension` / `ContinuousMap.exists_extension` (`Mathlib/Topology/TietzeExtension.lean`), `MeasureTheory.tendstoUniformlyOn_of_ae_tendsto` (`Egorov.lean`), `MeasureTheory.Measurable.exists_continuous` / `exists_compact_iff_hasFiniteIntegral` (`Lusin.lean`). |
| §1.3 Thms 1.16–1.19 (pp. 18–21) | $L^p$ completeness, Hölder, Minkowski, weak/strong convergence | **In Mathlib & `lean/AnalysisBase/Lp/`**: `MeasureTheory.Lp` `CompleteSpace`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.integral_mul_le_Lp_mul_Lq`, `AnalysisBase.Lp.Vitali`, `AnalysisBase.Lp.RadonRiesz`. |
| §1.4 Thms 1.20–1.22 (pp. 22–26) | Product measures and Fubini–Tonelli | **In Mathlib**: `MeasureTheory.Measure.prod`, `MeasureTheory.lintegral_prod`, `MeasureTheory.integral_prod`. |
| §1.5.1 Thms 1.23–1.25 (pp. 29–32) | Vitali covering theorem and $\mathcal{H}^s$-null covering | **In Mathlib**: `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall`, `Vitali.vitaliFamily` (`Mathlib/MeasureTheory/Covering/Vitali.lean`). |
| §1.5.2 Thms 1.26–1.27 (pp. 32–33) | Besicovitch covering theorem | **In Mathlib**: `Besicovitch.exists_disjoint_closedBall_covering_ae`, `Besicovitch.vitaliFamily` (`Mathlib/MeasureTheory/Covering/Besicovitch.lean`). |
| §1.6.1–1.6.2 Thms 1.28–1.31 (pp. 38–42) | Radon–Nikodym, differentiation of Radon measures, Lebesgue decomposition | **In Mathlib & `lean/`**: `MeasureTheory.Measure.HaveLebesgueDecomposition`, `MeasureTheory.Measure.rnDeriv`, `MeasureTheory.Measure.singularPart`, `Besicovitch.ae_tendsto_rnDeriv` (`Besicovitch.lean:1078`), `VitaliFamily.ae_tendsto_rnDeriv` (`Differentiation.lean:658`), and signed-measure decomposition `AnalysisBase.BoundedVariation.signedMeasure_decomposition` (`DerivativeInterface.lean`). |
| §1.7.1 Thms 1.32–1.34 & Cor 1 (pp. 43–46) | Lebesgue–Besicovitch differentiation, Lebesgue points, $L^p$ Lebesgue points, shrinking regular sets | **Partially in Mathlib & `TauCeti`**: `VitaliFamily.ae_tendsto_average` (`Differentiation.lean:856`), `VitaliFamily.ae_tendsto_average_norm_sub` (`Differentiation.lean:838`), `TauCeti.MeasureTheory.preciseRepresentative` (`PreciseRepresentative.lean:46`). **Gap for `lean/`**: `preciseRepresentative` on `E n`, $L^p$ Lebesgue points (`|u y - u x|^p` ball averages, Thm 1.33), and noncentered/adapted differentiation wrapper for `GomesUcer2026`. |
| §1.7.2 Thms 1.35–1.37 (pp. 46–47) | Lebesgue density $1$/$0$ theorem and approximate continuity a.e. | **Partially in Mathlib**: `Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet` (`Besicovitch.lean:1089`), `Besicovitch.ae_tendsto_measure_inter_div` (`Besicovitch.lean:1104`). **Gap for `lean/`**: `ApproxContinuousAt` and Theorem 1.37 (`ae_approxContinuousAt_of_aestronglyMeasurable`). |
| §1.8 Thms 1.38–1.39 (pp. 54–59) | Riesz representation for positive and signed/vector Radon measures | **In Mathlib & `lean/`**: `RealRMK.rieszMeasure` (`PositiveLinearMap.lean`), `AnalysisBase.FunctionalAnalysis.signed_riesz_representation` and `coordinate_riesz_representation` (`SignedRiesz.lean`), and BV Hahn–Banach/Riesz representation `AnalysisBase.BoundedVariation.memBV_iff_gradient` (`DerivativeInterface.lean`). |
| §1.9 Thms 1.40–1.44 (pp. 61–71) | Weak* compactness of Radon measures, Prokhorov, Dunford–Pettis | **In Mathlib & `lean/AnalysisBase/Lp/`**: `MeasureTheory.ProbabilityMeasure` compactness, `AnalysisBase.Lp.ValleePoussin`, `AnalysisBase.Lp.Vitali`. |
| §1.9.4 Thm 1.45 (p. 73) | Slicing / disintegration of Radon measures on product spaces | **In Mathlib**: `MeasureTheory.Measure.condKernel`, `MeasureTheory.Measure.compProd_eq` (`Mathlib/Probability/Kernel/Disintegration/`). |

### 2.2 Chapter 2: Hausdorff Measure, Densities, and Capacities

| EG2015 Item | Topic | Status & Exact Declarations |
|---|---|---|
| §2.1 Defs & Thms 2.1–2.4 (pp. 75–79) | Hausdorff measure $\mathcal{H}^s$, scaling, translation invariance, $\mathcal{H}^0$, $\mathcal{H}^s \equiv 0$ for $s > n$, dimension jump | **In Mathlib & `TauCeti`**: `MeasureTheory.Measure.hausdorffMeasure` (`μH[d]`, `Hausdorff.lean:60`), `MeasureTheory.Measure.euclideanHausdorffMeasure` (`μHE[d]`, `Geometry/Euclidean/Volume/Measure.lean:68`), `hausdorffMeasure_zero_or_top`, `euclideanHausdorffMeasure_zero_or_top`, `euclideanHausdorffMeasure_smul₀`, `Isometry.euclideanHausdorffMeasure_image`, `TauCeti.MeasureTheory.Measure.hausdorffMeasure_of_gt_finrank` (`Haar/Hausdorff.lean:87`). |
| §2.2 Thm 2.5 (pp. 80–85) | Isodiametric inequality and $\mathcal{H}^n = \mathcal{L}^n$ on $\mathbb{R}^n$ | **In Mathlib**: `MeasureTheory.hausdorffMeasure_pi_real` (on `Fin n → ℝ`), `EuclideanSpace.euclideanHausdorffMeasure_eq_volume` (`(μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) = volume`, `Geometry/Euclidean/Volume/Measure.lean:187`), `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`. |
| §2.3 Thms 2.6–2.7 (pp. 87–91) | Upper/lower Hausdorff densities | **Not in Mathlib**: needed only if full rectifiability of BV jump sets (§5.7–5.9) is proved from scratch; deferred behind Groups G1–G3. |
| §2.4.1 Thm 2.8 & Lem 2.2 (pp. 97–98) | Hausdorff measure of Lipschitz images $\mathcal{H}^s(f(A)) \le (\operatorname{Lip} f)^s \mathcal{H}^s(A)$ and null-set preservation | **In `TauCeti` (for `μH`)**: `LipschitzOnWith.hausdorffMeasure_image_le` (`Haar/Lipschitz.lean:51`), `LipschitzWith.hausdorffMeasure_image_le` (`Haar/Lipschitz.lean:63`), `LipschitzOnWith.addHaar_image_eq_zero` (`Haar/Lipschitz.lean:119`). **Gap for `lean/`**: `μHE[d]` and `volume` versions in `AnalysisBase/GeometricMeasure` (Group G2). |
| §2.4.2–2.4.3 Thms 2.9–2.10 (pp. 98–99) | Projections and Hausdorff dimension of product sets | **Out of scope** for current MFG paper targets (`EvansGariepy2015-classified.csv` rows 64–65). |

### 2.3 Chapter 3: Lipschitz Functions, Rademacher's Theorem, Area and Coarea Formulas

| EG2015 Item | Topic | Status & Exact Declarations |
|---|---|---|
| §3.1.1 Thm 3.1 (p. 100) | Kirszbraun's theorem & Lipschitz extension into $\mathbb{R}^m$ | **Partially in Mathlib**: `LipschitzOnWith.extend_real` (`Lipschitz.lean:308`, exact constant $K$), `LipschitzOnWith.extend_pi` (`Lipschitz.lean:344`, exact constant $K$ for sup norm), `LipschitzOnWith.extend_finite_dimension` (`FiniteDimension.lean:208`, non-explicit basis factor). **Gap for `lean/`**: explicit $\sqrt{m}\,K$ Euclidean extension `lipschitzOnWith_extend_euclidean` (Group G1). Full isometric Kirszbraun ($K$ without $\sqrt{m}$) is not needed by any MFG paper. |
| §3.1.2 Thm 3.2 (p. 104) | Rademacher's theorem (global and on sets) | **In Mathlib & `TauCeti`**: `LipschitzWith.ae_differentiableAt` (`Rademacher.lean:386`), `LipschitzOnWith.ae_differentiableWithinAt_of_mem` (`Rademacher.lean:362`), `LipschitzWith.integral_lineDeriv_mul_eq` (`Rademacher.lean:170`), `TauCeti.LipschitzOnWith.ae_differentiableAt_of_isOpen` (`Calculus/Rademacher.lean:45`). **Gap for `lean/`**: `LocallyLipschitzOn` open-set Rademacher theorem and essential gradient bound `‖fderiv ℝ f x‖ ≤ K` (Group G1). |
| §3.1.2 Thm 3.3 (p. 109) | $Df = 0$ a.e. on level sets $\{f = c\}$ | **In `TauCeti`**: `TauCeti.MeasureTheory.ae_fderiv_eq_zero_on_levelSet` (`AreaFormula.lean:447`). **Gap for `lean/`**: `locallyLipschitzOn_ae_fderiv_eq_zero_on_levelSet` in `AnalysisBase/GeometricMeasure` (Group G1). |
| §3.2 Thms 3.4–3.7 (pp. 110–113) | Linear maps, Cauchy–Binet, and polar/SVD Jacobian `[[L]]` | **In Mathlib**: `LinearMap.normDet` (`Mathlib/Analysis/InnerProductSpace/NormDet.lean`), `LinearMap.normDet_eq_abs_det` (`NormDet.lean:389`), `LinearMap.hausdorffMeasure_image` (`NormDet.lean:396`), `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume` (`NormDet.lean:433`). |
| §3.3.1–3.3.3 Thms 3.8–3.9 & Cors (pp. 116–122) | Area formula ($n \le m$) and Lipschitz change of variables ($n = m$) | **In Mathlib (for differentiable maps $E \to E$) & `TauCeti` (for Lipschitz $E \to E$)**: `MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image` (`Jacobian.lean:1096`), `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` (`Jacobian.lean:1214`), `TauCeti.MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image_of_lipschitzOnWith` (`AreaFormula.lean:178`), `TauCeti.MeasureTheory.lintegral_banach_indicatrix_of_lipschitzOnWith` (`AreaFormula.lean:391`). **Gap for `lean/`**: Lipschitz change of variables on `E n → E n` (Group G1) and injective Lipschitz area formula into `E m` ($n \le m$) with `μHE[n]` and `LinearMap.normDet` (Group G2). |
| §3.4.1–3.4.4 Thms 3.10–3.13 (pp. 125–136) | Coarea formula for Lipschitz maps ($n \ge m$) and integration on spheres | **In Mathlib (for polar/spheres) & `lean/` (for BV scalar coarea)**: sphere/polar integration `MeasureTheory.integral_fun_norm_addHaar` (`Mathlib/MeasureTheory/Constructions/HaarToSphere.lean`); scalar BV coarea `AnalysisBase.BoundedVariation.bv_coarea_formula` (`Coarea.lean`). Vector-valued Lipschitz coarea ($m > 1$) is deferred unless a paper requires it. |

### 2.4 Chapters 4, 5, and 6: Fine Properties of Sobolev, BV, and Convex Functions

| EG2015 Item | Topic | Status & Exact Declarations |
|---|---|---|
| §4.2.2 Thm 4.4 (p. 153) | Truncations $u^+, u^-, |u|$, level-set locality $Du = 0$ a.e. on $\{u = c\}$, Lipschitz chain rule | **In `lean/` (on $\mathbb{T}^d$) & `TauCeti` (on $\Omega \subseteq \mathbb{R}^n$)**: `AnalysisBase.Sobolev.TorusLattice.posPart`, `abs`, `inf`, `gradient_eq_zero_on_zero` (`TorusLattice.lean`), `torus_gradient_eq_zero_on_level_set`, `torus_gradient_eq_zero_on_null_preimage`, `torus_lipschitz_chain_rule` (`TorusChainRule.lean`); `TauCeti.Sobolev.HasWeakDerivOn.eq_zero_ae_on_const` (`W1p/LevelSet.lean:183`). |
| §4.2.3 Thm 4.5 (p. 155) | Locally Lipschitz $\Longleftrightarrow W^{1,\infty}_{\mathrm{loc}}$ | **In `lean/` (on $\mathbb{T}^d$) & `TauCeti` (on $\Omega \subseteq \mathbb{R}^n$)**: `AnalysisBase.Sobolev.TorusLipschitz.exists_lipschitz_representative` (`TorusLipschitz.lean:243`), `TauCeti.Sobolev.hasWeakDerivOn_of_lipschitzOnWith` (`WeakDeriv/Lipschitz.lean:94`). **Gap for `lean/`**: Euclidean open-set Lipschitz integration-by-parts bridge (Group G1). |
| §4.8 Thm 4.19 (p. 184) | Precise representative of $W^{1,p}$ is quasicontinuous | **In `TauCeti` (Lebesgue-point representative)**: `TauCeti.Sobolev.W1p.ae_eq_preciseRepresentative` (`W1p/PreciseRepresentative.lean:38`). Capacity quasicontinuity (§4.7–4.8) is not required by current MFG papers. |
| §4.9 Thms 4.20–4.21 (pp. 188–189) | Characterization of $W^{1,p}$ by absolute continuity on lines (ACL) | **In `lean/`**: `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous` and `sobolev_restricted_to_lines` (`lean/AnalysisBase/Sobolev/SobolevLines.lean`). |
| §5.1–5.6 (pp. 193–221) | BV structure, lower semicontinuity, smooth/strict approximation, compactness, coarea, Sobolev/Poincaré inequalities | **In `lean/AnalysisBase/BoundedVariation/`**: `memBV_iff_gradient` (`DerivativeInterface.lean`), `variation_lowerSemicontinuous` (`VariationDensity.lean`), `strict_convergence_weak_derivatives` (`WeakApproximation.lean`), `bv_local_compactness` & `bv_box_compactness` (`BoxCompactness.lean`), `bv_coarea_formula` (`Coarea.lean`), `bv_sobolev_inequality` & `bv_poincare_ball` (`SobolevInequalities.lean`). |
| §5.3 Thms 5.6–5.7 (pp. 199, 204) | BV boundary traces and Gauss–Green with $\mathcal{H}^{n-1}$ | **Planned in `docs/BV_PLAN.md` Batches B6–B7** (`AnalysisBase/BoundedVariation`), using `μHE[d - 1]` from `AnalysisBase/GeometricMeasure`. |
| §5.9–5.10 Thms 5.19–5.22 (pp. 235–241) | Fine properties of BV functions and 1D essential variation on lines | **Planned in `docs/BV_PLAN.md` §3.4 & §5** (`AnalysisBase/BoundedVariation`), using `preciseRepresentative` and `ApproxContinuousAt` from `AnalysisBase/GeometricMeasure` (Group G3) + 1D slicing (Group G4). |
| §6.1–6.2 Thms 6.1–6.6 (pp. 263–280) | Approximate differentiability, $L^p$ differentiability, Rademacher–Stepanov | **Partially covered by Group G1 & G3**: level-set vanishing for locally Lipschitz maps (Group G1) and approximate continuity (Group G3). Full Stepanov theorem is not needed by current papers. |
| §6.3–6.4 Thms 6.7–6.9 (pp. 281–291) | Convex functions: local Lipschitz continuity, a.e. differentiability, Alexandrov's second-derivative theorem | **Group G5 (`AnalysisBase/Convex`)**: local Lipschitz continuity and Rademacher differentiability of convex functions on open sets (§6.3 Thm 6.7, needed by `FerreiraGomesUcer2025`). Alexandrov's theorem (§6.4 Thm 6.9) is deferred. |

---

## 3. Proposed Exact Lean 4 Statements for the First Useful Groups

All 12 theorem statements and 2 definitions below were compiled with `sorry` in `/tmp/gmt_plan_scratch.lean` against the pinned Mathlib via `lake env lean` with exit code `0`.

Following `plan.md` §14:
- Hausdorff scaling (`lipschitzOnWith_euclideanHausdorffMeasure_image_le`) is stated on general Borel extended metric spaces `X` and `Y`.
- Differentiability, level-set locality, integration by parts, area/change-of-variables formulas, and precise representatives are stated on explicit Euclidean spaces `E n = EuclideanSpace ℝ (Fin n)`.
- **Explicit definition notice for the owner**: Group G1 and Group G2 introduce **no new definitions** (beyond the module abbreviation `abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)` matching `AnalysisBase.BoundedVariation.E`). Group G3 proposes **two definitions** (`preciseRepresentative` and `ApproxContinuousAt`) for the owner's approval before Group G3 is dispatched.

```lean
import Mathlib

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical

namespace AnalysisBase.GeometricMeasure

noncomputable section

/-- The Euclidean ambient space `ℝ^d` equipped with its standard inner product, Euclidean norm,
and Lebesgue measure (`volume`). -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Group G1: Lipschitz extension, Rademacher calculus, level-set locality, and change of variables -/

/-- Explicit componentwise Lipschitz extension into `ℝ^m` (Evans–Gariepy 2015, §3.1.1,
Theorem 3.1 proof, printed p. 101): any `K`-Lipschitz map from a subset `s` of a pseudometric
space `α` into `E m = EuclideanSpace ℝ (Fin m)` extends to a globally `(√m · K)`-Lipschitz map
on `α`. -/
theorem lipschitzOnWith_extend_euclidean
    {α : Type*} [PseudoMetricSpace α] {m : ℕ}
    {s : Set α} {f : α → E m} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    ∃ g : α → E m, LipschitzWith (Real.toNNReal (Real.sqrt m) * K) g ∧ EqOn f g s := by
  sorry

/-- Local Rademacher theorem on open sets (Evans–Gariepy 2015, §3.1.2, Theorem 3.2 and §6.2,
Theorem 6.6, printed pp. 104, 280): a locally Lipschitz map on an open set `Ω ⊆ ℝ^n` is
Fréchet differentiable at Lebesgue-almost every point of `Ω`. -/
theorem locallyLipschitzOn_ae_differentiableAt_of_isOpen
    {n m : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {f : E n → E m} (hf : LocallyLipschitzOn Ω f) :
    ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ f x := by
  sorry

/-- Essential gradient bound for Lipschitz maps on open sets (Evans–Gariepy 2015, §3.1.2,
Theorem 3.2 and §4.2.3, Theorem 4.5, printed pp. 104, 155): if `f : E n → E m` is `K`-Lipschitz
on an open set `Ω`, then `‖fderiv ℝ f x‖ ≤ K` at Lebesgue-almost every `x ∈ Ω`. -/
theorem lipschitzOnWith_ae_norm_fderiv_le_of_isOpen
    {n m : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {f : E n → E m} {K : ℝ≥0} (hf : LipschitzOnWith K f Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), ‖fderiv ℝ f x‖ ≤ K := by
  sorry

/-- Level-set locality of the Fréchet derivative for locally Lipschitz maps (Evans–Gariepy 2015,
§3.1.2, Theorem 3.3, printed p. 109): for any locally Lipschitz map `f : E n → E m` on an open
set `Ω` and any constant value `c : E m`, `fderiv ℝ f x = 0` at Lebesgue-almost every `x ∈ Ω`
with `f x = c`. -/
theorem locallyLipschitzOn_ae_fderiv_eq_zero_on_levelSet
    {n m : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {f : E n → E m} (hf : LocallyLipschitzOn Ω f) (c : E m) :
    ∀ᵐ x ∂(volume.restrict Ω), f x = c → fderiv ℝ f x = 0 := by
  sorry

/-- Integration by parts for locally Lipschitz functions on open sets (Evans–Gariepy 2015,
§4.2.3, Theorem 4.5, printed p. 155): the classical almost-everywhere Fréchet derivative of a
locally Lipschitz function `u : E n → ℝ` on an open set `Ω` satisfies the weak derivative
identity against every compactly supported `C¹` test function `φ` supported in `Ω`. -/
theorem locallyLipschitzOn_integral_mul_fderiv_eq_neg_integral_fderiv_mul
    {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {u : E n → ℝ} (hu : LocallyLipschitzOn Ω u)
    {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω) (v : E n) :
    ∫ x in Ω, u x * fderiv ℝ φ x v = -∫ x in Ω, fderiv ℝ u x v * φ x := by
  sorry

/-- Injective Lipschitz change-of-variables formula for Lebesgue measure on `ℝ^n`
(Evans–Gariepy 2015, §3.3.2, Theorem 3.8 Corollary 1, printed p. 119): if `f : E n → E n` is
Lipschitz and injective on a measurable set `s ⊆ E n`, then the volume of `f '' s` equals the
integral of `|(fderiv ℝ f x).det|` over `s`. -/
theorem lipschitzOnWith_lintegral_abs_det_fderiv_eq_volume_image
    {n : ℕ} {s : Set (E n)} (hs : MeasurableSet s)
    {f : E n → E n} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (hinj : InjOn f s) :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det|) = volume (f '' s) := by
  sorry

/-- Injective Lipschitz change-of-variables formula for Bochner integrals on `ℝ^n`
(Evans–Gariepy 2015, §3.3.3, Theorem 3.9 Corollary 2, printed p. 122): if `f : E n → E n` is
Lipschitz and injective on a measurable set `s ⊆ E n`, then for any Banach-space-valued
`g : E n → F`, the Bochner integral of `g` over `f '' s` equals the integral of
`|(fderiv ℝ f x).det| • g (f x)` over `s`. -/
theorem lipschitzOnWith_integral_image_eq_integral_abs_det_fderiv_smul
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (E n)} (hs : MeasurableSet s)
    {f : E n → E n} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (hinj : InjOn f s)
    (g : E n → F) :
    ∫ y in f '' s, g y = ∫ x in s, |(fderiv ℝ f x).det| • g (f x) := by
  sorry

/-! ### Group G2: Euclidean Hausdorff measure and the Area Formula (`n ≤ m`) -/

/-- Lipschitz scaling bound for Euclidean Hausdorff measure (Evans–Gariepy 2015, §2.4.1,
Theorem 2.8, printed p. 97): a `K`-Lipschitz map on `s` expands `d`-dimensional Euclidean
Hausdorff measure `μHE[d]` by at most `K ^ d`. -/
theorem lipschitzOnWith_euclideanHausdorffMeasure_image_le
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (d : ℕ) {s : Set X} {f : X → Y} {K : ℝ≥0} (hf : LipschitzOnWith K f s) :
    (μHE[d] : Measure Y) (f '' s) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure X) s := by
  sorry

/-- Lipschitz preservation of Lebesgue-null sets (Evans–Gariepy 2015, §2.4.1, Lemma 2.2,
printed p. 98): if `f : E n → E n` is Lipschitz on `s` and `volume s = 0`, then
`volume (f '' s) = 0`. -/
theorem lipschitzOnWith_volume_image_eq_zero
    {n : ℕ} {s : Set (E n)} {f : E n → E n} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) :
    volume (f '' s) = 0 := by
  sorry

/-- Injective Lipschitz area formula from `ℝ^n` into `ℝ^m` for `n ≤ m` (Evans–Gariepy 2015,
§3.3.2, Theorem 3.8 Corollary 1, printed p. 119): if `f : E n → E m` is Lipschitz and injective
on a measurable set `s ⊆ E n`, then the `n`-dimensional Euclidean Hausdorff measure `μHE[n]`
of `f '' s` equals the integral of the Jacobian `(fderiv ℝ f x).toLinearMap.normDet` over `s`. -/
theorem lipschitzOnWith_lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    {n m : ℕ} (hnm : n ≤ m) {s : Set (E n)} (hs : MeasurableSet s)
    {f : E n → E m} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (hinj : InjOn f s) :
    (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet) =
      (μHE[n] : Measure (E m)) (f '' s) := by
  sorry

/-- Weighted injective Lipschitz area formula from `ℝ^n` into `ℝ^m` for `n ≤ m`
(Evans–Gariepy 2015, §3.3.3, Theorem 3.9, printed p. 122): for any nonnegative measurable
weight `g : E m → ℝ≥0∞`, the integral of `g` with respect to `μHE[n]` over `f '' s` equals
the integral of `normDet (fderiv ℝ f x) * g (f x)` over `s`. -/
theorem lipschitzOnWith_lintegral_euclideanHausdorffMeasure_image_eq_lintegral_normDet_fderiv_mul
    {n m : ℕ} (hnm : n ≤ m) {s : Set (E n)} (hs : MeasurableSet s)
    {f : E n → E m} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (hinj : InjOn f s)
    (g : E m → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂(μHE[n] : Measure (E m)) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet * g (f x) := by
  sorry

/-! ### Group G3: Lebesgue points, approximate continuity, and precise representatives -/

/-- The canonical precise representative of a locally integrable function `u : E n → ℝ`
(Evans–Gariepy 2015, §1.7.1, Definition on printed p. 46 and §4.8, printed p. 183): defined at
every `x : E n` as the limit `limUnder (𝓝[>] 0) (fun r => ⨍ y in closedBall x r, u y)` when it
exists, and `0` otherwise. -/
noncomputable def preciseRepresentative {n : ℕ} (u : E n → ℝ) (x : E n) : ℝ :=
  if ∃ c : ℝ, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, u y) (𝓝[>] 0) (𝓝 c) then
    limUnder (𝓝[>] 0) (fun r : ℝ => ⨍ y in closedBall x r, u y)
  else
    0

/-- For any locally integrable function `u` on an open set `Ω ⊆ ℝ^n`, `preciseRepresentative u`
agrees with `u` at Lebesgue-almost every point of `Ω` and is a Lebesgue point of `u` almost
everywhere on `Ω` (Evans–Gariepy 2015, §1.7.1, Corollary 1 on printed p. 45). -/
theorem ae_eq_preciseRepresentative_of_locallyIntegrableOn
    {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {u : E n → ℝ} (hu : LocallyIntegrableOn u Ω) :
    ∀ᵐ x ∂(volume.restrict Ω),
      preciseRepresentative u x = u x ∧
        Tendsto (fun r : ℝ => ⨍ y in closedBall x r, |u y - preciseRepresentative u x|)
          (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- `L^p` Lebesgue points (Evans–Gariepy 2015, §1.7.1, Theorem 1.33, printed p. 45): if `u` is
locally in `L^p` on an open set `Ω ⊆ ℝ^n` (`1 ≤ p < ∞`), then at Lebesgue-almost every `x ∈ Ω`,
the ball average of `|u y - u x| ^ p` tends to `0` as `r → 0⁺`. -/
theorem ae_tendsto_average_abs_sub_rpow_of_memLp_loc
    {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E n → ℝ}
    (hu : ∀ K : Set (E n), IsCompact K → K ⊆ Ω →
      MemLp u (ENNReal.ofReal p) (volume.restrict K)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun r : ℝ => ⨍ y in closedBall x r, |u y - u x| ^ p) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- A function `u : E n → ℝ` is approximately continuous at `x ∈ E n` if for every `ε > 0`, the
upper outer-density of `{y | ε ≤ |u y - u x|}` at `x` vanishes (equivalently, the relative
measure of `{y ∈ closedBall x r | ε ≤ |u y - u x|}` in `closedBall x r` tends to `0` as
`r → 0⁺`; Evans–Gariepy 2015, §1.7.2, Definition on printed p. 46). -/
def ApproxContinuousAt {n : ℕ} (u : E n → ℝ) (x : E n) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto
      (fun r : ℝ =>
        volume ({y : E n | ε ≤ |u y - u x|} ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 0)

/-- Approximate continuity almost everywhere of measurable functions (Evans–Gariepy 2015,
§1.7.2, Theorem 1.37, printed p. 47): an almost-everywhere strongly measurable function
`u : E n → ℝ` on an open set `Ω ⊆ ℝ^n` is approximately continuous at Lebesgue-almost every
point of `Ω`. -/
theorem ae_approxContinuousAt_of_aestronglyMeasurable
    {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {u : E n → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω), ApproxContinuousAt u x := by
  sorry

end

end AnalysisBase.GeometricMeasure
```

---

## 4. Deliverable Groups (2 to 6 Results Each, Smallest Useful First)

Each deliverable group maps to a chapter in `book/structure.toml` (`AnalysisBase/GeometricMeasure`, with downstream cross-references to `AnalysisBase/BoundedVariation` and `AnalysisBase/Convex`):

### Group G1a: Lipschitz Extension, Local Rademacher Calculus, and Weak-Derivative Bridge
- **Chapter in `book/structure.toml`**: `AnalysisBase/GeometricMeasure`
- **Target file**: `lean/AnalysisBase/GeometricMeasure/LipschitzCalculus.lean`
- **Definitions**: None (`abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)` only).
- **Results (5 theorems)**:
  1. `lipschitzOnWith_extend_euclidean` (`evansgariepy2015` §3.1.1 Thm 3.1 componentwise extension with explicit $\sqrt{m} K$ factor via `LipschitzOnWith.extend_pi` and `EuclideanSpace.equiv`).
  2. `locallyLipschitzOn_ae_differentiableAt_of_isOpen` (`evansgariepy2015` §3.1.2 Thm 3.2 & §6.2 Thm 6.6 via countable open-ball cover and `LipschitzOnWith.ae_differentiableWithinAt_of_mem`).
  3. `lipschitzOnWith_ae_norm_fderiv_le_of_isOpen` (`evansgariepy2015` §3.1.2 Thm 3.2 & §4.2.3 Thm 4.5 via `norm_fderiv_le_of_lipschitz`).
  4. `locallyLipschitzOn_ae_fderiv_eq_zero_on_levelSet` (`evansgariepy2015` §3.1.2 Thm 3.3 via Lebesgue density points `Besicovitch.ae_tendsto_measure_inter_div` on `{x ∈ Ω | f x = c}`).
  5. `locallyLipschitzOn_integral_mul_fderiv_eq_neg_integral_fderiv_mul` (`evansgariepy2015` §4.2.3 Thm 4.5 via cutoff localization and `LipschitzWith.integral_lineDeriv_mul_eq`).
- **Unblocks**: `FerreiraGomesUcer2025` (`W^{1,\infty}` membership of semiconcave regularizations), `GomesRicciardi2026` (`lem:regularization` Lipschitz coordinate/reflection calculus), and Group G1b.

### Group G1b: Lipschitz Change of Variables on $\mathbb{R}^n$
- **Chapter in `book/structure.toml`**: `AnalysisBase/GeometricMeasure`
- **Target file**: `lean/AnalysisBase/GeometricMeasure/LipschitzChangeOfVariables.lean`
- **Definitions**: None.
- **Results (3 theorems)**:
  1. `lipschitzOnWith_volume_image_eq_zero` (`evansgariepy2015` §2.4.1 Lem 2.2: Lipschitz images of Lebesgue-null sets in `E n` are null).
  2. `lipschitzOnWith_lintegral_abs_det_fderiv_eq_volume_image` (`evansgariepy2015` §3.3.2 Thm 3.8 Cor 1 for $n = m$: combines `lipschitzOnWith_extend_euclidean`, `LipschitzWith.ae_differentiableAt`, `lipschitzOnWith_volume_image_eq_zero` on the non-differentiability null set, and Mathlib's `MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`).
  3. `lipschitzOnWith_integral_image_eq_integral_abs_det_fderiv_smul` (`evansgariepy2015` §3.3.3 Thm 3.9 Cor 2: Bochner integral change of variables for injective Lipschitz maps on `E n`).
- **Unblocks**: `GomesRicciardi2026` (`lem:regularization` lines 1345–1561 and `lem:regularization2` lines 2357–2405).

### Group G2: Euclidean Hausdorff Measure and Injective Area Formula ($n \le m$)
- **Chapter in `book/structure.toml`**: `AnalysisBase/GeometricMeasure`
- **Target file**: `lean/AnalysisBase/GeometricMeasure/HausdorffArea.lean`
- **Definitions**: None (uses Mathlib's `MeasureTheory.Measure.euclideanHausdorffMeasure`, notation `μHE[d]`, and `LinearMap.normDet`).
- **Results (3 theorems)**:
  1. `lipschitzOnWith_euclideanHausdorffMeasure_image_le` (`evansgariepy2015` §2.4.1 Thm 2.8 for `μHE[d]`).
  2. `lipschitzOnWith_lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image` (`evansgariepy2015` §3.3.2 Thm 3.8 Cor 1 for injective Lipschitz maps $f : E n \to E m$ with $n \le m$, combining linear approximation `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt` with `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`).
  3. `lipschitzOnWith_lintegral_euclideanHausdorffMeasure_image_eq_lintegral_normDet_fderiv_mul` (`evansgariepy2015` §3.3.3 Thm 3.9 weighted area formula for injective Lipschitz maps).
- **Unblocks**: `GomesRicciardi2026` boundary surface integrals (`standing:domain` lines 376–379, `var1` line 463) and `docs/BV_PLAN.md` Batches B6–B7 (BV boundary traces and Gauss–Green).

### Group G3: Lebesgue Points, Approximate Continuity, and Precise Representatives
- **Chapter in `book/structure.toml`**: `AnalysisBase/GeometricMeasure`
- **Target file**: `lean/AnalysisBase/GeometricMeasure/PreciseRepresentatives.lean`
- **Definitions (2 — require owner approval before dispatch)**: `preciseRepresentative`, `ApproxContinuousAt`.
- **Results (3 theorems)**:
  1. `ae_eq_preciseRepresentative_of_locallyIntegrableOn` (`evansgariepy2015` §1.7.1 Cor 1, printed p. 45).
  2. `ae_tendsto_average_abs_sub_rpow_of_memLp_loc` (`evansgariepy2015` §1.7.1 Thm 1.33, printed p. 45).
  3. `ae_approxContinuousAt_of_aestronglyMeasurable` (`evansgariepy2015` §1.7.2 Thm 1.37, printed p. 47).
- **Unblocks**: `GomesUcer2026` (`sec:meas-bv` lines 1250–1338 and `cor:bv-chain` line 1403) and BV fine properties in `AnalysisBase/BoundedVariation`.

### Group G4: 1D Essential Variation, Slicing of BV Functions, and Maximum of BV Functions
- **Chapter in `book/structure.toml`**: `AnalysisBase/BoundedVariation` (cross-referenced from `docs/BV_PLAN.md` §3.4 & §5)
- **Target file**: `lean/AnalysisBase/BoundedVariation/OneDimensionalSlicing.lean`
- **Results (4 theorems)**:
  1. Characterization of 1D BV functions via essential pointwise variation (`evansgariepy2015` §5.10 Thm 5.21, printed p. 240).
  2. Slicing of $d$-dimensional BV functions along coordinate lines (`evansgariepy2015` §5.10 Thm 5.22, printed p. 241).
  3. Anisotropic cylinder BV chain rule for $\max(u_1, u_2)$ when $Du_i \in L^1$ and $\partial_t u_i$ are signed Radon measures (`GomesUcer2026` `max-of-subsolutions` lines 3204–3218).
  4. Scalar Lipschitz chain rule / convex-combination bound for $\max(u_1, u_2)$ in `MemBV Ω` (`GomesUcer2026` `cor:bv-chain` line 1403).

### Group G5: Local Lipschitz Continuity and Rademacher Differentiability of Convex Functions
- **Chapter in `book/structure.toml`**: `AnalysisBase/Convex`
- **Target file**: `lean/AnalysisBase/Convex/LocalLipschitz.lean`
- **Results (2 theorems)**:
  1. `ConvexOn.locallyLipschitzOn_of_isOpen` (`evansgariepy2015` §6.3 Thm 6.7 step 1, printed p. 281: a real-valued convex function on an open subset $\Omega \subseteq E n$ is locally Lipschitz on $\Omega$).
  2. `ConvexOn.ae_differentiableAt_of_isOpen` (`evansgariepy2015` §6.3 Thm 6.7 step 2: every convex function on an open set $\Omega \subseteq E n$ is Fréchet differentiable almost everywhere on $\Omega$, and belongs to $W^{1,\infty}_{\mathrm{loc}}(\Omega)$ by Group G1a).
- **Unblocks**: `FerreiraGomesUcer2025` (`Section 2` and `Section 5`).

---

## 5. Imprecisions and Normalization Notes in the Sources (Stated Neutrally for the Owner)

1. **Hausdorff measure normalization (`μH[d]` vs. `μHE[d]`)**:
   - In `evansgariepy2015` §2.1 Definition (printed p. 75), the $s$-dimensional Hausdorff premeasure is defined with the unit-ball volume normalization $\omega_s (\operatorname{diam} C / 2)^s$, so that $\mathcal{H}^n = \mathcal{L}^n$ on $\mathbb{R}^n$ (§2.2 Theorem 2.5, printed p. 80) and the area/coarea formulas (§3.3 Theorem 3.8, §3.4 Theorem 3.10) hold without an extra dimensional constant.
   - In Mathlib, `MeasureTheory.Measure.hausdorffMeasure d` (`μH[d]`, `Mathlib/MeasureTheory/Measure/Hausdorff.lean:60`) uses unnormalized $(\operatorname{ediam} C)^d$. On `(Fin d → ℝ)` (which has the sup metric), `μH[d] = volume` (`hausdorffMeasure_pi_real`), whereas on `EuclideanSpace ℝ (Fin d)` (which has the $\ell^2$ Euclidean metric), `μH[d]` differs from `volume` by a dimensional scalar factor.
   - Mathlib's `MeasureTheory.Measure.euclideanHausdorffMeasure d` (`μHE[d]`, `Mathlib/Geometry/Euclidean/Volume/Measure.lean:68`) multiplies `μH[d]` by `addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]`, so that `(μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) = volume` (`EuclideanSpace.euclideanHausdorffMeasure_eq_volume`) and `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume` holds with no dimensional prefactor.
   - **Recommendation**: All Euclidean area, coarea, and boundary-trace statements in `AnalysisBase/GeometricMeasure`, `AnalysisBase/Sobolev`, and `AnalysisBase/BoundedVariation` should use `μHE[d]` rather than unnormalized `μH[d]`.

2. **Kirszbraun's theorem vs. componentwise Lipschitz extension (`evansgariepy2015` §3.1.1 Theorem 3.1, printed p. 100)**:
   - `evansgariepy2015` §3.1.1 Theorem 3.1 states Kirszbraun's theorem with the exact Lipschitz constant $\operatorname{Lip}(\bar{f}) = \operatorname{Lip}(f)$ for maps $A \subseteq \mathbb{R}^n \to \mathbb{R}^m$, while the proof given on printed p. 101 first establishes the elementary componentwise McShane–Whitney extension with constant $\sqrt{m}\,\operatorname{Lip}(f)$ and remarks that all applications in Chapters 3–6 (Rademacher's theorem, area formula, coarea formula, $W^{1,\infty}_{\mathrm{loc}}$) only use the $\sqrt{m}\,\operatorname{Lip}(f)$ extension.
   - Mathlib's `LipschitzOnWith.extend_finite_dimension` uses an opaque basis equivalence constant `lipschitzExtensionConstant E'`. Proving `lipschitzOnWith_extend_euclidean` with the explicit constant `Real.toNNReal (Real.sqrt m) * K` in Group G1a gives a clean, explicit statement directly from `LipschitzOnWith.extend_pi` without needing the Zorn/ball-intersection proof of isometric Kirszbraun.

3. **Multiplicity function integrability in the general Area and Coarea Formulas (`evansgariepy2015` §3.3.2 Theorem 3.8, printed p. 116; §3.4.2 Theorem 3.10, printed p. 126)**:
   - `evansgariepy2015` writes the multiplicity function as $\mathcal{H}^0(A \cap f^{-1}\{y\})$ (for the area formula) and $\mathcal{H}^{n-m}(A \cap f^{-1}\{y\})$ (for the coarea formula) inside a Lebesgue/Hausdorff integral. In Lean 4, `Set.encard (s ∩ f ⁻¹' {y}) : ℝ≥0∞` equals `(μH[0] : Measure (E n)) (s ∩ f ⁻¹' {y})` and avoids Borel-space typeclasssynthesis overhead on counting fibers. Furthermore, every paper use of the area formula in `GomesRicciardi2026` is for injective maps (`InjOn f s`, Corollary 1 on p. 119 and Corollary 2 on p. 122), where the multiplicity factor is `Set.indicator (f '' s) 1 y`. Group G1b and Group G2 therefore prioritize the injective statements first.

4. **Forward-in-time parabolic cylinders in `GomesUcer2026` (`lem:HL-max-analogue-weak-1-1`, lines 1252–1259)**:
   - `GomesUcer2026` applies the Vitali covering argument to anisotropic forward-in-time cylinders $Q_r^+(t,x) = [t, t+r^2] \times B_r(x)$ rather than Euclidean balls. Mathlib's `VitaliFamily` (`Mathlib/MeasureTheory/Covering/VitaliFamily.lean`) is parameterized over any metric/topological space and any family of measurable sets satisfying the doubling/covering axioms, so `VitaliFamily.ae_tendsto_average` applies once a parabolic `VitaliFamily` on $\mathbb{R} \times \mathbb{T}^d$ is instantiated (or by equipping $\mathbb{R} \times \mathbb{T}^d$ with the parabolic metric $d_P((t,x),(s,y)) = \max(|t-s|^{1/2}, d_{\mathbb{T}^d}(x,y))$).
