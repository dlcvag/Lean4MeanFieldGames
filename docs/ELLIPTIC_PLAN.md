# Plan for the Linear Elliptic PDE Chapter on the Torus (`PDEBase.Elliptic`)

This document plans the linear second-order elliptic PDE theory on the $d$-dimensional flat torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ for Part II (`PDEBase`), Chapter `Elliptic` of `book/structure.toml`. Following `delegated/ELLIPTIC-PLAN/TASK.md` and Section 14 of `plan.md`, it covers:

1. **What the MFG papers and representative targets need**, citing exact paper lines and theorem labels.
2. **What Mathlib, this repository's `lean/`, and the read-only sibling repositories already provide**, with exact declaration names and file paths, together with a complete classification of the 25 `Elliptic` rows in `paper_registry/inventory/Brezis2011-classified.csv` (`brezisFunctionalAnalysisSobolev2010`) and Chapter 6 of Evans (`evansPartialDifferentialEquations2010`).
3. **Proposed exact Lean 4 statements for the first deliverable group (`ELLIPTIC-WEAK-EXISTENCE`)**, compiled with `sorry` against the pinned Mathlib (`v4.35.0`) and `AnalysisBase.Sobolev.TorusPoincare` in a scratch file outside the repository, requiring **no new public definitions** in Group 1, and explicitly isolating the single definition (`H2` / second-order weak derivative on $\mathbb{T}^d$) that will require owner approval before Group 4.
4. **Ordered deliverable groups of two to six results**, smallest useful first, each mapped to its chapter in `book/structure.toml`.
5. **Source imprecisions and boundary-to-torus adaptations**, stated neutrally for the owner.

---

## 1. What the Papers Need

Across the registered MFG papers (`paper_registry/ROADMAP.md` and `paper_registry/analysis/`) and the representative MFG theorem in Section 14 of `plan.md`, linear elliptic theory on $\mathbb{T}^d$ enters in four distinct ways:

### 1.1 Weak existence, uniqueness, and energy stability via Lax–Milgram on $\mathbb{T}^d$

- **Representative stationary MFG existence theorem (`plan.md` Section 14, lines 753–801, `exists_stationary_mfg_solution`)**:
  The decoupled fixed-point map on $\mathbb{T}^d$ solves at each step a linear divergence-form elliptic equation with drift for the value function $u$ and the stationary Fokker–Planck equation for the density $m$:
  $$-\Delta u + H(x, \nabla u) = V[m](x) - \bar{H} \quad \text{and} \quad -\Delta m - \operatorname{div}(m \, D_p H(x, \nabla u)) = 0 \quad \text{on } \mathbb{T}^d.$$
  Section 14 of `plan.md` (lines 791–798) explicitly lists the required `PDEBase` ingredients: *"Lax–Milgram on the zero-mean subspace of $H^1(\mathbb{T}^d)$, elliptic regularity, the maximum principle for $L^\infty$ bounds on $u$ and positivity of $m$, Rellich–Kondrachov compactness, and Schauder's fixed-point theorem."*
- **`FerreiraGomesTada2021` (`literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`, citekey `ferreiraExistenceWeakSolutions2019`)**:
  - **Section 5, Definition `defBfmu` (lines 1322–1335) and equation `(BL1)` (line 1340)**: Defines the regularized elliptic bilinear form $B[v_1, v_2]$ on the Hilbert space $\mathcal{B}_0 \subset H^{2k}(\Omega_T)$ and formulates the weak variational problem $B[v_1, v_2] = \langle f_1, v_2 \rangle$.
  - **Section 5, Proposition `ESBP1` (lines 1346–1383)**: Proves boundedness $|B[v_1, v_2]| \le C \|v_1\| \|v_2\|$ (line 1363) and coercivity $\|v_1\|^2 \le C B[v_1, v_1]$ (line 1380), then applies the Lax–Milgram theorem (lines 1381–1383) to obtain a unique weak solution $u_1^*$.
  - **Section 6, Proposition `ACC` (lines 1430–1603)**: Uses the bilinear identity $B[u_1^* - u_n^*, v_2] = \langle f_1 - f_n, v_2 \rangle$ (line 1572) tested against $v_2 = u_1^* - u_n^*$ (line 1581) to obtain Lipschitz/energy stability $\|u_1^* - u_n^*\| \le C \|f_1 - f_n\|$ (lines 1592–1595), and combines this with Rellich–Kondrachov compactness (line 1602) and Schaefer's fixed-point theorem (`thm:SFPT`, lines 1607–1616).
- **`FerreiraGomesUcer2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, citekey `ferreiraujo2025`)**:
  - **Section 1.2 (lines 233–241, 261–285)**: Contrasts elliptic Hilbert-space regularization $\langle A(v), w \rangle + \epsilon (v, w)_{H^{2k}(\mathbb{T}^d)}$ solved by Lax–Milgram/Browder–Minty with first-order monotone variational inequalities on $W^{1,\bar\gamma}(\mathbb{T}^d)$.
  - **Section 4 (lines 1066–1160, 1244)**: Uses the divergence-form weak transport identity $\int_{\mathbb{T}^d} m \, D_p H(x, Du) \cdot D\varphi \, dx = \int_{\mathbb{T}^d} (\theta - \bar\theta)\varphi \, dx$ (line 1158) and the torus Poincaré–Wirtinger inequality on $W^{1,\bar\gamma}(\mathbb{T}^d)$ (line 1244) to control centered solutions.

### 1.2 Divergence-form identities, difference quotients, and $H^2$ / higher Sobolev regularity on $\mathbb{T}^d$

- **`GomesUcer2026` (`<sibling folders>/WeakStrongUniqueness/paper/main.tex`)**:
  - **Section 4, Problem `Qproblem` (lines 1121–1136), Problem `Qproblem-log` (lines 1148–1159), and regularized elliptic system `(Rmfg)` (lines 1167–1188)**: Studies the stationary divergence-form elliptic MFG system on $\mathbb{T}^d$:
    $$\left\{\begin{aligned}
    &\operatorname{div}(a(x) D u) - b(x)\cdot Du + \tfrac{1}{2}|Du|^2 - u = \ln m(x) + V(x),\\
    &\operatorname{div}(a(x) D m) + \operatorname{div}(m b(x)) - \operatorname{div}(m Du) - m + 1 = 0,
    \end{aligned}\right.$$
    under uniform ellipticity $a \in C^2(\mathbb{T}^d)$, $\min_{x \in \mathbb{T}^d} a(x) > 0$, $\|Da\|_{L^\infty(\mathbb{T}^d)} < 1$ (Assumption 5, lines 1138–1144).
  - **Lemma `Lemma:FOE` (First-Order Estimates, lines 1201–1238)**: Uses the divergence-form product identities $\operatorname{div}(a Dv) = a \Delta v + Da \cdot Dv$ and $\Delta(a \eta) = \operatorname{div}(a D\eta) + \operatorname{div}(\eta Da)$ and integration by parts on $\mathbb{T}^d$ to bound $\|u\|_{L^2(\mathbb{T}^d)}$, $\|Du\|_{L^2(\mathbb{T}^d)}$, and $\int_{\mathbb{T}^d} m |Du|^2 \, dx$.
  - **Lemma `Lemma:SOE` (Second-Order Estimates, lines 1241–1314) and Corollary `cor1` (lines 1318–1346)**: Differentiates the first equation in $x_j$ (testing against $m_{x_j}$) and the second equation against $u_{x_j x_j}$ (lines 1254–1276), uses Bochner's identity $\sum_j u_{x_j} (\Delta u)_{x_j} = \frac{1}{2}\Delta(|Du|^2) - |D^2 u|^2$ (line 1261), absorbs mixed terms via Cauchy–Schwarz with $\varepsilon$, and applies the torus Poincaré inequality (lines 1341–1345) to obtain uniform $H^1(\mathbb{T}^d)$ bounds on $m^{\varepsilon,\delta}$ and $u^{\varepsilon,\delta}$ and weighted $H^2(\mathbb{T}^d)$ bounds $\int_{\mathbb{T}^d} m |D^2 u|^2 \, dx \le C$.
  - **Theorem `Th:IR` (Improved Regularity, lines 1349–1407)**: Passes to the limit as $\delta \to 0$ using Rellich–Kondrachov compactness $W^{1,2}(\mathbb{T}^d) \hookrightarrow\hookrightarrow L^2(\mathbb{T}^d)$ (line 1379) and weak lower semicontinuity in $W^{1,2}(\mathbb{T}^d)$ (lines 1378–1385).
- **`GomesPimentelSanchezMorgado2015` (`literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`, citekey `gomesRegularitySolutionsTime2015`)**:
  - **Section 5 (lines 800–975) and Section 8 (lines 1556–1660)**: Differentiates the PDE twice in spatial directions on $\mathbb{T}^d$ (`D^2_{xx} u`) and integrates by parts on $\mathbb{T}^d$ to obtain second-order Sobolev estimates.
  - **Section 11, Corollaries `uregular`, `mregular`, `m+regular` (lines 2170–2335) and bootstrapping (lines 2662–2664)**: Iterates spatial Sobolev regularity on $\mathbb{T}^d$ to conclude smoothness ($C^\infty$) of $(u, m)$.
- **`GomesPimentelSanchezMorgado2016` (`literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`, citekey `gomes2016regularity`)**:
  - **Section 3 (lines 424–524) and Section 4 Proposition `elsoe1` (lines 570–589)**: Establishes second-order spatial Sobolev estimates $\|D^2 u\|_{L^2(\mathbb{T}^d)}^2$ on $\mathbb{T}^d$ and bootstraps higher spatial derivatives in Section 5 (`igain`, lines 591–810).

### 1.3 Maximum principles, comparison, positivity, and $L^\infty$ bounds on $\mathbb{T}^d$

- **Weak maximum principle and $L^\infty(\mathbb{T}^d)$ a priori bounds**:
  - For $-\operatorname{div}(A \nabla u) + b \cdot \nabla u + c u = f$ on $\mathbb{T}^d$ with $c(x) \ge c_0 > 0$: both the Stampacchia truncation method on $W^{1,2}(\mathbb{T}^d)$ (Brezis Theorem 9.27 / Proposition 9.30, using `(u - K)_+ \in W^{1,2}(\mathbb{T}^d)` from `TorusLattice.posPart`) when $b = 0$ (or $\operatorname{div} b \le 0$) and the classical maximum principle on $C^2(\mathbb{T}^d)$ (Brezis Remark 27 / Evans §6.4 Theorems 1–2) yield:
    $$\frac{\operatorname{ess\,inf}_{\mathbb{T}^d} f}{c_0} \le u(x) \le \frac{\operatorname{ess\,sup}_{\mathbb{T}^d} f}{c_0} \quad \text{and} \quad \|u\|_{L^\infty(\mathbb{T}^d)} \le \frac{1}{c_0}\|f\|_{L^\infty(\mathbb{T}^d)}.$$
  - Used in `GomesUcer2026` (`main.tex` lines 1188, 1192, 1413–1414) and `plan.md` §14 (lines 793–795) to bound $\|u\|_{L^\infty(\mathbb{T}^d)}$ and ensure nonnegativity of the density $m \ge 0$.
- **Strong maximum principle and strict positivity $m > 0$ on $\mathbb{T}^d$**:
  - Because $\mathbb{T}^d$ is a compact connected manifold without boundary, every point $x_0 \in \mathbb{T}^d$ is an interior point. By the strong maximum principle (Brezis Theorem 9.36 / Corollary 9.37; Evans §6.4 Theorems 3–4) and Harnack's inequality (Evans §6.4 Theorem 5; `DeGiorgi/Harnack.lean`), any subsolution of $-\sum_{i,j} a_{ij} \partial_i \partial_j u + \sum_i b_i \partial_i u \le 0$ on $\mathbb{T}^d$ is constant (since it attains its global maximum on the compact space $\mathbb{T}^d$), and any nonnegative nontrivial solution of the stationary Fokker–Planck equation on $\mathbb{T}^d$ satisfies $\min_{\mathbb{T}^d} m > 0$.
  - Used in `GomesUcer2026` (`main.tex` lines 1188, 1413–1414: $m^{\varepsilon,\delta} > 0$, $\ln m$ well-defined), `GomesPimentelSanchezMorgado2015` (`cpde_final.tex` lines 824, 1017), and `GomesPimentelSanchezMorgado2016` (`super-April2015.tex` lines 268, 366–369, Lemma `imphc0` lines 460–472).

### 1.4 Fredholm alternative and spectral decomposition on $\mathbb{T}^d$

- **Fredholm alternative for general divergence-form operators with drift on $\mathbb{T}^d$** (Brezis Theorem 9.23 and Remark 23; Evans §6.2.3 Theorems 4–6):
  - Needed when the first-order drift $b \cdot \nabla u$ or zero-order term $c(x)$ makes the bilinear form non-coercive, and specifically for:
    1. **Uniqueness-implies-existence with drift** (Brezis Chapter 9 Remark 23): when $c(x) \ge c_0 > 0$ (or $c(x) \ge 0$ on the zero-mean subspace), the maximum principle gives uniqueness ($f = 0 \implies u = 0$) for arbitrary bounded drift $b$, and the Fredholm alternative converts uniqueness into existence and boundedness of the inverse (`Evans` §6.2 Theorem 6) without any smallness condition on $\|b\|_{L^\infty}$.
    2. **Solvability of the zero-potential Poisson equation $-\operatorname{div}(A \nabla u) = f$ on $\mathbb{T}^d$**: the kernel of $L^*$ consists of constants, so a weak solution $u \in H^1(\mathbb{T}^d)$ exists if and only if $\int_{\mathbb{T}^d} f \, d\mu_{\mathbb{T}^d} = 0$, and is unique in the zero-mean subspace $\{u \in H^1(\mathbb{T}^d) : \int_{\mathbb{T}^d} u = 0\}$.
    3. **Stationary Fokker–Planck equation $-\operatorname{div}(A \nabla m) - \operatorname{div}(m b) = 0$ on $\mathbb{T}^d$**: this is the formal adjoint equation $L^* m = 0$ of $L u = -\operatorname{div}(A^T \nabla u) + b \cdot \nabla u$. By the strong maximum principle on $\mathbb{T}^d$, $\ker L = \mathbb{R} \cdot 1$ is one-dimensional; by the Fredholm alternative (Evans §6.2 Theorem 4(ii)), $\dim \ker L^* = \dim \ker L = 1$, providing a unique invariant probability density $m \in H^1(\mathbb{T}^d)$ with $m > 0$ and $\int_{\mathbb{T}^d} m = 1$.
- **Hilbert basis of eigenfunctions of $-\operatorname{div}(A \nabla \cdot)$ on $L^2(\mathbb{T}^d)$** (Brezis Theorem 9.31 and Remarks 28–30; Evans §6.5 Theorems 1–2):
  - Used for Galerkin approximations and high-order elliptic regularizations $(u, v)_{H^{2k}(\mathbb{T}^d)} = \int_{\mathbb{T}^d} (u v + \Delta^k u \Delta^k v)$ in `FerreiraGomesTada2021` (`FGT_Jan2020.tex` lines 1326–1333) and `GomesUcer2026` (`main.tex` lines 1169–1170).

---

## 2. What Mathlib, `lean/`, and the Sibling Repositories Already Have

### 2.1 Mathlib (`v4.35.0`)

Confirmed by searching `.lake/packages/mathlib/Mathlib/`:

| Mathematical Concept | Mathlib File | Exact Declarations |
|---|---|---|
| Coercive bilinear forms on any normed space | `Mathlib/Analysis/Normed/Operator/NormedSpace.lean` | `IsCoercive` (line 321: `∃ C, 0 < C ∧ ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u`) |
| Lax–Milgram theorem on real Hilbert spaces | `Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean` | `IsCoercive.continuousLinearMapOfBilin` (line 45), `IsCoercive.bounded_below` (line 60), `IsCoercive.range_closed` (line 72), `IsCoercive.range_eq_top` (line 80), `IsCoercive.continuousLinearEquivOfBilin` (line 105), `IsCoercive.continuousLinearEquivOfBilin_apply` (line 115), `IsCoercive.unique_continuousLinearEquivOfBilin` (line 121) |
| Fréchet–Riesz representation on Hilbert spaces | `Mathlib/Analysis/InnerProductSpace/Dual.lean` | `InnerProductSpace.toDual` (line 136), `InnerProductSpace.toDual_apply` (line 142) |
| Fredholm alternative for compact operators | `Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean` | `IsCompactOperator.injective_AddSubgroupHom_iff_surjective` (line 149), `IsCompactOperator.bijective_AddSubgroupHom_of_injective` (line 158), `IsCompactOperator.hasEigenvalue_or_mem_resolventSet` (line 165), `IsCompactOperator.hasEigenvalue_iff_mem_spectrum` (line 222) |
| Spectral theorem for compact self-adjoint operators | `Mathlib/Analysis/InnerProductSpace/Spectrum.lean` | `ContinuousLinearMap.IsSymmetric.hasEigenvalue_iSup_of_isCompactOperator` (line 221), `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot` (line 442), `ContinuousLinearMap.HasEigenvector.orthogonal_of_ne` (line 449), `ContinuousLinearMap.finite_dimensional_eigenspace` (line 462) |
| Rayleigh quotient for symmetric operators | `Mathlib/Analysis/InnerProductSpace/Rayleigh.lean` | `ContinuousLinearMap.IsSymmetric.hasEigenvalue_iSup_of_finiteDimensional` |
| Bochner / $L^p$ pairing and Hölder duality | `Mathlib/MeasureTheory/Function/LpSpace/ContinuousLinearMap.lean`, `Mathlib/MeasureTheory/Function/L2Space.lean` | `ContinuousLinearMap.lpPairing`, `ContinuousLinearMap.lpPairing_eq_integral`, `L2.inner_def`, `MemLp.integrable_mul` |

### 2.2 This Repository (`lean/`)

Confirmed by inspecting `lean/AnalysisBase/`:

| Component | File in `lean/` | Exact Declarations |
|---|---|---|
| Hybrid torus model $\mathbb{T}^d = \text{UnitAddTorus (Fin } d)$ and Haar measure $\mu_{\mathbb{T}^d}$ | `lean/AnalysisBase/Domains/TorusModel.lean` | `AnalysisBase.Domains.torusMeasure`, `AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.torusTranslate`, `AnalysisBase.Domains.torusTranslate_isometry`, `AnalysisBase.Domains.partialDeriv`, `AnalysisBase.Domains.smooth_periodic_ibp`, `AnalysisBase.Domains.torusQuotient`, `AnalysisBase.Domains.cellEquiv` |
| Weak derivatives and smooth periodic test functions on $\mathbb{T}^d$ | `lean/AnalysisBase/Domains/TorusWeakDerivative.lean` | `AnalysisBase.Domains.torusSection`, `AnalysisBase.Domains.SmoothPeriodic`, `SmoothPeriodic.toTorus`, `SmoothPeriodic.derivToTorus`, `SmoothPeriodic.toTorus_memLp_top`, `SmoothPeriodic.derivToTorus_memLp_top`, `AnalysisBase.Domains.HasWeakDeriv`, `HasWeakDeriv.unique_ae`, `HasWeakDeriv.smoothPeriodic` |
| Convolution smoothing on $\mathbb{T}^d$ | `lean/AnalysisBase/Domains/TorusSmoothing.lean` | `AnalysisBase.Domains.torusConvolve`, `AnalysisBase.Domains.torusMollifier`, `AnalysisBase.Domains.torusSmoothApprox` |
| Torus Sobolev space $W^{1,p}(\mathbb{T}^d)$ (`W1p d p`) | `lean/AnalysisBase/Sobolev/Torus.lean` | `AnalysisBase.Sobolev.Torus.W1p`, `value`, `gradient`, `gradientField`, `gradientLp`, `testPairing`, `testPairing_apply`, `hasWeakDeriv`, `ofWeakGradient`, `ofSmooth`, `value_ofSmooth`, `gradient_ofSmooth`, `const`, `value_const`, `gradient_const`, `shift`, `reflexive`, `separableSpace`, `exists_subseq_weakly_tendsto` |
| Smooth density in $W^{1,p}(\mathbb{T}^d)$ | `lean/AnalysisBase/Sobolev/TorusDensity.lean` | `AnalysisBase.Sobolev.TorusDensity.smoothApproximation`, `smoothApproximation_tendsto`, `denseRange_ofSmooth` |
| Stampacchia chain rule and lattice operations on $W^{1,p}(\mathbb{T}^d)$ | `lean/AnalysisBase/Sobolev/TorusLattice.lean` | `AnalysisBase.Sobolev.TorusLattice.compSmooth`, `value_compSmooth`, `gradient_compSmooth`, `posPart`, `value_posPart`, `gradient_posPart`, `abs`, `sup`, `inf`, `gradient_eq_zero_on_level`, `gradient_eq_zero_on_zero` |
| Mean functional and Poincaré–Wirtinger inequality on $W^{1,p}(\mathbb{T}^d)$ | `lean/AnalysisBase/Sobolev/TorusPoincare.lean` | `AnalysisBase.Sobolev.TorusPoincare.mean`, `mean_apply`, `centeredValue`, `centeredValue_ae_eq`, `poincare`, `poincare_gradientLp`, `poincare_eLpNorm` |
| Stampacchia and Browder–Minty variational inequalities | `lean/AnalysisBase/Monotone/Stampacchia.lean`, `lean/AnalysisBase/Monotone/VariationalInequality.lean` | `AnalysisBase.Monotone.existsUnique_stampacchia` (line 73), `AnalysisBase.Monotone.exists_strong_vi` (line 460), `AnalysisBase.Monotone.existsUnique_strong_vi_of_stronglyMonotone` (line 495) |

### 2.3 Read-Only Sibling Repositories

Confirmed by searching `<sibling folders>/DeGiorgi` and `<sibling folders>/WeakStrongUniqueness`:

1. **`<sibling folders>/DeGiorgi`**:
   - `DeGiorgi/EllipticCoefficients.lean`: `DeGiorgi.EllipticCoeff` (line 47: bundled symmetric measurable matrix $A(x)$ with $\lambda |\xi|^2 \le \langle A(x)\xi, \xi\rangle \le \Lambda |\xi|^2$), `EllipticCoeff.quadForm_lower` (line 95), `EllipticCoeff.bilinear_bound` (line 125).
   - `DeGiorgi/WeakFormulation/BilinearForm.lean`: `DeGiorgi.bilinFormOfCoeff` (line 31), `DeGiorgi.bilinForm_bound` (line 105), `DeGiorgi.bilinForm_coercive` (line 161).
   - `DeGiorgi/WeakFormulation/CoefficientOperator.lean`: `DeGiorgi.coeffMulLpL` (line 124: continuous linear multiplication on $L^2$ by bounded measurable $A_{ij}$), `DeGiorgi.coeffBilinSubmodule` (line 180), `DeGiorgi.coeffBilinSubmodule_coercive` (line 204).
   - `DeGiorgi/WeakFormulation/ExistenceTheory.lean`: `DeGiorgi.weakProblem_exists` (line 33: applies Mathlib's `IsCoercive.continuousLinearEquivOfBilin` and `InnerProductSpace.toDual.symm` to produce weak solutions).
   - `DeGiorgi/StampacchiaTruncation.lean`, `DeGiorgi/DeGiorgiIteration.lean`, `DeGiorgi/MoserIteration.lean`, `DeGiorgi/Holder.lean`, `DeGiorgi/Harnack.lean`: De Giorgi–Nash–Moser $L^\infty$ bounds, oscillation decay, $C^{0,\alpha}$ regularity, and weak Harnack inequality for divergence-form equations with $L^\infty$ coefficients.
2. **`<sibling folders>/WeakStrongUniqueness`**:
   - `WeakStrongMFG/Quadratic/Defs.lean`: `WeakStrongMFG.Quadratic.EllipticCoeff` (line 74), `gradPer` (line 94), `divPer` (line 100), `periodicLaplacian` (line 106), `divGradCoeff` (line 112: $\operatorname{div}(a \nabla v)$), `divPer_mul_gradient` (line 132: $\operatorname{div}(a \nabla v) = a \Delta v + \nabla a \cdot \nabla v$), `periodicLaplacian_mul_eq_divPer_add` (line 154: $\Delta(a\eta) = \operatorname{div}(a\nabla\eta) + \operatorname{div}(\eta\nabla a)$), `PeriodicIBPData` (line 183).
   - `WeakStrongMFG/Quadratic/Estimates.lean`: `first_order_estimates` and `second_order_estimates` (formalizing `Lemma:FOE` and `Lemma:SOE` of `GomesUcer2026`).
   - `WeakStrongMFG/Quadratic/ImprovedRegularity.lean`: `cor1_core_bounds` (line 229), `uniform_W12_bounds` (line 761).
   - `WeakStrongMFG/Quadratic/Rellich.lean`: `rellichKondrachovPer` (line 132: sequential compactness of $W^{1,2}(\mathbb{T}^d) \hookrightarrow L^2(\mathbb{T}^d)$ via convolution approximation and Arzelà–Ascoli).

### 2.4 Mapping of Brezis (`Brezis2011-classified.csv` rows with `chapter = Elliptic`) and Evans Chapter 6

#### Brezis rows with `chapter = Elliptic` (25 rows)

| Brezis Item | Topic in Brezis | Torus Disposition in `PDEBase.Elliptic` |
|---|---|---|
| Prop 8.15, Prop 8.16, Prop 8.17, Thm 8.18, Prop 8.19, Prop 8.20, Thm 8.21, Thm 8.22 | 1D model boundary value problems on $I = (0,1)$ (Dirichlet, Neumann, maximum principle, Lax–Milgram, Green's function, Sturm–Liouville eigenfunctions) | Subsumed in arbitrary dimension $d \ge 1$ on $\mathbb{T}^d$ by the $d$-dimensional torus results below (specifically: Prop 8.15/8.17/8.19 $\to$ Group 1; Thm 8.18 $\to$ Group 3; Thm 8.21 $\to$ Group 6). Boundary-trace-specific items (Prop 8.16 inhomogeneous Dirichlet, Prop 8.20 Robin) have no boundary counterpart on $\mathbb{T}^d$. |
| **Theorem 9.21** & **Proposition 9.24** | Existence, uniqueness, and Dirichlet energy minimization for $-\Delta u + u = f$ ($H_0^1(\Omega)$ and $H^1(\Omega)$) | **Group 1 (`ELLIPTIC-WEAK-EXISTENCE`)**: `existsUnique_weakSolution_helmholtz`, `weakSolution_helmholtz_iff_isMinOn_energy` on $W^{1,2}(\mathbb{T}^d)$. |
| Proposition 9.22 | Inhomogeneous Dirichlet problem on $K = \{v \in H^1(\Omega) : v - \tilde{g} \in H_0^1(\Omega)\}$ via Stampacchia | Boundary-specific; on $\mathbb{T}^d$, affine subspace / prescribed-mean constraints $\{v \in W^{1,2}(\mathbb{T}^d) : \text{mean } v = m_0\}$ are covered by `existsUnique_weakSolution_zeroMean_divForm` in **Group 1**. |
| **Theorem 9.23** (and Remark 23) | Fredholm alternative for $-\operatorname{div}(A\nabla u) + b\cdot\nabla u + a_0 u = f$ | **Group 5 (`ELLIPTIC-FREDHOLM`)**: finite-dimensional kernel, orthogonality condition for solvability, and uniqueness-implies-existence on $W^{1,2}(\mathbb{T}^d)$. |
| **Theorem 9.25** & **Theorem 9.26** (and Remark 24) | $H^2$ and $H^{m+2}$ regularity by Nirenberg difference quotients | **Group 4 (`ELLIPTIC-H2-REGULARITY`)**: difference-quotient $H^2(\mathbb{T}^d)$ and higher Sobolev regularity on $\mathbb{T}^d$ (purely interior/translation-invariant on $\mathbb{T}^d$: no boundary flattening needed). |
| **Theorem 9.27**, **Corollary 9.28**, **Proposition 9.29**, **Proposition 9.30** | Weak maximum principle and $L^\infty$ bounds by Stampacchia truncation | **Group 3 (`ELLIPTIC-WEAK-MAX-PRINCIPLE`)**: Stampacchia truncation maximum principle, comparison, nonnegativity, and $L^\infty(\mathbb{T}^d)$ bounds on $W^{1,2}(\mathbb{T}^d)$ via `TorusLattice.posPart`. |
| **Theorem 9.31** (and Remarks 28–30) | Hilbert basis of eigenfunctions of $-\Delta$ / $-\operatorname{div}(A\nabla\cdot)$ in $L^2$ | **Group 6 (`ELLIPTIC-SPECTRAL`)**: compact self-adjoint resolvent and orthonormal eigenbasis in $L^2(\mathbb{T}^d)$. |
| Theorem 9.32, Theorem 9.33, Theorem 9.34 | Comment-section survey statements without proofs in Brezis: Calderón–Zygmund $W^{2,p}$, Schauder $C^{2,\alpha}$, De Giorgi–Nash $C^{0,\alpha}$ | Out of scope for the Hilbertian Chapter 9 core; De Giorgi–Nash $L^\infty$/$C^{0,\alpha}$ already exists in the sibling `DeGiorgi/` repository if needed later. |
| Theorem 9.35 | Continuous Dirichlet data $u = g \in C(\partial\Omega)$ by uniform approximation | Boundary-specific (empty boundary on $\mathbb{T}^d$). |
| **Theorem 9.36** & **Corollary 9.37** | Strong maximum principle (Hopf) and strict positivity ($u > 0$ or $u \equiv 0$) | **Group 6 (`ELLIPTIC-STRONG-MAX-POS`)** or **Group 3/4**: classical maximum principle and strict positivity on $\mathbb{T}^d$. |

#### Evans Chapter 6 (`evansPartialDifferentialEquations2010`, §§6.1–6.5)

| Evans Section & Theorem | Topic | Torus Disposition in `PDEBase.Elliptic` |
|---|---|---|
| §6.1.1–6.1.2 | Divergence vs. nondivergence form, uniform ellipticity, weak solutions in $H^1$ with $H^{-1}$ right-hand side $f - \operatorname{div} F$ | **Group 1 (`ELLIPTIC-WEAK-EXISTENCE`)** & **Group 2 (`ELLIPTIC-DRIFT-GÅRDING`)**. |
| §6.2.1 Theorem 1 | Abstract Lax–Milgram theorem | Already in Mathlib (`IsCoercive.continuousLinearEquivOfBilin`) and `lean/AnalysisBase/Monotone/Stampacchia.lean` (`existsUnique_stampacchia`). |
| §6.2.2 Theorem 2 & Theorem 3 | Energy estimates (Gårding's inequality $B[u,u] + \gamma \|u\|_{L^2}^2 \ge \beta \|u\|_{H^1}^2$) and First Existence Theorem for $Lu + \mu u = f$ ($\mu > \gamma$) | **Group 1** (drift-free coercive case) and **Group 2 (`ELLIPTIC-DRIFT-GARDING`)** (general drift $b \cdot \nabla u$ and Gårding shift). |
| §6.2.3 Theorems 4, 5, 6 | Fredholm alternative, countable discrete spectrum $\Sigma$, and boundedness of $(L - \lambda I)^{-1}$ for $\lambda \notin \Sigma$ | **Group 5 (`ELLIPTIC-FREDHOLM`)**. |
| §6.3.1 Theorems 1, 2, 3 & §6.3.2 Theorems 4, 5, 6 | Difference-quotient $H^2$ regularity, higher $H^{m+2}$ regularity, and $C^\infty$ smoothness | **Group 4 (`ELLIPTIC-H2-REGULARITY`)** (on $\mathbb{T}^d$, global regularity coincides with interior regularity without cutoff functions $\zeta$, because $\mathbb{T}^d$ is translation-invariant!). |
| §6.4.1 Theorems 1, 2 & §6.4.2 Hopf's Lemma, Theorems 3, 4 & §6.4.3 Theorem 5 | Weak and strong maximum principles and Harnack's inequality | **Group 3 (`ELLIPTIC-WEAK-MAX-PRINCIPLE`)** (both weak Stampacchia and classical $C^2$ forms on $\mathbb{T}^d$). |
| §6.5.1 Theorems 1, 2 & §6.5.2 Theorem 3 | Eigenvalues of symmetric elliptic operators, Rayleigh quotient, principal eigenvalue | **Group 6 (`ELLIPTIC-SPECTRAL`)**. |

---

## 3. Proposed Exact Lean 4 Statements for Group 1 (`ELLIPTIC-WEAK-EXISTENCE`)

### 3.1 Setting and Design Choices (per `plan.md` Section 14)

1. **Torus Sobolev setting (`W1p d 2` on `UnitAddTorus (Fin d)`)**:
   Per `docs/TORUS_MODEL.md`, `docs/TORUS_SOBOLEV.md`, and Section 14 of `plan.md`, the domain is `UnitAddTorus (Fin d)` equipped with `torusMeasure d`, and the first-order Hilbertian Sobolev space is `W1p d 2` from `AnalysisBase.Sobolev.Torus`.
2. **Zero new public definitions in Group 1**:
   - Every weak equation in Group 1 is stated directly in terms of standard Bochner integrals over `torusMeasure d` using `value u`, `gradient i u`, `ofSmooth 2 φ`, and `mean u`.
   - This avoids introducing any unapproved wrapper structure for elliptic coefficients or weak solutions in the public specification.
   - All integrals in the statements below are **non-vacuous**: for `u, v : W1p d 2`, `value u`, `value v`, `gradient i u`, `gradient j v` lie in `Lp ℝ 2 (torusMeasure d)`, and `A i j`, `c` satisfy `MemLp · ⊤ (torusMeasure d)`, so every integrand is a product of an $L^\infty$ function and two $L^2$ functions on a probability measure space and is genuinely integrable by `MemLp.integrable_mul`.
3. **How Lax–Milgram applies to `W1p d 2` in the proofs**:
   - `W1p d 2` is defined in `lean/AnalysisBase/Sobolev/Torus.lean` as a closed submodule of `Lp ℝ 2 (torusMeasure d) × (Fin d → Lp ℝ 2 (torusMeasure d))`, which inherits the product `sup` norm rather than an `InnerProductSpace` instance on `W1p d 2` itself.
   - In the proof file, one can either:
     (a) apply `AnalysisBase.Monotone.existsUnique_strong_vi_of_stronglyMonotone` (`lean/AnalysisBase/Monotone/VariationalInequality.lean:495`) directly on the reflexive Banach space `W1p d 2` (`Torus.reflexive`) with $K = \top$—which requires **only** `NormedAddCommGroup`, `NormedSpace ℝ`, and ` CompleteSpace` (no `InnerProductSpace` instance needed!), or
     (b) equip the graph with the equivalent $\ell^2$-product inner product via `WithLp 2` and apply `IsCoercive.continuousLinearEquivOfBilin` (`Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean:105`).
   - Route (a) via `existsUnique_strong_vi_of_stronglyMonotone` (already proved on `main` in `lean/AnalysisBase/Monotone/VariationalInequality.lean`!) works immediately on both `W1p d 2` and its closed zero-mean subspace `LinearMap.ker (mean (d := d) (p := 2)).toLinearMap` without constructing any auxiliary Hilbert-space type wrapper.
4. **Future definition needing owner approval (for Group 4 only)**:
   - Groups 1, 2, 3, and 5 require **no new public definitions** (they operate entirely on `W1p d 2` and `SmoothPeriodic d`).
   - Group 4 ($H^2(\mathbb{T}^d)$ regularity) needs a predicate or space for second-order weak derivatives on $\mathbb{T}^d$. Even there, we can either state $H^2$ regularity with **zero new definitions** as $\forall i : \text{Fin } d, \exists w_i : \text{W1p } d\ 2, \text{value } w_i = \text{gradient } i\ u$ (meaning each weak partial derivative $\partial_i u \in L^2(\mathbb{T}^d)$ itself belongs to $W^{1,2}(\mathbb{T}^d)$!), or, if the owner prefers a bundled space `W2p d p`, propose that single definition for approval before Group 4. Expressing $u \in H^2(\mathbb{T}^d)$ as $\forall i : \text{Fin } d, \exists w_i : \text{W1p } d\ 2, \text{value } w_i = \text{gradient } i\ u$ is completely transparent and requires **zero new definitions**.

### 3.2 Compiled Candidate Lean 4 Statements for Group 1

The following file was written to the scratch path outside the repository and compiled with `lake env lean` against the pinned Mathlib and `AnalysisBase.Sobolev.TorusPoincare` with zero errors (only the 6 expected `sorry` warnings):

```lean
/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusPoincare

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal
open AnalysisBase.Domains
open AnalysisBase.Sobolev
open AnalysisBase.Sobolev.Torus
open AnalysisBase.Sobolev.TorusPoincare

namespace PDEBase.Elliptic

variable {d : ℕ}

/-- **Step A (Classical-to-weak identity for the screened Poisson / Helmholtz operator on `𝕋^d`)**
(Brezis Chapter 9, Section 9.5 Step A; Evans Section 6.1.2).
For any smooth periodic function `φ : SmoothPeriodic d`, its Sobolev embedding
`ofSmooth 2 φ : W1p d 2` satisfies the weak variational identity against every test function
`v ∈ W^{1,2}(𝕋^d)`. -/
theorem classical_isWeakSolution_helmholtz
    (μ : ℝ) (φ : SmoothPeriodic d) (v : W1p d 2) :
    (∑ i : Fin d,
        ∫ x, gradient i (ofSmooth 2 φ) x * gradient i v x ∂(torusMeasure d)) +
      μ * ∫ x, value (ofSmooth 2 φ) x * value v x ∂(torusMeasure d) =
    ∫ x,
      (- ∑ i : Fin d, partialDeriv i (partialDeriv i φ) (torusSection d x) +
          μ * φ.toTorus x) *
        value v x ∂(torusMeasure d) := by
  sorry

/-- **Existence and uniqueness of weak solutions to `-\Delta u + \mu u = f` on `𝕋^d`**
(Brezis Theorem 9.21 and Proposition 9.24, torus analogue).
For every `μ > 0` and `f ∈ L^2(𝕋^d)`, there exists a unique `u ∈ W^{1,2}(𝕋^d)` satisfying the
weak formulation of `-\Delta u + \mu u = f` against all `v ∈ W^{1,2}(𝕋^d)`. -/
theorem existsUnique_weakSolution_helmholtz
    {μ : ℝ} (hμ : 0 < μ) (f : Lp ℝ 2 (torusMeasure d)) :
    ∃! u : W1p d 2, ∀ v : W1p d 2,
      (∑ i : Fin d, ∫ x, gradient i u x * gradient i v x ∂(torusMeasure d)) +
        μ * ∫ x, value u x * value v x ∂(torusMeasure d) =
      ∫ x, f x * value v x ∂(torusMeasure d) := by
  sorry

/-- **Dirichlet's principle on `𝕋^d`** (Brezis Theorem 9.21 and Proposition 9.24, variational
characterization).
For `μ > 0` and `f ∈ L^2(𝕋^d)`, a function `u ∈ W^{1,2}(𝕋^d)` is the weak solution of
`-\Delta u + \mu u = f` if and only if it minimizes the Dirichlet energy functional
`v ↦ (1/2) ∑_i ∫ |\partial_i v|^2 + (\mu/2) ∫ |v|^2 - ∫ f v` over `W^{1,2}(𝕋^d)`. -/
theorem weakSolution_helmholtz_iff_isMinOn_energy
    {μ : ℝ} (hμ : 0 < μ) (f : Lp ℝ 2 (torusMeasure d)) (u : W1p d 2) :
    (∀ v : W1p d 2,
      (∑ i : Fin d, ∫ x, gradient i u x * gradient i v x ∂(torusMeasure d)) +
        μ * ∫ x, value u x * value v x ∂(torusMeasure d) =
      ∫ x, f x * value v x ∂(torusMeasure d)) ↔
    ∀ v : W1p d 2,
      (1 / 2 : ℝ) * (∑ i : Fin d, ∫ x, (gradient i u x) ^ 2 ∂(torusMeasure d)) +
        (μ / 2) * (∫ x, (value u x) ^ 2 ∂(torusMeasure d)) -
        ∫ x, f x * value u x ∂(torusMeasure d) ≤
      (1 / 2 : ℝ) * (∑ i : Fin d, ∫ x, (gradient i v x) ^ 2 ∂(torusMeasure d)) +
        (μ / 2) * (∫ x, (value v x) ^ 2 ∂(torusMeasure d)) -
        ∫ x, f x * value v x ∂(torusMeasure d) := by
  sorry

/-- **Lax–Milgram existence and uniqueness for general coercive divergence-form elliptic equations
on `𝕋^d`** (Brezis Chapter 9, Section 9.5 Example 3; Evans Section 6.2 Theorem 3).
Given uniformly elliptic bounded measurable diffusion coefficients `A_{ij} ∈ L^∞(𝕋^d)` with
ellipticity constant `θ > 0`, a bounded measurable potential `c ∈ L^∞(𝕋^d)` with `c(x) ≥ c₀ > 0`,
and source terms `f ∈ L^2(𝕋^d)`, `F : Fin d → L^2(𝕋^d)` representing `f - \operatorname{div} F` in
`H^{-1}(𝕋^d)`, there exists a unique weak solution `u ∈ W^{1,2}(𝕋^d)`. -/
theorem existsUnique_weakSolution_divForm
    (A : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ) (c : UnitAddTorus (Fin d) → ℝ)
    {θ c₀ : ℝ} (hθ : 0 < θ) (hc₀ : 0 < c₀)
    (hA_bdd : ∀ i j : Fin d, MemLp (A i j) ⊤ (torusMeasure d))
    (hc_bdd : MemLp c ⊤ (torusMeasure d))
    (hA_ell : ∀ (x : UnitAddTorus (Fin d)) (ξ : Fin d → ℝ),
      θ * (∑ i : Fin d, (ξ i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, A i j x * ξ i * ξ j)
    (hc_pos : ∀ x : UnitAddTorus (Fin d), c₀ ≤ c x)
    (f : Lp ℝ 2 (torusMeasure d)) (F : Fin d → Lp ℝ 2 (torusMeasure d)) :
    ∃! u : W1p d 2, ∀ v : W1p d 2,
      (∑ i : Fin d, ∑ j : Fin d,
          ∫ x, A i j x * gradient i u x * gradient j v x ∂(torusMeasure d)) +
        ∫ x, c x * value u x * value v x ∂(torusMeasure d) =
      ∫ x, f x * value v x ∂(torusMeasure d) +
        ∑ i : Fin d, ∫ x, F i x * gradient i v x ∂(torusMeasure d) := by
  sorry

/-- **Energy estimate for weak solutions of coercive divergence-form elliptic equations on `𝕋^d`**
(Evans Section 6.2.2 Theorem 2; `FerreiraGomesTada2021` Proposition 5.2).
Any weak solution `u ∈ W^{1,2}(𝕋^d)` of `-\operatorname{div}(A \nabla u) + c u = f - \operatorname{div} F`
with ellipticity constant `θ > 0` and potential lower bound `c₀ > 0` satisfies the a priori
`H^1(𝕋^d)` energy bound controlled by the `L^2(𝕋^d)` norms of `f` and `F`. -/
theorem weakSolution_divForm_energy_le
    (A : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ) (c : UnitAddTorus (Fin d) → ℝ)
    {θ c₀ : ℝ} (hθ : 0 < θ) (hc₀ : 0 < c₀)
    (hA_bdd : ∀ i j : Fin d, MemLp (A i j) ⊤ (torusMeasure d))
    (hc_bdd : MemLp c ⊤ (torusMeasure d))
    (hA_ell : ∀ (x : UnitAddTorus (Fin d)) (ξ : Fin d → ℝ),
      θ * (∑ i : Fin d, (ξ i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, A i j x * ξ i * ξ j)
    (hc_pos : ∀ x : UnitAddTorus (Fin d), c₀ ≤ c x)
    (f : Lp ℝ 2 (torusMeasure d)) (F : Fin d → Lp ℝ 2 (torusMeasure d))
    (u : W1p d 2)
    (hu : ∀ v : W1p d 2,
      (∑ i : Fin d, ∑ j : Fin d,
          ∫ x, A i j x * gradient i u x * gradient j v x ∂(torusMeasure d)) +
        ∫ x, c x * value u x * value v x ∂(torusMeasure d) =
      ∫ x, f x * value v x ∂(torusMeasure d) +
        ∑ i : Fin d, ∫ x, F i x * gradient i v x ∂(torusMeasure d)) :
    (θ / 2) * (∑ i : Fin d, ‖gradient i u‖ ^ 2) + (c₀ / 2) * ‖value u‖ ^ 2 ≤
      (1 / (2 * c₀)) * ‖f‖ ^ 2 + (1 / (2 * θ)) * ∑ i : Fin d, ‖F i‖ ^ 2 := by
  sorry

/-- **Existence and uniqueness for zero-mean divergence-form Poisson equations on `𝕋^d`**
(Evans Section 6.2.2 Examples, periodic torus counterpart via `TorusPoincare.poincare_gradientLp`).
For `d ≥ 1`, uniformly elliptic bounded measurable coefficients `A_{ij} ∈ L^∞(𝕋^d)`,
`f ∈ L^2(𝕋^d)` with zero mean `∫_{𝕋^d} f = 0`, and `F : Fin d → L^2(𝕋^d)`, there exists a unique
zero-mean weak solution `u ∈ W^{1,2}(𝕋^d)` (`mean u = 0`) of `-\operatorname{div}(A \nabla u) = f - \operatorname{div} F`. -/
theorem existsUnique_weakSolution_zeroMean_divForm
    [NeZero d]
    (A : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ)
    {θ : ℝ} (hθ : 0 < θ)
    (hA_bdd : ∀ i j : Fin d, MemLp (A i j) ⊤ (torusMeasure d))
    (hA_ell : ∀ (x : UnitAddTorus (Fin d)) (ξ : Fin d → ℝ),
      θ * (∑ i : Fin d, (ξ i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, A i j x * ξ i * ξ j)
    (f : Lp ℝ 2 (torusMeasure d)) (hf_mean : ∫ x, f x ∂(torusMeasure d) = 0)
    (F : Fin d → Lp ℝ 2 (torusMeasure d)) :
    ∃! u : W1p d 2,
      mean u = 0 ∧
      ∀ v : W1p d 2,
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x, A i j x * gradient i u x * gradient j v x ∂(torusMeasure d) =
        ∫ x, f x * value v x ∂(torusMeasure d) +
          ∑ i : Fin d, ∫ x, F i x * gradient i v x ∂(torusMeasure d) := by
  sorry

end PDEBase.Elliptic
```

---

## 4. Deliverable Groups (Smallest Useful First)

All groups below belong to **Part II (`PDEBase`), Chapter `Elliptic`** in `book/structure.toml` (`lean/PDEBase/Elliptic/`, `Challenges/PDEBase/Elliptic/`, `vault/PDEBase/Elliptic/`).

### Group 1: `ELLIPTIC-WEAK-EXISTENCE` — Coercive Weak Solutions, Dirichlet's Principle, and Zero-Mean Poisson on $\mathbb{T}^d$
- **Chapter**: `PDEBase/Elliptic` (`lean/PDEBase/Elliptic/WeakExistence.lean`)
- **Results (6 theorems, compiled above)**:
  1. `classical_isWeakSolution_helmholtz` (Brezis Ch. 9 Step A; Evans §6.1.2)
  2. `existsUnique_weakSolution_helmholtz` (Brezis Theorem 9.21 & Proposition 9.24 torus analogue)
  3. `weakSolution_helmholtz_iff_isMinOn_energy` (Dirichlet's principle on $\mathbb{T}^d$, Brezis Theorem 9.21 & Proposition 9.24)
  4. `existsUnique_weakSolution_divForm` (Lax–Milgram for $-\operatorname{div}(A\nabla u) + cu = f - \operatorname{div} F$ on $\mathbb{T}^d$, Brezis §9.5 Example 3 / Evans §6.2 Theorem 3)
  5. `weakSolution_divForm_energy_le` (A priori $H^1(\mathbb{T}^d)$ energy estimate, Evans §6.2 Theorem 2 / `FerreiraGomesTada2021` Proposition 5.2)
  6. `existsUnique_weakSolution_zeroMean_divForm` (Zero-mean Poisson equation $-\operatorname{div}(A\nabla u) = f - \operatorname{div} F$ on $\mathbb{T}^d$, using `TorusPoincare.poincare_gradientLp`)
- **Dependencies**: `AnalysisBase.Sobolev.TorusPoincare`, `AnalysisBase.Monotone.VariationalInequality` (or `Mathlib.Analysis.InnerProductSpace.LaxMilgram`).
- **Porting notes**: Adapt bounded-coefficient $L^2$ pairing and coercivity algebra from `<sibling folders>/DeGiorgi/DeGiorgi/WeakFormulation/CoefficientOperator.lean` (`coeffMulLpL`, `coeffBilinSubmodule_coercive`).

### Group 2: `ELLIPTIC-DRIFT-GARDING` — First-Order Drift, Gårding's Inequality, and Shifted Lax–Milgram on $\mathbb{T}^d$
- **Chapter**: `PDEBase/Elliptic` (`lean/PDEBase/Elliptic/DriftGarding.lean`)
- **Results (4 theorems)**:
  1. `divFormDrift_bounded` (Evans §6.2.2 Theorem 2(i)): Boundedness of the bilinear form $B[u, v] = \int_{\mathbb{T}^d} (A\nabla u \cdot \nabla v + (b \cdot \nabla u) v + c u v)$ on $W^{1,2}(\mathbb{T}^d)$ for $A_{ij}, b_i, c \in L^\infty(\mathbb{T}^d)$.
  2. `divFormDrift_garding_ineq` (Evans §6.2.2 Theorem 2(ii)): Gårding's energy inequality
     $$\frac{\theta}{2} \sum_{i=1}^d \|\partial_i u\|_{L^2(\mathbb{T}^d)}^2 + \frac{\theta}{2} \|u\|_{L^2(\mathbb{T}^d)}^2 \le B[u, u] + \gamma \|u\|_{L^2(\mathbb{T}^d)}^2$$
     for $\gamma \ge \frac{1}{2\theta}\sum_i \|b_i\|_{L^\infty}^2 + \|c\|_{L^\infty} + \frac{\theta}{2}$.
  3. `existsUnique_weakSolution_divFormDrift_shifted` (Evans §6.2.2 Theorem 3): For any $\mu \ge \gamma$, existence and uniqueness of weak solutions $u \in W^{1,2}(\mathbb{T}^d)$ to $L u + \mu u = f - \operatorname{div} F$.
  4. `existsUnique_weakSolution_divFormDrift_incompressible` (Brezis §8.4 Example 2(ii) $d$-dimensional torus analogue): When the drift $b$ satisfies $\int_{\mathbb{T}^d} (b \cdot \nabla v) v \, d\mu_{\mathbb{T}^d} \ge 0$ (e.g., $\operatorname{div} b \le 0$ weakly, or divergence-free drift) and $c(x) \ge c_0 > 0$, $B[u, v]$ is coercive without shift ($\gamma = 0$) and $L u = f - \operatorname{div} F$ has a unique weak solution in $W^{1,2}(\mathbb{T}^d)$.
- **Dependencies**: Group 1 (`ELLIPTIC-WEAK-EXISTENCE`).

### Group 3: `ELLIPTIC-WEAK-MAX-PRINCIPLE` — Stampacchia Truncation Maximum Principle, Comparison, and $L^\infty$ Bounds on $\mathbb{T}^d$
- **Chapter**: `PDEBase/Elliptic` (`lean/PDEBase/Elliptic/MaximumPrinciple.lean`)
- **Results (5 theorems)**:
  1. `weakSubsolution_nonpos_of_nonpos_rhs` (Brezis Proposition 9.29 eq. (79') torus analogue): If $u \in W^{1,2}(\mathbb{T}^d)$ satisfies $\int_{\mathbb{T}^d} (A\nabla u \cdot \nabla v + c u v) \le 0$ for all nonnegative $v \in W^{1,2}(\mathbb{T}^d)$ (`0 ≤ᵐ v.1`), with $c(x) \ge c_0 > 0$, then $u \le 0$ a.e. on $\mathbb{T}^d$ (proved by testing with $v = u_+ = \text{TorusLattice.posPart } u$).
  2. `weakSolution_nonneg_of_nonneg_rhs` (Brezis Corollary 9.28 eq. (72) & Proposition 9.29 eq. (79)): If $f \ge 0$ a.e. on $\mathbb{T}^d$ and $c(x) \ge c_0 > 0$, the weak solution $u \in W^{1,2}(\mathbb{T}^d)$ of $-\operatorname{div}(A\nabla u) + cu = f$ satisfies $u \ge 0$ a.e. on $\mathbb{T}^d$.
  3. `weakSolution_ae_le_sup_div_c0` and `weakSolution_inf_div_c0_le_ae` (Brezis Theorem 9.27 & Proposition 9.30 torus analogue): If $f \in L^2(\mathbb{T}^d)$ satisfies $m_1 \le f(x) \le M_1$ a.e. on $\mathbb{T}^d$ and $c(x) \ge c_0 > 0$, then $m_1 / c_0 \le u(x) \le M_1 / c_0$ a.e. on $\mathbb{T}^d$ (proved by testing against $\text{posPart}(u - \text{const } d\ 2\ (M_1/c_0))$).
  4. `weakSolution_eLpNorm_top_le` (Brezis Corollary 9.28 eq. (75) torus analogue): For $f \in L^\infty(\mathbb{T}^d)$ and $c(x) \ge c_0 > 0$, the weak solution satisfies $\|u\|_{L^\infty(\mathbb{T}^d)} \le c_0^{-1} \|f\|_{L^\infty(\mathbb{T}^d)}$.
  5. `classicalSubsolution_const_of_max_torus` (Brezis Remark 27 / Theorem 9.36 & Evans §6.4 Theorem 1–2 on $\mathbb{T}^d$): Pointwise maximum principle for smooth periodic functions $\varphi : \text{SmoothPeriodic } d$ on $\mathbb{T}^d$: at a global maximum $x_0 \in \mathbb{R}^d$ of $\varphi$, $\partial_i \varphi(x_0) = 0$ and $\sum_{i,j} A_{ij}(x_0) \partial_i \partial_j \varphi(x_0) \le 0$, so $-\sum_{i,j} A_{ij} \partial_i \partial_j \varphi + \sum_i b_i \partial_i \varphi + c \varphi \le f \implies c(x_0)\varphi(x_0) \le f(x_0)$.
- **Dependencies**: Group 1 (`ELLIPTIC-WEAK-EXISTENCE`) and `lean/AnalysisBase/Sobolev/TorusLattice.lean` (`posPart`, `value_posPart`, `gradient_posPart`).

### Group 4: `ELLIPTIC-H2-REGULARITY` — Nirenberg Difference Quotients and $H^2(\mathbb{T}^d)$ / Higher Elliptic Regularity
- **Chapter**: `PDEBase/Elliptic` (`lean/PDEBase/Elliptic/Regularity.lean`)
- **Results (5 theorems)**:
  1. `differenceQuotient_norm_le_gradient` (Brezis Proposition 9.3 / Lemma 9.6 on $\mathbb{T}^d$; Evans §5.8.2 Theorem 3(i)): For any $u \in W^{1,2}(\mathbb{T}^d)$, direction $k \in \text{Fin } d$, and step $h \neq 0$, the torus difference quotient $D_k^h u = h^{-1}(\text{shift } (h e_k)\ u - u) \in W^{1,2}(\mathbb{T}^d)$ satisfies $\|D_k^h (\text{value } u)\|_{L^2(\mathbb{T}^d)} \le \|\text{gradient } k\ u\|_{L^2(\mathbb{T}^d)}$.
  2. `exists_weakGradient_of_uniform_differenceQuotient_bound` (Brezis Proposition 9.3 converse on $\mathbb{T}^d$; Evans §5.8.2 Theorem 3(ii)): If $w \in L^2(\mathbb{T}^d)$ has difference quotients $D_k^h w$ uniformly bounded in $L^2(\mathbb{T}^d)$ as $h \to 0$, then $w$ admits a weak derivative in $L^2(\mathbb{T}^d)$ (via weak compactness `Torus.exists_subseq_weakly_tendsto`).
  3. `weakSolution_helmholtz_mem_H2` (Brezis Theorem 9.25 Case A on $\mathbb{T}^d$; Evans §6.3.1 Theorem 1): If $u \in W^{1,2}(\mathbb{T}^d)$ is the weak solution of $-\Delta u + \mu u = f$ with $\mu > 0$ and $f \in L^2(\mathbb{T}^d)$, then each weak partial derivative $\text{gradient } k\ u$ belongs to $W^{1,2}(\mathbb{T}^d)$ ($\exists w_k : \text{W1p } d\ 2, \text{value } w_k = \text{gradient } k\ u$) and $\sum_{i,k} \|\text{gradient } i\ w_k\|_{L^2(\mathbb{T}^d)}^2 \le \|f\|_{L^2(\mathbb{T}^d)}^2$.
  4. `weakSolution_divForm_mem_H2` (Brezis Chapter 9 Remark 24; Evans §6.3.1 Theorem 1 on $\mathbb{T}^d$): If $u \in W^{1,2}(\mathbb{T}^d)$ is a weak solution of $-\operatorname{div}(A\nabla u) + b\cdot\nabla u + cu = f$ on $\mathbb{T}^d$ with Lipschitz/smooth periodic $A_{ij}$, bounded $b_i, c \in L^\infty(\mathbb{T}^d)$, and $f \in L^2(\mathbb{T}^d)$, then every $\text{gradient } k\ u$ lies in $W^{1,2}(\mathbb{T}^d)$ with $\|w_k\|_{W^{1,2}(\mathbb{T}^d)} \le C (\|f\|_{L^2(\mathbb{T}^d)} + \|u\|_{L^2(\mathbb{T}^d)})$.
  5. `weakSolution_differentiated_eq` (Brezis Lemma 9.7 eq. (53)/(58); Evans §6.3.1 Theorem 2 Step 3): If $f \in W^{1,2}(\mathbb{T}^d)$ and $u \in H^2(\mathbb{T}^d)$ solves $-\Delta u + \mu u = f$, then $w_k = \partial_k u \in W^{1,2}(\mathbb{T}^d)$ is the weak solution of $-\Delta w_k + \mu w_k = \partial_k f$ (enabling immediate induction in $m$ for $H^{m+2}(\mathbb{T}^d)$ regularity).
- **Dependencies**: Group 1 (`ELLIPTIC-WEAK-EXISTENCE`), `Torus.shift`, `Torus.exists_subseq_weakly_tendsto`.

### Group 5: `ELLIPTIC-FREDHOLM` — Compact Resolvent and Fredholm Alternative on $\mathbb{T}^d$
- **Chapter**: `PDEBase/Elliptic` (`lean/PDEBase/Elliptic/Fredholm.lean`)
- **Results (4 theorems)**:
  1. `isCompactOperator_shiftedResolvent` (Brezis Theorem 9.23 Proof; Evans §6.2.3 Theorem 4 Step 3): Composing the inverse $L_\gamma^{-1} : L^2(\mathbb{T}^d) \to W^{1,2}(\mathbb{T}^d)$ of the Gårding-shifted operator $L_\gamma = L + \gamma I$ with the compact Rellich–Kondrachov inclusion `value : W1p d 2 →L[ℝ] Lp ℝ 2 (torusMeasure d)` yields a compact linear operator $K = \gamma \, \text{value} \circ L_\gamma^{-1} : L^2(\mathbb{T}^d) \toL[\mathbb{R}] L^2(\mathbb{T}^d)$.
  2. `fredholm_alternative_divFormDrift` (Brezis Theorem 9.23; Evans §6.2.3 Theorem 4): For a general uniformly elliptic divergence-form operator $L u = -\operatorname{div}(A\nabla u) + b\cdot\nabla u + cu$ on $\mathbb{T}^d$ with $A_{ij}, b_i, c \in L^\infty(\mathbb{T}^d)$:
     - the homogeneous solution space $N = \{u \in W^{1,2}(\mathbb{T}^d) : B[u, v] = 0 \;\forall v\}$ and adjoint homogeneous solution space $N^* = \{w \in W^{1,2}(\mathbb{T}^d) : B[v, w] = 0 \;\forall v\}$ are finite-dimensional with $\dim_{\mathbb{R}} N = \dim_{\mathbb{R}} N^*$, and
     - for $f \in L^2(\mathbb{T}^d)$, a weak solution $u \in W^{1,2}(\mathbb{T}^d)$ of $B[u, v] = \int_{\mathbb{T}^d} f v$ exists if and only if $\int_{\mathbb{T}^d} f \, \text{value } w \, d\mu_{\mathbb{T}^d} = 0$ for all $w \in N^*$.
  3. `existsUnique_of_trivial_kernel_divFormDrift` (Brezis Chapter 9 Remark 23; Evans §6.2.3 Theorem 4(i)$(\alpha)$ & Theorem 6): If the homogeneous problem $B[u, v] = 0$ has only the trivial solution $u = 0$, then for every $f \in L^2(\mathbb{T}^d)$ there exists a unique weak solution $u \in W^{1,2}(\mathbb{T}^d)$ with $\|u\|_{W^{1,2}(\mathbb{T}^d)} \le C \|f\|_{L^2(\mathbb{T}^d)}$.
  4. `poisson_solvable_iff_zeroMean` (Periodic Fredholm corollary for $-\operatorname{div}(A\nabla u) = f$): For $b = 0, c = 0$, $N = N^* = \mathbb{R} \cdot \text{const } d\ 2\ 1$, so $-\operatorname{div}(A\nabla u) = f$ has a weak solution in $W^{1,2}(\mathbb{T}^d)$ if and only if $\int_{\mathbb{T}^d} f \, d\mu_{\mathbb{T}^d} = 0$.
- **Dependencies**: Group 2 (`ELLIPTIC-DRIFT-GARDING`), Rellich–Kondrachov compactness on $\mathbb{T}^d$ (ported from `WeakStrongMFG/Quadratic/Rellich.lean`), and Mathlib's `IsCompactOperator.bijective_AddSubgroupHom_of_injective` / `IsCompactOperator.hasEigenvalue_or_mem_resolventSet` (`Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean`).

### Group 6: `ELLIPTIC-SPECTRAL` — Spectral Decomposition of Symmetric Elliptic Operators on $L^2(\mathbb{T}^d)$
- **Chapter**: `PDEBase/Elliptic` (`lean/PDEBase/Elliptic/Spectral.lean`)
- **Results (3 theorems)**:
  1. `isSymmetric_resolvent_of_symm_coeff` (Brezis Theorem 9.31 Proof; Evans §6.5.1 Theorem 1 Step 2): When $A_{ij} = A_{ji}$ and $b = 0, c \ge c_0 > 0$, the compact resolvent $S : L^2(\mathbb{T}^d) \toL[\mathbb{R}] L^2(\mathbb{T}^d)$ is symmetric (`ContinuousLinearMap.IsSymmetric`) and positive.
  2. `orthogonalComplement_iSup_eigenspaces_eq_bot_divForm` (Brezis Theorem 9.31 & Remark 30; Evans §6.5.1 Theorem 1): The eigenspaces of $L u = -\operatorname{div}(A\nabla u) + cu$ are finite-dimensional, mutually orthogonal in $L^2(\mathbb{T}^d)$, and their Hilbert direct sum is dense in $L^2(\mathbb{T}^d)$ (via Mathlib's `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`).
  3. `principal_eigenvalue_rayleigh_zeroMean` (Evans §6.5.1 Theorem 2 torus analogue): On the zero-mean subspace of $W^{1,2}(\mathbb{T}^d)$, the first positive eigenvalue $\lambda_1 > 0$ of $-\operatorname{div}(A\nabla u) = \lambda u$ equals the Rayleigh infimum $\inf \{\int_{\mathbb{T}^d} A\nabla u \cdot \nabla u : u \in W^{1,2}(\mathbb{T}^d), \; \text{mean } u = 0, \; \|u\|_{L^2(\mathbb{T}^d)} = 1\}$.
- **Dependencies**: Group 5 (`ELLIPTIC-FREDHOLM`) and `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`.

---

## 5. Source Imprecisions and Adaptation Notes for the Owner

The following points in the reference books and papers were identified during this review and are recorded neutrally for the owner:

1. **Missing OCR text layer on PDF page 363 (printed page 349) of `Evans2010.pdf`**:
   - In `literature/books/foundations/Evans2010.pdf`, PDF page 362 is printed page 348 (containing the beginning of the proof of Hopf's Lemma in §6.4.2) and PDF page 364 is printed page 350 (containing the middle of the statement of Theorem 3, Strong Maximum Principle). PDF page 363 (printed page 349, which holds the end of the proof of Hopf's Lemma and the header of Theorem 3) has an empty OCR text layer (`pdftotext` outputs 0 bytes), so text searches skip Theorem 3 of §6.4.2 unless the page image is inspected directly.
2. **Boundary assumptions vs. periodic torus $\mathbb{T}^d$ in Brezis Chapter 9 and Evans Chapter 6**:
   - Both Brezis (`brezisFunctionalAnalysisSobolev2010`, §§9.5–9.8) and Evans (`evansPartialDifferentialEquations2010`, §§6.1–6.5) formulate their primary theorems for open subsets $\Omega \subset \mathbb{R}^d$ with homogeneous Dirichlet boundary conditions $u \in H_0^1(\Omega)$ (where Poincaré's inequality holds on all of $H_0^1(\Omega)$), and Brezis treats homogeneous Neumann boundary conditions $u \in H^1(\Omega)$ only for $-\Delta u + u = f$ (Proposition 9.24, Theorem 9.26, Proposition 9.30).
   - On the compact manifold without boundary $\mathbb{T}^d$, the natural function space is the full periodic Sobolev space $H^1(\mathbb{T}^d) = \text{W1p } d\ 2$. Two consequences must be kept explicit in every torus statement:
     - **Coercivity of $-\operatorname{div}(A\nabla u) + cu$**: Unlike $H_0^1(\Omega)$ where $c \ge 0$ suffices for coercivity via Poincaré's inequality (Brezis §9.5 Example 3, p. 294; Evans §6.2.2 Examples, p. 320), on $H^1(\mathbb{T}^d)$ constant functions are in the kernel of $\nabla$, so coercivity on the full space $H^1(\mathbb{T}^d)$ requires $c(x) \ge c_0 > 0$ (or working on the zero-mean subspace $\{u \in H^1(\mathbb{T}^d) : \text{mean } u = 0\}$ with the compatibility condition $\int_{\mathbb{T}^d} f = 0$ via `TorusPoincare.poincare_gradientLp`).
     - **$H^2(\mathbb{T}^d)$ regularity needs no cutoff functions or boundary charts**: In Brezis Theorem 9.25 (Cases B and C, pp. 301–306) and Evans §6.3.1 Theorem 1 / §6.3.2 Theorem 4 (pp. 328–340), the difference-quotient test function must be localized as $v = -D_k^{-h}(\zeta^2 D_k^h u)$ with a cutoff $\zeta \in C_c^\infty(U)$ and boundary straightening $\Phi$. On $\mathbb{T}^d$, translation `Torus.shift` is a global measure-preserving isometry on $W^{1,2}(\mathbb{T}^d)$, so the global test function $v = -D_k^{-h}(D_k^h u) \in W^{1,2}(\mathbb{T}^d)$ (Brezis Theorem 9.25 Case A, p. 300; Evans §6.6 Problem 9, p. 366) works directly on all of $\mathbb{T}^d$ with $\zeta \equiv 1$.
3. **Weak maximum principle with first-order drift $b \cdot \nabla u$ (Brezis Proposition 9.29 vs. proof)**:
   - In Brezis Proposition 9.29 (p. 309), the statement includes first-order drift coefficients $a_i \in L^\infty(\Omega)$, $-\sum_{i,j} \partial_j(a_{ij}\partial_i u) + \sum_i a_i \partial_i u + a_0 u = f$ with $a_0 \ge 0$, but the proof on p. 310 explicitly says: *"We prove this result in the case $a_i \equiv 0$, $1 \le i \le N$; the general case is more delicate (see D. Gilbarg–N. Trudinger [1], Theorem 8.1)."*
   - Indeed, in the Stampacchia truncation test $v = G(u - K)$, the drift term $\int (b \cdot \nabla u) G(u - K)$ does not have a definite sign unless $b = 0$ or $\operatorname{div} b \le 0$ (or $u \in C^2$ where $\nabla u(x_0) = 0$ at an extremum). Therefore, in Group 3 we separate the weak Stampacchia maximum principle on $W^{1,2}(\mathbb{T}^d)$ (stated for $b = 0$, or $\operatorname{div} b \le 0$) from the classical pointwise maximum principle on $\text{SmoothPeriodic } d$ (which allows arbitrary continuous drift $b$).
4. **Adjoint subspace $F \subset L^2$ in Brezis Theorem 9.23 vs. $N^* \subset H_0^1$ in Evans §6.2 Theorem 4**:
   - Brezis Theorem 9.23 (p. 295) states the Fredholm solvability condition as $\exists F \subset L^2(\Omega)$ of dimension $d = \dim \ker L$ such that $\int_\Omega f v = 0 \;\forall v \in F$, without identifying $F$ as the weak kernel of the formal adjoint bilinear form $B^*(v, u) = B(u, v)$ (because Brezis applies the abstract Fredholm alternative to $I - \lambda T$ on $L^2(\Omega)$, whose adjoint $(I - \lambda T^*)v = 0$ in $L^2$ satisfies $v = \lambda T^* v \in H_0^1(\Omega)$). Evans §6.2.3 Theorem 4(ii)–(iii) (p. 321) explicitly identifies $F$ with the adjoint kernel $N^* = \{w \in H^1 : B[u, w] = 0 \;\forall u\}$. Group 5 uses Evans's explicit identification $N^* \subset W^{1,2}(\mathbb{T}^d)$, which immediately yields Brezis's statement as a corollary and directly gives the stationary Fokker–Planck kernel when $L^*$ is the Fokker–Planck operator.
5. **Dual-space pairing vs. concrete $L^2$ / $H^{-1}$ sources in `FerreiraGomesTada2021`**:
   - In `FerreiraGomesTada2021` (`FGT_Jan2020.tex` line 1340), the right-hand side of the weak equation is written as $\langle f_1, v_2 \rangle$ where $f_1 \in L^2(\Omega_T)$ (line 1337). Stating the weak equations in Groups 1–5 with concrete $L^2(\mathbb{T}^d)$ and divergence-form $H^{-1}(\mathbb{T}^d)$ sources $f \in L^2(\mathbb{T}^d)$ and $F : \text{Fin } d \to L^2(\mathbb{T}^d)$ (following Evans §5.9.1 Theorem 1 and §6.1.2 eq. (10)) avoids abstract dual-space coercions in public theorem statements while covering both $L^2$ right-hand sides ($F = 0$) and Fokker–Planck drift divergences $-\operatorname{div}(m b)$ ($F_i = m b_i \in L^2(\mathbb{T}^d)$).
