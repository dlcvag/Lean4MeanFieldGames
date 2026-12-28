# Plan for Bounded Lipschitz and $C^1$ Domains: Gauss–Green, Traces, Extension, and Compactness (`LIPSCHITZ-DOMAIN-PLAN`)

This document plans the nonperiodic Euclidean domain infrastructure on bounded Lipschitz, $C^1$, and $C^2$-collar domains in $\mathbb{R}^{n+1}$ needed by Lean4MFG — primarily for Gomes–Ricciardi (2026) (`literature/papers/GomesRicciardi2026/final_version.tex`, analyzed in `paper_registry/analysis/GomesRicciardi2026-graph.md`) and for the foundational textbook coverage of Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`, §§5.4, 5.5, 5.7, Appendices C.1–C.2) and Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. (`evansgariepy`, §§4.2–4.4, 4.6, 5.2–5.4, 5.8).

---

## 1. What the Papers and Foundational Books Need, and How Related Plans Separate Work

### 1.1 Requirements in Gomes–Ricciardi (`final_version.tex` and `GomesRicciardi2026-graph.md`)

Gomes–Ricciardi proves two main theorems: Theorem `thm:main` (line 420, smooth bounded convex $C^2$ domain $\Omega \subset \mathbb{R}^N$ under Assumption `hp2` Item `item5`, line 698) and Theorem `thm:mainalt` (line 2410, rectangular domain $\Omega = \prod_{i=1}^N (a_i, b_i)$ under Assumption `hprect` Item `item10`, line 2342). Everything outside the boundary-reflection step is formulated on a general bounded Lipschitz domain $\Omega \subset \mathbb{R}^N$ with space-time cylinder $Q_T = (0,T) \times \Omega$:

1. **Bounded Lipschitz domain, surface measure, and outward normal (`standing:domain`, `gap:data-spaces`):**
   - `final_version.tex` lines 376–379, 535–543 (`standing:domain`, `gap:data-spaces`): $\Omega \subset \mathbb{R}^N$ is a bounded open domain with Lipschitz boundary $\partial\Omega$, outward unit normal $\nu$, surface measure $dS = d\mathcal{H}^{N-1}\llcorner\partial\Omega$, and lateral boundary $(0,T) \times \partial\Omega$ with product measure $dt \otimes d\mathcal{H}^{N-1}\llcorner\partial\Omega$.
   - Finite boundary measure $\mathcal{H}^{N-1}(\partial\Omega) < \infty$ is used in the mass-balance bound (`stimamL1`, line 909), finite-action $L^q / L^\beta$ coercivity (`prop_regM`, line 934), and the boundary $L^1$ estimate (`boundary`, lines 1880–1900).
2. **Classical Gauss–Green, subcylinder integration by parts, and normal traces (`eq:fp`, `either`, `pro33`, `generalformula`, `gap:normal-trace`):**
   - `final_version.tex` lines 481–492 (`eq:fp`, `either`), 819–832 (`u:classical-weak`), 866–888 (`pro_1promfg`), 906–910 (`stimamL1`, `u:mass-balance`), 974–1006 (`pro33`, `defmt`, `generalformula`), 1083–1090 (`remark35`): integration by parts on $\Omega$ and on subcylinders $Q_t = (0,t) \times \Omega$ and $(t,T) \times \Omega$ with lateral boundary term $\int_0^t \int_{\partial\Omega} \phi (w \cdot \nu)\,dS\,ds$, plus normal traces for divergence-free fields (`gap:normal-trace`, lines 980–995).
3. **Sobolev trace theorem and Bochner-in-time lateral trace continuity (`gap:sobolev-trace`, `eq:convJ`, `u:lateral-weak`, `boundary`):**
   - `final_version.tex` lines 1776–1783 (`eq:convJ`): strong $L^1((0,T) \times \partial\Omega)$ convergence of lateral traces from strong $L^1(0,T; W^{1,1}(\Omega))$ recovery convergence.
   - `final_version.tex` lines 1880–1900 (`boundary`): $L^1$ boundary control on $\partial\Omega$ and $(0,T) \times \partial\Omega$.
   - `final_version.tex` lines 1979–1993 (`u:lateral-weak`, `gap:sobolev-trace`, `gap:bochner-sobolev`): boundedness and weak continuity of the $j$-weighted lateral functional $v \mapsto \int_0^T \int_{\partial\Omega} j v\,dS\,dt$ on $L^s(0,T; W^{1,s}(\Omega))$.
4. **BV trace theorem, Green formula, and extension/gluing across $\partial\Omega$ (`gap:BV-trace`, `gap:BV-reflection`):**
   - `final_version.tex` lines 780–818 (`defmfg`), 1310–1313 (`eq:distribution`), 1773–1779 (`liminf`), 1974–1977 (`limsup`), 2028–2036 (`cor:strong_grad`, `u:terminal-trace`): BV traces on time faces and lateral boundary, and distributional integration by parts against $C^1(\bar Q_T)$ tests.
   - `final_version.tex` lines 1393–1458 (`eq:vbar`, `eq:distrib`, `eq:L1234`, `est_L1`, `est_L2`) and 2387–2388 (`lem:regularization2`, `gap:BV-reflection`): gluing a BV/Sobolev function $v$ inside $\Omega$ with its reflected extension outside $\Omega$ across $\partial\Omega$ with matching boundary traces (`T v^+ = T v^-` on $\partial\Omega$, so no interface jump measure appears on $\partial\Omega$ by Evans–Gariepy Theorem 5.8).
5. **$C^2$ tubular neighborhood, signed distance, and normal reflection in Theorem `thm:duality` (`def:tubular`, `tubular`, `projection`, `u:signed-distance`, `u:smooth-extension`, `u:curvature`, `gap:tubular`):**
   - `final_version.tex` lines 666–691 (`def:tubular`, `tubular`, `projection`), 1352–1414 (`lem:regularization`, `extH`, `u:smooth-extension`), 1465–1536 (`eq:last`–`est_L2`, `u:curvature`): on a bounded convex $C^2$ domain $\Omega$, the signed distance $d_\Omega$ is $C^2$ in a two-sided tubular collar $\Omega_{-\delta,\delta}$, the nearest-point projection $p(x) = x - d_\Omega(x)\nabla d_\Omega(x)$ and normal reflection $R(x) = x - 2 d_\Omega(x)\nabla d_\Omega(x)$ are $C^1$ involutions in the collar, and convexity of $\Omega$ makes $D^2 d_\Omega \le 0$ so reflection contracts tangential gradients (`u:curvature`, lines 1511–1526).
6. **BV compactness and Rellich–Kondrachov compactness on bounded Lipschitz domains (`gap:BV-compactness`, `gap:Simon`):**
   - `final_version.tex` lines 1935–1942 (`u:compact-limit`, `gap:BV-compactness`): $BV(Q_T) \Subset L^1(Q_T)$ compactness on the bounded Lipschitz cylinder $Q_T = (0,T) \times \Omega$.
   - `final_version.tex` lines 2250–2260 (`u:localized-compactness`, `gap:Simon`): spatial Rellich–Kondrachov compact embedding $W^{1,r}(\Omega) \Subset L^{q'}(\Omega)$ combined with time-derivative bounds (Simon's theorem) for localized energy uniqueness (`lem81`, `uniq_var3`).

---

### 1.2 Foundational Book Targets and Numbering

1. **Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`, `literature/books/foundations/Evans2010.pdf`):**
   - **Appendix C.1 (printed pp. 710–711, PDF pp. 719–720):** Definition of $C^k$ boundary $\partial U$ via local graphs $U \cap B(x^0, r) = \{x \in B(x^0, r) \mid x_n > \gamma(x_1, \dots, x_{n-1})\}$ (after relabeling and reorienting axes), outward unit normal $\nu = (\nu^1, \dots, \nu^n)$, normal derivative $\frac{\partial u}{\partial\nu} = \nu \cdot Du$, and boundary-straightening diffeomorphisms $\Phi(x) = (x', x_n - \gamma(x'))$, $\Psi(y) = (y', y_n + \gamma(y'))$ with $\det D\Phi = \det D\Psi = 1$.
   - **Appendix C.2 (printed pp. 711–712, PDF pp. 720–721):**
     - **Theorem 1 (Gauss–Green Theorem, pp. 711–712):** On a bounded open $U \subset \mathbb{R}^n$ with $C^1$ boundary, (i) $\int_U u_{x_i}\,dx = \int_{\partial U} u \nu^i\,dS$ for $u \in C^1(\bar U)$, and (ii) $\int_U \operatorname{div} \mathbf{u}\,dx = \int_{\partial U} \mathbf{u}\cdot\nu\,dS$ for $\mathbf{u} \in C^1(\bar U; \mathbb{R}^n)$.
     - **Theorem 2 (Integration by parts formula, p. 712):** $\int_U u_{x_i} v\,dx = -\int_U u v_{x_i}\,dx + \int_{\partial U} u v \nu^i\,dS$.
     - **Theorem 3 (Green's formulas, p. 712):** (i) $\int_U \Delta u\,dx = \int_{\partial U} \frac{\partial u}{\partial\nu}\,dS$, (ii) $\int_U Dv \cdot Du\,dx = -\int_U u \Delta v\,dx + \int_{\partial U} \frac{\partial v}{\partial\nu} u\,dS$, (iii) $\int_U (u \Delta v - v \Delta u)\,dx = \int_{\partial U} (u \frac{\partial v}{\partial\nu} - v \frac{\partial u}{\partial\nu})\,dS$.
   - **Section 5.4, Theorem 1 (Extension Theorem, printed pp. 268–271, PDF pp. 283–286):** For bounded open $U \subset \mathbb{R}^n$ with $C^1$ boundary, $U \Subset V$, and $1 \le p \le \infty$, there exists a bounded linear extension operator $E : W^{1,p}(U) \to W^{1,p}(\mathbb{R}^n)$ with $Eu = u$ a.e. in $U$, $\operatorname{spt}(Eu) \subset V$, and $\|Eu\|_{W^{1,p}(\mathbb{R}^n)} \le C \|u\|_{W^{1,p}(U)}$.
   - **Section 5.5, Theorems 1–2 (Traces, printed pp. 272–275, PDF pp. 287–290):**
     - **Theorem 1 (Trace Theorem, p. 272):** Bounded linear operator $T : W^{1,p}(U) \to L^p(\partial U)$ ($1 \le p < \infty$) with $Tu = u|_{\partial U}$ for $u \in W^{1,p}(U) \cap C(\bar U)$ and $\|Tu\|_{L^p(\partial U)} \le C \|u\|_{W^{1,p}(U)}$.
     - **Theorem 2 (Trace-zero functions in $W^{1,p}$, p. 273):** $u \in W^{1,p}_0(U) \iff Tu = 0$ on $\partial U$.
   - **Section 5.7, Theorem 1 (Rellich–Kondrachov Compactness Theorem, printed pp. 286–289, PDF pp. 301–304):** For bounded open $U \subset \mathbb{R}^n$ with $C^1$ boundary and $1 \le p < n$, $W^{1,p}(U) \Subset L^q(U)$ for each $1 \le q < p^* = \frac{np}{n-p}$.

2. **Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. (`evansgariepy`, `literature/books/foundations/EvansGariepy2015.pdf`, printed page = PDF page minus 16):**
   - **Section 4.2, Theorem 4.3 (Global approximation by smooth functions, printed pp. 151–152, PDF pp. 167–168):** On a bounded open $U$ with Lipschitz boundary, $W^{1,p}(U) \cap C^\infty(\bar U)$ is dense in $W^{1,p}(U)$ ($1 \le p < \infty$).
   - **Section 4.3, Theorem 4.6 (Traces of Sobolev functions on Lipschitz domains, printed pp. 157–158, PDF pp. 173–174):** Bounded linear trace $T : W^{1,p}(U) \to L^p(\partial U; \mathcal{H}^{n-1})$ ($1 \le p < \infty$) on bounded Lipschitz domains, with weak integration by parts $\int_U f \operatorname{div}\varphi\,dx = -\int_U Df \cdot \varphi\,dx + \int_{\partial U} (\varphi \cdot \nu) Tf\,d\mathcal{H}^{n-1}$.
   - **Section 4.4, Theorem 4.7 (Extending Sobolev functions on Lipschitz domains, printed pp. 158–162, PDF pp. 174–178):** Bounded linear extension $E : W^{1,p}(U) \to W^{1,p}(\mathbb{R}^n)$ ($1 \le p < \infty$) via Lipschitz graph reflection $f^-(y) = f(y', 2\gamma(y') - y_n)$ and zero trace jump $T(f^+) = T(f^-)$ across $\partial U$.
   - **Section 4.6, Theorem 4.11 (Rellich–Kondrachov on Lipschitz domains, printed p. 169, PDF p. 185) and Section 5.2.3, Theorem 5.5 (Compactness for BV functions, printed p. 203, PDF p. 219):** $W^{1,p}(U) \Subset L^q(U)$ ($1 \le q < p^*$) and $BV(U) \Subset L^1(U)$ on bounded Lipschitz domains.
   - **Section 5.3, Theorems 5.6–5.7 (Traces of BV functions and local integral averages, printed pp. 204–210, PDF pp. 220–226):** Bounded linear trace $T : BV(U) \to L^1(\partial U; \mathcal{H}^{n-1})$ satisfying the BV Gauss–Green identity $\int_U f \operatorname{div}\varphi\,dx = -\int_U \varphi \cdot d[Df] + \int_{\partial U} (\varphi \cdot \nu) Tf\,d\mathcal{H}^{n-1}$ for all $\varphi \in C^1(\mathbb{R}^n; \mathbb{R}^n)$ (Theorem 5.6), and $\lim_{r \to 0} \fint_{B(x,r) \cap U} |f(y) - Tf(x)|\,dy = 0$ for $\mathcal{H}^{n-1}$-a.e. $x \in \partial U$ (Theorem 5.7).
   - **Section 5.4, Theorem 5.8 (Extensions/gluing of BV functions across $\partial U$, printed pp. 210–211, PDF pp. 226–227):** For $f_1 \in BV(U)$ and $f_2 \in BV(\mathbb{R}^n \setminus \bar U)$ on a bounded Lipschitz domain $U$, the glued function $\bar f$ lies in $BV(\mathbb{R}^n)$ with $[D\bar f]\llcorner\partial U = (Tf_1 - Tf_2)\nu\,\mathcal{H}^{n-1}\llcorner\partial U$ and $\|D\bar f\|(\mathbb{R}^n) = \|Df_1\|(U) + \|Df_2\|(\mathbb{R}^n \setminus \bar U) + \int_{\partial U} |Tf_1 - Tf_2|\,d\mathcal{H}^{n-1}$.
   - **Section 5.8, Theorem 5.16 (Gauss–Green Theorem for sets of locally finite perimeter and Lipschitz domains, printed pp. 235–236, PDF pp. 251–252):** $\int_E \operatorname{div}\varphi\,dx = \int_{\partial^* E} \varphi \cdot \nu_E\,d\mathcal{H}^{n-1}$, specializing on open Lipschitz domains $U$ to $\partial U$ with $\mathcal{H}^{n-1}(\partial U \setminus \partial^* U) = 0$.

---

### 1.3 Separation of Scope and Supply Table Across Related Plans and Box Batches

| Plan or Batch | What It Owns | What It Supplies to `LIPSCHITZ-DOMAIN-PLAN` | What `LIPSCHITZ-DOMAIN-PLAN` Supplies to It |
|---|---|---|---|
| **`GR-DOMAIN-PLAN`** (`docs/GR_DOMAIN_PLAN.md`) | Box/rectangular domains (`BoxIntegral.Box`), explicit face measures `boxFaceMeasure`, `boxSurfaceMeasure`, `boxLateralMeasure`, `boxNormal`, and $3^d$-cell coordinate reflections (`boxFold`, `lem:regularization2`). | Concrete rectangular model for Theorem `thm:mainalt`; proof that every open box satisfies `LipschitzBoundary` (`isOpen_isBounded_convex_lipschitzBoundary_boxOpen`). | General Lipschitz domain predicate `LipschitzBoundary`, Hausdorff surface measure identification `boxSurfaceMeasure = (μH[n]).restrict (frontier (boxOpen I))`, and general Lipschitz Rellich/BV compactness (`GR-BOX-GEOMETRY`). |
| **`BOX-INTEGRATION-BY-PARTS`** (`lean/AnalysisBase/Domains/BoxIntegrationByParts.lean`) | Evans §C.2 Theorems 1–2 on closed boxes `Set.Icc a b` (`Box-Gauss-Green`, `Box-Integration-By-Parts`, `Box-Integration-By-Parts-Zero-Boundary`) proved from Mathlib's `integral_divergence_of_hasFDerivAt_off_countable`. | Base flat-box / half-space divergence and integration-by-parts engine after boundary straightening (`boundaryShear`) and cutoff localization. | Global Gauss–Green and Green's formulas on curved Lipschitz and $C^1$ domains (`c1_gauss_green_on_lipschitzBoundary`, Group 1 & Group 2). |
| **`BOX-TRACE`** (`lean/AnalysisBase/Sobolev/BoxTrace.lean`) | Brezis Thm 8.8(5) and Evans §5.5 Thm 1 Step 1 on boxes (`Interval-C1-Endpoint-Bound`, `Box-C1-Face-Trace-Inequality`, `Box-C1-Slice-Holder`). | The flat-face $C^1$ trace inequality $\int_{\{x_n = 0\}} |u|^p\,dx' \le C \int_{B^+} (|u|^p + |Du|^p)\,dx$ used in Step 1 of Evans §5.5 Theorem 1. | Pullback through Lipschitz/ $C^1$ charts, surface-area Jacobian bounds, and partition-of-unity assembly (`c1_trace_inequality_on_lipschitzBoundary` in Group 1; `sobolev_trace_lipschitz` and `mem_w1p0_iff_trace_eq_zero` in Group 3). |
| **`BOX-REFLECTION`** (`lean/AnalysisBase/Sobolev/BoxReflection.lean`) | Brezis Lemma 9.2 and Evans §5.4 Thm 1 Step 1 on boxes (`Box-Even-Reflection`, `Box-Odd-Reflection-C1`, `Box-Higher-Order-Reflection-C1`). | Flat half-space reflection across $\{x_n = a_n\}$ preserving weak derivatives and $W^{1,p}$ norms. | Conjugation by `boundaryShear` (`chartOp = shear ∘ evenReflection ∘ shear⁻¹`) and `BoundaryPartition` patching to yield global $W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ extension (Group 2). |
| **`SOBOLEV-PORT-PLAN`** (`AnalysisBase/Sobolev`) | Bundled Euclidean Sobolev spaces $W^{1,p}(\Omega)$, $W^{1,p}_0(\Omega)$, weak-gradient graph completeness, reflexivity, chain rules, and whole-space Gagliardo–Nirenberg–Sobolev / Morrey / Rellich from Brezis Ch. 9 and siblings (`EllipticPDE`, `TauCeti`, `DeGiorgi`). | The ambient weak-derivative relation `HasWeakGradOn` and bundled spaces `W1p Ω` / `W1p0 Ω`, plus compactly-supported whole-space embeddings. | Bounded linear extension $E : W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ (which transfers whole-space Gagliardo–Nirenberg, Morrey, and Rellich to bounded Lipschitz/$C^1$ domains) and the boundary trace operator $T : W^{1,p}(\Omega) \to L^p(\partial\Omega; \mathcal{H}^{d-1})$ with $\ker T = W^{1,p}_0(\Omega)$. |
| **`GMT-PLAN`** (`AnalysisBase/GeometricMeasure`) | Hausdorff measure $\mathcal{H}^s$ properties, Rademacher's theorem (`lineDeriv` a.e. differentiability of Lipschitz functions), Lipschitz area formula (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`), and coarea formula from Evans–Gariepy Chs. 2–3. | Area formula for the Lipschitz graph parameterization $y' \mapsto (y', \gamma(y'))$ with surface area element $\sqrt{1 + |\nabla\gamma(y')|^2} \in [1, \sqrt{1+L^2}]$, and Rademacher a.e. differentiability of $\gamma$ yielding the outward normal $\nu(y', \gamma(y')) = \frac{(\nabla\gamma(y'), -1)}{\sqrt{1 + |\nabla\gamma(y')|^2}}$. | Chartwise reduction of boundary surface integrals $\int_{\partial\Omega} f\,d\mathcal{H}^{n}$ to $\mathbb{R}^n$ graph integrals, plus Gauss–Green, BV traces, and BV gluing on bounded Lipschitz domains (Groups 1, 4, 5). |

---

## 2. What Mathlib, `lean/`, and the Read-Only Siblings Already Have

### 2.1 Mathlib (`.lake/packages/mathlib`)

1. **Hausdorff measure (`Mathlib/MeasureTheory/Measure/Hausdorff.lean`):**
   - `MeasureTheory.Measure.hausdorffMeasure (d : ℝ) : Measure X` (notation `μH[d]`, line 536).
   - Lipschitz and isometric invariance/bounds:
     - `MeasureTheory.Measure.hausdorffMeasure_image_le` (line 734 for `LipschitzOnWith K f s`, line 746 for `LipschitzWith K f`: `μH[d] (f '' s) ≤ K ^ d * μH[d] s`).
     - `MeasureTheory.Measure.le_hausdorffMeasure_image` (line 808 for `AntilipschitzWith K f`).
     - `MeasureTheory.Measure.hausdorffMeasure_image` (line 825 for `Isometry f`, line 846 for `X ≃ᵢ Y`).
   - Top-dimension agreement with Lebesgue volume (`Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean` & `Hausdorff.lean`): on finite-dimensional Euclidean spaces, `μH[finrank ℝ E] = volume`.
2. **Change of variables / Jacobian area formula in equal dimension (`Mathlib/MeasureTheory/Function/Jacobian.lean`):**
   - `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` (line 1183) and `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` (line 1213): for $f$ differentiable on $s$ and injective, $\int_{f '' s} g\,d\mu = \int_s |(f'(x)).\det| \cdot g(f(x))\,d\mu$.
   - `MeasureTheory.restrict_map_withDensity_abs_det_fderiv_eq_addHaar` (line 1151).
3. **Divergence theorem on boxes (`Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean`):**
   - `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` (line 267), `integral_divergence_of_hasFDerivAt_off_countable'` (line 297), `integral_divergence_of_hasFDerivAt_off_countable_of_equiv` (line 314), and 1D FTC `integral_eq_of_hasDerivAt_off_countable_of_le` (line 374).

### 2.2 Project `lean/` (`Lean4MFG`)
- `lean/AnalysisBase/Domains/TorusModel.lean`: `UnitCube d`, `PeriodicOnUnitCube d`, `partialDeriv`, `toLp_cell_measurePreserving`.
- `lean/AnalysisBase/Sobolev/Cylinder.lean`, `CylinderRepresentative.lean`, `CylinderTraceTheorem.lean`: time-interval traces (`sliceTrace`), `sobolev_time_green`, and $C^1$ Sobolev inequalities on balls and intervals (`SobolevInequalitiesC1.lean`).
- `docs/BV_PLAN.md` (lines 452–459): sketches `BVPlan.LipschitzBoundary` via local orthogonal graph charts with Lipschitz functions.

### 2.3 Read-Only External Siblings (`~/WorkLocal/lean4mfg/external/`)

1. **`EllipticPDE-0ccb4cf` (`lean/EllipticPdes/Extension/` and `lean/EllipticPdes/Embedding/`):**
   - **Complete $C^1$ boundary chart, shear, reflection, partition of unity, and $W^{1,2}$ extension library (`lean/EllipticPdes/Extension/`):**
     - `C1Boundary.lean`: `tangential`, `IndepCoord`, `cylinderBump`, `truncatedGraph`, `exists_bound_partialD_truncatedGraph`, `exists_bounded_graph`, `C1Chart`, `C1Chart.region`, `C1Chart.Fits`, `HasC1Boundary`, `hasC1Boundary_aboveGraph`, `hasC1Boundary_halfSpace`, `isCompact_frontier`, `exists_finite_chart_cover`.
     - `BallChart.lean`: `ballGraph`, `ballChart`, `hasC1Boundary_ball` (proves the unit ball has a $C^1$ boundary).
     - `Shear.lean` & `ShearWeakGrad.lean`: `shear j γ (y) = y + γ y • e_j`, `shearHomeomorph`, `det_shearDeriv`, `measurePreserving_shear`, `partialD_comp_shear`, `hasWeakGradOn_comp_shear`.
     - `Reflect.lean` & `EvenReflection.lean`: `reflectLI`, `measurePreserving_reflectLI`, `hasWeakGradOn_comp_reflect`, `evenExt`, `evenExtGrad`, `hasWeakGradOn_evenExt`.
     - `BoundaryChart.lean` & `LocalExtension.lean`: `aboveGraph`, `shearOp`, `evenOp`, `chartOp`, `chartExt`, `hasWeakGradOn_chartExt`, `eLpNorm_chartExt_le`, `localOp`, `exists_localExtension`.
     - `PartitionOfUnity.lean`, `Patch.lean`, `Operator.lean`, `GraphOperator.lean`: `exists_smooth_partition`, `BoundaryPartition`, `nonempty_boundaryPartition`, `cutOp`, `extOp`, `exists_extension`, `exists_extension_subset` (Evans §5.4 Theorem 1 for general $1 \le p < \infty$ on `SobolevPair`), `exists_extW12` (bounded linear $W^{1,2}(\Omega) \to W^{1,2}(\mathbb{R}^d)$ extension).
     - `GlobalApproximation.lean`: `exists_smooth_tendsto_of_hasWeakGradOn`, `exists_smooth_tendsto_of_mem_W12` (global $C^\infty(\bar\Omega)$ density in $W^{1,p}(\Omega)$ on bounded $C^1$ domains).
   - **Rellich–Kondrachov and domain Sobolev embeddings (`lean/EllipticPdes/Embedding/`):**
     - `DomainSobolev.lean`: `exists_eLpNorm_sobolevConj_le_domain`, `exists_eLpNorm_sobolevConj_le_domain_of_le`.
     - `DomainHolder.lean`: `exists_holderOnWith_of_extension`, `exists_const_holderOnWith_of_gradClosed_domain`.
     - `RellichLq.lean`: `rellichEmbL`, `rellichEmbL_isCompact`, `rellichEmbL_isCompact_of_lt`.

2. **`TauCeti-e8758b7` (`TauCeti/Analysis/Sobolev/Trace/` and `RellichKondrachov.lean`):**
   - **Complete Lipschitz epigraph flattening, trace, trace-zero kernel, and reflection extension (`TauCeti/Analysis/Sobolev/Trace/`):**
     - `Epigraph/Basic.lean`: `W1p.normalEpigraphEquivL` (isomorphism $W^{1,p}(\{t > \varphi(y)\}) \simeq_L W^{1,p}(\{t > 0\})$ for $K$-Lipschitz $\varphi$, with operator norm $\le 1 + K$), `W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff`, `W1p.normalEpigraphTrace` ($W^{1,p}(\{t > \varphi(y)\}) \to_L L^p(\mathbb{R}^{n-1})$), `W1p.norm_normalEpigraphTrace_le`, `W1p.ker_normalEpigraphTrace` (proves $\ker T = W^{1,p}_0$ above any Lipschitz graph!).
     - `Epigraph/Extension.lean`: `W1p.normalEpigraphExtensionL` (bounded linear extension $W^{1,p}(\{t > \varphi(y)\}) \to_L W^{1,p}(\mathbb{R}^n)$ for $K$-Lipschitz $\varphi$ with norm $\le 2(1+K)^2$), `W1p.restrictL_normalEpigraphExtensionL`.
     - `HalfSpace.lean`, `Hyperplane.lean`, `Extension.lean`, `IntegrationByParts.lean`, `Kernel.lean`, `Continuous.lean`: `W1p.halfSpaceTrace`, `W1p.hyperplaneTrace`, `W1p.extendByReflectionL`, `W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient` (half-space Sobolev integration by parts), `W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero`, `W1p.normalEpigraphTrace_apply_ae_of_continuousOn`.
   - **Rellich–Kondrachov (`TauCeti/Analysis/Sobolev/RellichKondrachov.lean`):**
     - `W1p0.isCompactOperator_valueL` ($W^{1,p}_0(\Omega) \Subset L^p(\Omega)$ on bounded open sets).

3. **`DeGiorgi-4c1b307` (`DeGiorgi/BallExtension/`):**
   - Radial Kelvin/inversion extension on balls (`unitBallExtension`, `smooth_unitBallExtension_W1p_estimate`).

4. **`EllipticRegularityLean-1e29da0` (`PDEFoundation/Geometry/` and `PDEFoundation/Sobolev/Trace/`):**
   - `IsSobolevRegularDomain`, `isSobolevRegularDomain` (for bounded convex domains), `SquareSideTrace` (2D square traces).

---

## 3. Proposed Domain Predicate and Exact Lean 4 Statements for Group 1 (`LIPSCHITZ-C1-CHARTS-AND-FLATTENING`)

**Status, 5 December 2026.** The predicate proposed below is out of date. The library's is `AnalysisBase.Domains.HasLipschitzBoundary` (`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean`): graph charts given by a rigid motion onto `ℝ × ℝⁿ`, first coordinate normal, and its surface measure is `AnalysisBase.Sobolev.boundaryMeasure`. Result 5 below is proved on that predicate as `AnalysisBase.Domains.integral_fderiv_eq_integral_boundaryMeasure`, with the normal `IsOutwardNormal`, and Evans–Gariepy Theorem 4.6(ii) of Group 3 in the stronger form `AnalysisBase.Sobolev.integral_gradient_mul_value_eq`, for `W^{1,p}` and `W^{1,q}` with conjugate exponents. The compiled code in §3.3 is kept as the record of the proposal.

### 3.1 Proposed Unification of the Lipschitz and $C^1$ Boundary Predicates (For Owner Review)

In `EllipticPDE-0ccb4cf/lean/EllipticPdes/Extension/C1Boundary.lean`, `C1Chart d` bundles:
- an orthogonal linear isometry `motion : E d ≃ₗᵢ[ℝ] E d` (representing axis relabeling and rotation),
- a coordinate direction `dir : Fin d`,
- a graph function `graph : E d → ℝ` independent of coordinate `dir` (`IndepCoord dir graph`),
- a radius `radius : ℝ` (`0 < radius`), and
- `c.Fits Ω x`: `c.motion '' Ω ∩ ball (c.motion x) c.radius = aboveGraph c.dir c.graph ∩ ball (c.motion x) c.radius`.

In `docs/BV_PLAN.md` §2.1 (lines 452–459), `LipschitzBoundary` uses the exact same local orthogonal graph geometry with `LipschitzWith L g` in place of `ContDiff ℝ 1 graph`.

We therefore propose to adopt `EllipticPdes.Extension.C1Boundary`'s chart design with a Lipschitz graph (`LipschitzChart d` and `LipschitzBoundary Ω`), and define `HasC1Boundary Ω` as the refinement where each chart's graph is also `ContDiff ℝ 1 c.graph`. By `EllipticPdes.Extension.exists_bounded_graph` (`C1Boundary.lean:306`), any local $C^1$ graph agrees on `ball (c.motion x) c.radius` with a globally Lipschitz $C^1$ graph (`truncatedGraph`), so Evans' `HasC1Boundary` and our `HasC1Boundary` are mathematically equivalent and `HasC1Boundary.lipschitzBoundary` holds immediately.

For the boundary surface measure on $\partial\Omega = \operatorname{frontier} \Omega$ ($\Omega \subset \mathbb{R}^{n+1}$), **no new measure definition is needed**: we use Mathlib's native Hausdorff measure restricted to the topological frontier,
$$\sigma_{\partial\Omega} := (\mu_H[n]).\operatorname{restrict}(\operatorname{frontier} \Omega).$$

### 3.2 Group 1 Mathematical Statements (`AnalysisBase/Domains`)

1. **`HasC1Boundary.lipschitzBoundary` (`C1-Boundary-Implies-Lipschitz`):**
   Every domain $\Omega \subset \mathbb{R}^d$ satisfying `HasC1Boundary Ω` satisfies `LipschitzBoundary Ω`.
2. **`exists_finite_lipschitzChart_cover` (`Lipschitz-Boundary-Finite-Cover`):**
   If $\Omega \subset \mathbb{R}^d$ ($d > 0$) is bounded and satisfies `LipschitzBoundary Ω`, then $\partial\Omega$ is covered by finitely many chart balls $B(x, c(x).\mathrm{radius})$ with $x \in \partial\Omega$ and $c(x).\mathrm{Fits}\;\Omega\;x$.
3. **`measurePreserving_and_lipschitz_boundaryShear` (`Boundary-Shear-Measure-Preserving`, Evans Appendix C.1, p. 711):**
   For any $j \in \mathrm{Fin}\;d$ and $L$-Lipschitz $\gamma : \mathbb{R}^d \to \mathbb{R}$ independent of coordinate $j$, the shear maps $\Psi(y) = y + \gamma(y) e_j$ and $\Phi(y) = y - \gamma(y) e_j$ are mutually inverse $(1+L)$-Lipschitz homeomorphisms preserving Lebesgue measure `volume` and mapping $\operatorname{aboveGraph} j\,\gamma$ onto $\{z \in \mathbb{R}^d \mid 0 < z_j\}$.
4. **`hausdorffMeasure_frontier_lt_top_of_lipschitzBoundary` (`Lipschitz-Boundary-Hausdorff-Finite`, Evans–Gariepy §4.3 & §5.8 Theorem 5.16(i)):**
   If $\Omega \subset \mathbb{R}^{n+1}$ is bounded and has a Lipschitz boundary, then $\mathcal{H}^n(\partial\Omega) < \infty$.
5. **`c1_gauss_green_on_lipschitzBoundary` (`Lipschitz-Domain-C1-Gauss-Green`, Evans Appendix C.2 Theorem 1, p. 711; Evans–Gariepy §5.8 Theorem 5.16, p. 236):**
   On a bounded open Lipschitz domain $\Omega \subset \mathbb{R}^{n+1}$, there exists a measurable unit outward normal field $\nu : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$ ($\|\nu(x)\| = 1$ for $\mathcal{H}^n$-a.e. $x \in \partial\Omega$) such that for every $u \in C^1(\mathbb{R}^{n+1})$ and $i \in \mathrm{Fin}(n+1)$,
   $$\int_\Omega \partial_i u(x)\,dx = \int_{x \in \partial\Omega} u(x)\,\nu_i(x)\,d\mathcal{H}^n(x).$$
6. **`c1_trace_inequality_on_lipschitzBoundary` (`Lipschitz-Domain-C1-Trace-Inequality`, Evans §5.5 Theorem 1 Steps 1–3, p. 272; Evans–Gariepy §4.3 Theorem 4.6, pp. 157–158):**
   On a bounded open Lipschitz domain $\Omega \subset \mathbb{R}^{n+1}$, for every $1 \le p < \infty$, there exists $C > 0$ depending only on $p$ and $\Omega$ such that for all $u \in C^1(\mathbb{R}^{n+1})$,
   $$\int_{x \in \partial\Omega} |u(x)|^p\,d\mathcal{H}^n(x) \le C \int_{x \in \Omega} \bigl(|u(x)|^p + \|\nabla u(x)\|^p\bigr)\,dx.$$

### 3.3 Exact Compiled Lean 4 Code for Group 1

Compiled cleanly (exit code 0, with only the 6 expected `declaration uses sorry` warnings) against the pinned Mathlib using `lake env lean` in `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/LipschitzDomainPlanCandidate.lean`:

```lean
import Mathlib

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Domains

/-- Euclidean `d`-space `ℝ^d` with the standard `L²` norm. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Classical directional derivative along the `i`-th standard basis vector. -/
noncomputable def coordDeriv {d : ℕ} (i : Fin d) (u : E d → ℝ) (x : E d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Classical spatial gradient in `E d`. -/
noncomputable def spatialGrad {d : ℕ} (u : E d → ℝ) (x : E d) : E d :=
  WithLp.toLp 2 (fun i => coordDeriv i u x)

/-- Independence of a scalar function `γ : E d → ℝ` from the `j`-th coordinate. -/
def IndepCoord {d : ℕ} (j : Fin d) (γ : E d → ℝ) : Prop :=
  ∀ (y : E d) (t : ℝ), γ (y + t • EuclideanSpace.single j 1) = γ y

/-- The strict epigraph `{y ∈ E d | γ y < y j}` above a graph `γ` in coordinate `j`. -/
def aboveGraph {d : ℕ} (j : Fin d) (γ : E d → ℝ) : Set (E d) :=
  {y : E d | γ y < y j}

/-- The boundary-straightening shear map `y ↦ y + γ y • e_j` (Evans Appendix C.1, p. 711). -/
noncomputable def boundaryShear {d : ℕ} (j : Fin d) (γ : E d → ℝ) (y : E d) : E d :=
  y + γ y • EuclideanSpace.single j 1

/-- Local orthogonal Lipschitz graph chart at a boundary point (matching `docs/BV_PLAN.md` §2.1
and `EllipticPdes.Extension.C1Chart`). -/
structure LipschitzChart (d : ℕ) where
  motion : E d ≃ₗᵢ[ℝ] E d
  dir : Fin d
  graph : E d → ℝ
  lipConst : ℝ≥0
  radius : ℝ
  radius_pos : 0 < radius
  graph_lipschitz : LipschitzWith lipConst graph
  graph_indep : IndepCoord dir graph

/-- Chart compatibility with `Ω` on `ball x c.radius`. -/
def LipschitzChart.Fits {d : ℕ} (c : LipschitzChart d) (Ω : Set (E d)) (x : E d) : Prop :=
  c.motion '' Ω ∩ ball (c.motion x) c.radius =
    aboveGraph c.dir c.graph ∩ ball (c.motion x) c.radius

/-- A domain `Ω ⊆ E d` has a Lipschitz boundary if every boundary point admits a fitting
local orthogonal Lipschitz graph chart (`docs/BV_PLAN.md` §2.1; Evans–Gariepy §4.2, p. 150). -/
def LipschitzBoundary {d : ℕ} (Ω : Set (E d)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ c : LipschitzChart d, c.Fits Ω x

/-- A domain `Ω ⊆ E d` has a `C¹` boundary if every boundary point admits a fitting local
orthogonal `C¹` graph chart (Evans Appendix C.1, p. 710; `EllipticPdes.Extension.HasC1Boundary`). -/
def HasC1Boundary {d : ℕ} (Ω : Set (E d)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ c : LipschitzChart d, ContDiff ℝ 1 c.graph ∧ c.Fits Ω x

/-- **Every `C¹` boundary is a Lipschitz boundary (`C1-Boundary-Implies-Lipschitz`).**
Since `HasC1Boundary Ω` provides a `LipschitzChart` whose graph is both `C¹` and globally
Lipschitz (via tangential cutoff on the chart ball, cf. `EllipticPdes.Extension.exists_bounded_graph`),
every `C¹` domain satisfies `LipschitzBoundary Ω`. -/
theorem HasC1Boundary.lipschitzBoundary {d : ℕ} {Ω : Set (E d)} (hC1 : HasC1Boundary Ω) :
    LipschitzBoundary Ω := by
  sorry

/-- **Finite Lipschitz chart cover of a bounded boundary (`Lipschitz-Boundary-Finite-Cover`).**
If `Ω ⊆ E d` is bounded (`0 < d`) and has a Lipschitz boundary, then `frontier Ω` is covered by
finitely many chart balls `ball x (c x).radius` with `x ∈ frontier Ω` and `(c x).Fits Ω x`
(Evans §5.4–5.5; Evans–Gariepy §4.2–4.3). -/
theorem exists_finite_lipschitzChart_cover {d : ℕ} (hd : 0 < d) {Ω : Set (E d)}
    (hΩb : Bornology.IsBounded Ω) (hLip : LipschitzBoundary Ω) :
    ∃ (F : Finset (E d)) (c : E d → LipschitzChart d),
      (∀ x ∈ F, x ∈ frontier Ω) ∧
      (∀ x ∈ F, (c x).Fits Ω x) ∧
      frontier Ω ⊆ ⋃ x ∈ F, ball x (c x).radius := by
  sorry

/-- **Boundary-straightening shear is bi-Lipschitz and volume-preserving
(`Boundary-Shear-Measure-Preserving`).**
If `γ : E d → ℝ` is `L`-Lipschitz and independent of coordinate `j`, then `boundaryShear j (-γ)`
and `boundaryShear j γ` are mutually inverse `(1 + L)`-Lipschitz maps that preserve Lebesgue
measure (`volume`), map `aboveGraph j γ` onto the upper half-space `{z | 0 < z j}`, and map the
graph `{y | y j = γ y}` onto the hyperplane `{z | z j = 0}` (Evans Appendix C.1, p. 711). -/
theorem measurePreserving_and_lipschitz_boundaryShear {d : ℕ} (j : Fin d) {γ : E d → ℝ} {L : ℝ≥0}
    (hγ : LipschitzWith L γ) (hind : IndepCoord j γ) :
    Function.LeftInverse (boundaryShear j γ) (boundaryShear j (-γ)) ∧
      Function.RightInverse (boundaryShear j γ) (boundaryShear j (-γ)) ∧
      LipschitzWith (1 + L) (boundaryShear j γ) ∧
      LipschitzWith (1 + L) (boundaryShear j (-γ)) ∧
      MeasurePreserving (boundaryShear j γ) volume volume ∧
      MeasurePreserving (boundaryShear j (-γ)) volume volume ∧
      boundaryShear j (-γ) '' aboveGraph j γ = {z : E d | 0 < z j} := by
  sorry

/-- **Finiteness of Hausdorff surface measure on a bounded Lipschitz boundary
(`Lipschitz-Boundary-Hausdorff-Finite`).**
If `Ω ⊆ E (n + 1)` is bounded and has a Lipschitz boundary, then its `(n)`-dimensional Hausdorff
boundary measure `μH[n] (frontier Ω)` is finite (Evans–Gariepy §4.3 & §5.8 Theorem 5.16(i)). -/
theorem hausdorffMeasure_frontier_lt_top_of_lipschitzBoundary {n : ℕ} {Ω : Set (E (n + 1))}
    (hΩb : Bornology.IsBounded Ω) (hLip : LipschitzBoundary Ω) :
    μH[(n : ℝ)] (frontier Ω) < ⊤ := by
  sorry

/-- **Classical Gauss–Green theorem on bounded Lipschitz domains
(`Lipschitz-Domain-C1-Gauss-Green`).**
Let `Ω ⊆ E (n + 1)` be a bounded open domain with Lipschitz boundary. Then there exists a Borel
outward unit normal vector field `ν : E (n + 1) → E (n + 1)` with `‖ν x‖ = 1` for `μH[n]`-a.e.
`x ∈ frontier Ω` such that for every `u : E (n + 1) → ℝ` of class `C¹` and every coordinate
`i : Fin (n + 1)`, `∫ x in Ω, coordDeriv i u x = ∫ x in frontier Ω, u x * ν x i ∂μH[n]`
(Evans Appendix C.2 Theorem 1, p. 711; Evans–Gariepy §4.3 & §5.8 Theorem 5.16, p. 236). -/
theorem c1_gauss_green_on_lipschitzBoundary {n : ℕ} {Ω : Set (E (n + 1))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hLip : LipschitzBoundary Ω) :
    ∃ ν : E (n + 1) → E (n + 1),
      Measurable ν ∧
      (∀ᵐ x ∂(μH[(n : ℝ)]).restrict (frontier Ω), ‖ν x‖ = 1) ∧
      ∀ (u : E (n + 1) → ℝ), ContDiff ℝ 1 u → ∀ i : Fin (n + 1),
        IntegrableOn (coordDeriv i u) Ω volume ∧
        IntegrableOn (fun x => u x * ν x i) (frontier Ω) (μH[(n : ℝ)]) ∧
        (∫ x in Ω, coordDeriv i u x) =
          ∫ x in frontier Ω, u x * ν x i ∂(μH[(n : ℝ)]) := by
  sorry

/-- **Smooth Sobolev trace inequality on bounded Lipschitz domains
(`Lipschitz-Domain-C1-Trace-Inequality`).**
Let `Ω ⊆ E (n + 1)` be a bounded open domain with Lipschitz boundary and `1 ≤ p`. Then there
exists a constant `C > 0` depending only on `p` and `Ω` such that for every `u : E (n + 1) → ℝ`
of class `C¹`, the boundary surface integral of `|u|^p` with respect to `μH[n]` is bounded by
`C * ∫ x in Ω, (|u x| ^ p + ‖spatialGrad u x‖ ^ p)`
(Evans §5.5 Theorem 1 Steps 1–3, p. 272; Evans–Gariepy §4.3 Theorem 4.6, pp. 157–158). -/
theorem c1_trace_inequality_on_lipschitzBoundary {n : ℕ} {Ω : Set (E (n + 1))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hLip : LipschitzBoundary Ω)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E (n + 1) → ℝ), ContDiff ℝ 1 u →
      IntegrableOn (fun x => |u x| ^ p) (frontier Ω) (μH[(n : ℝ)]) ∧
      IntegrableOn (fun x => |u x| ^ p + ‖spatialGrad u x‖ ^ p) Ω volume ∧
      (∫ x in frontier Ω, |u x| ^ p ∂(μH[(n : ℝ)])) ≤
        C * ∫ x in Ω, (|u x| ^ p + ‖spatialGrad u x‖ ^ p) := by
  sorry

end AnalysisBase.Domains
```

---

## 4. Deliverable Groups of Results (Smallest Useful First)

Each group contains 3 to 6 results and is assigned to its chapter in `book/structure.toml`.

### Group 1: `LIPSCHITZ-C1-CHARTS-AND-FLATTENING` (6 results — compiled in Section 3.3)
- **Chapter:** `AnalysisBase/Domains` (`lean/AnalysisBase/Domains/LipschitzBoundary.lean`)
- **Dependencies:** Mathlib (`Measure.hausdorffMeasure`), `BOX-INTEGRATION-BY-PARTS`, `BOX-TRACE`, and ports of `EllipticPdes.Extension.C1Boundary` / `Shear` + `GMT-PLAN` graph area formula.
- **Results:**
  1. `HasC1Boundary.lipschitzBoundary` (`C1-Boundary-Implies-Lipschitz`).
  2. `exists_finite_lipschitzChart_cover` (`Lipschitz-Boundary-Finite-Cover`).
  3. `measurePreserving_and_lipschitz_boundaryShear` (`Boundary-Shear-Measure-Preserving`, Evans Appendix C.1 p. 711).
  4. `hausdorffMeasure_frontier_lt_top_of_lipschitzBoundary` (`Lipschitz-Boundary-Hausdorff-Finite`, Evans–Gariepy Theorem 5.16(i)).
  5. `c1_gauss_green_on_lipschitzBoundary` (`Lipschitz-Domain-C1-Gauss-Green`, Evans Appendix C.2 Theorem 1; Evans–Gariepy Theorem 5.16).
  6. `c1_trace_inequality_on_lipschitzBoundary` (`Lipschitz-Domain-C1-Trace-Inequality`, Evans §5.5 Theorem 1 Steps 1–3; Evans–Gariepy §4.3 Theorem 4.6).

### Group 2: `SOBOLEV-EXTENSION-AND-RELLICH` (5 results — Porting extension, global $C^\infty(\bar\Omega)$ density, and Rellich from `EllipticPDE-0ccb4cf` & `TauCeti-e8758b7`)
- **Chapter:** `AnalysisBase/Sobolev` (`lean/AnalysisBase/Sobolev/Extension.lean` and `lean/AnalysisBase/Sobolev/Rellich.lean`)
- **Dependencies:** Group 1, `BOX-REFLECTION`, `SOBOLEV-PORT-PLAN`.
- **Results:**
  1. `exists_boundaryPartition_of_lipschitzBoundary` (port of `EllipticPdes.Extension.nonempty_boundaryPartition` to `LipschitzBoundary`): Smooth partition of unity $\{\chi_0, \chi_1, \dots, \chi_N\}$ subordinate to the interior and a finite cover of Lipschitz boundary charts.
  2. `exists_sobolev_extension_subset` (Evans §5.4 Theorem 1, p. 268; Evans–Gariepy §4.4 Theorem 4.7, p. 158; port of `EllipticPdes.Extension.exists_extension_subset` and `TauCeti.W1p.normalEpigraphExtensionL`): For bounded open Lipschitz $\Omega \Subset V$ and $1 \le p \le \infty$, bounded linear extension $E : W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ with $\operatorname{spt}(Eu) \subset V$ and $\|Eu\|_{W^{1,p}(\mathbb{R}^d)} \le C \|u\|_{W^{1,p}(\Omega)}$.
  3. `dense_contDiffOn_closure_w1p` (Evans §5.3.3 Theorem 3, p. 266; Evans–Gariepy §4.2 Theorem 4.3, p. 151; port of `EllipticPdes.Extension.exists_smooth_tendsto_of_hasWeakGradOn`): Density of $C^\infty(\mathbb{R}^d)|_\Omega$ in $W^{1,p}(\Omega)$ ($1 \le p < \infty$) on bounded Lipschitz domains.
  4. `sobolev_embedding_lipschitz_domain` (Evans §5.6.3 Theorem 6, p. 284; Evans–Gariepy §4.5; port of `EllipticPdes.Embedding.exists_eLpNorm_sobolevConj_le_domain`): Bounded Sobolev embedding $W^{1,p}(\Omega) \hookrightarrow L^{p^*}(\Omega)$ ($1 \le p < d$) and Morrey embedding ($p > d$) via `exists_sobolev_extension_subset`.
  5. `rellich_kondrachov_lipschitz_domain` (Evans §5.7 Theorem 1, p. 286; Evans–Gariepy §4.6 Theorem 4.11, p. 169; port of `EllipticPdes.Embedding.rellichEmbL_isCompact_of_lt` and `TauCeti.W1p0.isCompactOperator_valueL`): Compact embedding $W^{1,p}(\Omega) \Subset L^q(\Omega)$ for $1 \le p < d$ and $1 \le q < p^*$ (and all $1 \le q < \infty$ when $p \ge d$), discharging the spatial Rellich input to `gap:Simon` (`GomesRicciardi2026-graph.md` line 284).

### Group 3: `SOBOLEV-TRACE-AND-ZERO-TRACE` (4 results — Evans §5.5 Theorems 1–2 and Bochner lateral trace for `gap:sobolev-trace`)
- **Chapter:** `AnalysisBase/Sobolev` (`lean/AnalysisBase/Sobolev/Trace.lean`)
- **Dependencies:** Group 1, Group 2, `TauCeti/Analysis/Sobolev/Trace/Epigraph/Basic.lean`.
- **Results:**
  1. `exists_sobolev_trace_clm` (Evans §5.5 Theorem 1, p. 272; Evans–Gariepy §4.3 Theorem 4.6(i), p. 157): Unique bounded linear operator $T : W^{1,p}(\Omega) \to L^p(\partial\Omega; \mathcal{H}^n)$ ($1 \le p < \infty$) extending restriction of $C^1(\bar\Omega)$ functions.
  2. `sobolev_gauss_green_trace` (Evans–Gariepy §4.3 Theorem 4.6(ii), p. 157): For $u \in W^{1,p}(\Omega)$ and $\varphi \in C^1(\mathbb{R}^{n+1}; \mathbb{R}^{n+1})$, $\int_\Omega u \operatorname{div}\varphi\,dx = -\int_\Omega \nabla u \cdot \varphi\,dx + \int_{\partial\Omega} (Tu)(\varphi \cdot \nu)\,d\mathcal{H}^n$.
  3. `mem_w1p0_iff_trace_eq_zero` (Evans §5.5 Theorem 2, p. 273; port of `TauCeti.W1p.ker_normalEpigraphTrace` glued via `BoundaryPartition`): For $u \in W^{1,p}(\Omega)$ ($1 \le p < \infty$) on a bounded Lipschitz domain, $u \in W^{1,p}_0(\Omega) \iff Tu = 0$ in $L^p(\partial\Omega; \mathcal{H}^n)$.
  4. `bochner_lateral_trace_clm_and_weak_continuous` (discharging `gap:sobolev-trace`, `eq:convJ`, `u:lateral-weak` in `GomesRicciardi2026-graph.md` lines 157, 227, 275): Time-integrated lateral trace $L^p(0,T; W^{1,p}(\Omega)) \to_L L^p((0,T) \times \partial\Omega; dt \otimes \mathcal{H}^n)$ and weak continuity of $v \mapsto \int_0^T \int_{\partial\Omega} j v\,d\mathcal{H}^n\,dt$ for bounded $j$.

### Group 4: `BV-LIPSCHITZ-TRACE-AND-GLUING` (4 results — Evans–Gariepy §§5.2–5.4 Theorems 5.5–5.8 for `gap:BV-trace`, `gap:BV-reflection`, `gap:BV-compactness`, matching Batch B5 of `docs/BV_PLAN.md`)
- **Chapter:** `AnalysisBase/BoundedVariation` (`lean/AnalysisBase/BoundedVariation/LipschitzTrace.lean`)
- **Dependencies:** Group 1, Group 2, `docs/BV_PLAN.md` Batches B0–B1.
- **Results:**
  1. `bv_compactness_lipschitz_domain` (Evans–Gariepy §5.2.3 Theorem 5.5, p. 203; compiled as `BVPlan.compactness` in `docs/BV_PLAN.md` line 502): Uniformly bounded sequences in $BV(\Omega)$ on a bounded Lipschitz domain have an $L^1(\Omega)$-convergent subsequence with a $BV(\Omega)$ limit (discharging `gap:BV-compactness`).
  2. `exists_bv_trace_and_gauss_green` (Evans–Gariepy §5.3 Theorem 5.6, p. 204): Bounded linear trace $T : BV(\Omega) \to L^1(\partial\Omega; \mathcal{H}^n)$ satisfying $\int_\Omega f \operatorname{div}\varphi\,dx = -\int_\Omega \varphi \cdot d[Df] + \int_{\partial\Omega} (\varphi \cdot \nu) Tf\,d\mathcal{H}^n$ for all $\varphi \in C^1(\mathbb{R}^{n+1}; \mathbb{R}^{n+1})$, and agreeing with the Sobolev trace on $W^{1,1}(\Omega)$ (discharging `gap:BV-trace`).
  3. `bv_trace_local_average` (Evans–Gariepy §5.3 Theorem 5.7, p. 208): For $\mathcal{H}^n$-a.e. $x \in \partial\Omega$, $\lim_{r \to 0} \fint_{B(x,r) \cap \Omega} |f(y) - Tf(x)|\,dy = 0$.
  4. `bv_gluing_across_lipschitz_boundary` (Evans–Gariepy §5.4 Theorem 5.8, p. 210): Gluing $f_1 \in BV(\Omega)$ and $f_2 \in BV(V \setminus \bar\Omega)$ across $\partial\Omega$ yields $\bar f \in BV(V)$ with boundary jump measure $(Tf_1 - Tf_2)\nu\,\mathcal{H}^n\llcorner\partial\Omega$, which vanishes when $Tf_1 = Tf_2$ (discharging the interface gluing in `gap:BV-reflection`).

### Group 5: `C2-COLLAR-REFLECTION` (3 results — Smooth $C^2$ tubular collar for Gomes–Ricciardi `thm:duality`, matching Batch B8 of `docs/BV_PLAN.md`)
- **Chapter:** `AnalysisBase/Domains` (`lean/AnalysisBase/Domains/TubularCollar.lean`)
- **Dependencies:** Group 1, Group 3, Group 4.
- **Results:**
  1. `exists_c2_signedDistance_collar` (`def:tubular`, `tubular`, `projection`, `u:signed-distance`, `gap:tubular`, `final_version.tex` lines 666–691): On a bounded $C^2$ domain $\Omega$, there exists $\delta > 0$ such that the signed distance $d_\Omega$ is $C^2$ on the collar $\Omega_{-\delta,\delta}$ with $\|\nabla d_\Omega\| = 1$, and the normal reflection $R(x) = x - 2 d_\Omega(x) \nabla d_\Omega(x)$ is a $C^1$ involution mapping $\Omega_{0,\delta}$ onto $\Omega_{-\delta,0}$ and fixing $\partial\Omega$.
  2. `convex_c2_collar_reflection_contraction` (`u:curvature`, `eq:uno`–`eq:tre`, `final_version.tex` lines 1500–1526): When $\Omega$ is also convex, $D^2 d_\Omega(x) \le 0$ on the outer collar and the reflected momentum transformation contracts tangential gradients up to the signed-distance curvature bound.
  3. `bv_sobolev_extension_by_c2_reflection` (`u:smooth-extension`, `gap:BV-reflection`, `final_version.tex` lines 1352–1458): Pullback of $v \in BV(Q_T)$ with $\nabla_x v \in L^r(Q_T)$ under the $C^2$ collar reflection $R$ has matching lateral trace on $(0,T) \times \partial\Omega$ and therefore glues with no spatial boundary jump measure on $(0,T) \times \partial\Omega$.

---

## 5. Imprecisions in the Sources (Stated Neutrally for the Owner)

1. **Evans Appendix C.1 (p. 710) & §5.4 Theorem 1 (p. 268) vs. Unbounded Gradient of Local $C^1$ Graph Function:**
   In Appendix C.1 (p. 710), Evans defines $\partial U$ to be $C^k$ if near each $x^0 \in \partial U$ there exists a $C^k$ function $\gamma : \mathbb{R}^{n-1} \to \mathbb{R}$ describing $U \cap B(x^0, r)$ as $\{x_n > \gamma(x')\}$, without requiring $\nabla\gamma$ to be globally bounded on $\mathbb{R}^{n-1}$. When straightening the boundary on p. 711 ($\Phi(x) = (x', x_n - \gamma(x'))$), global Lipschitz continuity of $\Phi$ requires $\nabla\gamma$ to be bounded. As formalized in `EllipticPDE-0ccb4cf/lean/EllipticPdes/Extension/C1Boundary.lean` (`exists_bounded_graph`, lines 302–315), multiplying $\gamma - \gamma(x^0)$ by a smooth tangential cylinder cutoff equal to $1$ on $B(x^0, r)$ replaces $\gamma$ with a $C^1$ function of globally bounded gradient without changing the set $U \cap B(x^0, r)$. In our Group 1 `LipschitzChart` and `HasC1Boundary`, bundling `LipschitzWith lipConst graph` directly into the chart structure makes every chart map globally `(1 + lipConst)`-Lipschitz from the start while remaining mathematically equivalent on balls.

2. **Evans §5.4 Theorem 1 (p. 268), §5.5 Theorems 1–2 (pp. 272–273), and §5.7 Theorem 1 (p. 286) vs. Evans–Gariepy §§4.3–4.6 (pp. 157–169) — $C^1$ vs. Lipschitz Boundary Hypothesis:**
   In *Partial Differential Equations* (§§5.4, 5.5, 5.7), Evans assumes $\partial U$ is $C^1$ for first-order Sobolev extension ($W^{1,p}$), traces, trace-zero characterization, and Rellich–Kondrachov compactness (noting only for higher-order $W^{k,p}$ reflection in §5.4 Step 1 that higher derivatives of $\Phi$ enter). In *Measure Theory and Fine Properties of Functions* (§§4.2–4.6, Theorems 4.3, 4.6, 4.7, 4.11), Evans and Gariepy prove all of these first-order $W^{1,p}$ theorems under the weaker assumption that $\partial U$ is **Lipschitz** (`LipschitzBoundary`), using simple even reflection $f^-(y) = f(y', 2\gamma(y') - y_n)$ across the Lipschitz graph (`EG2015` p. 159) rather than the 3-point higher-order reflection of `Evans2010` p. 268. Because Gomes–Ricciardi requires both smooth $C^2$ domains and rectangles (which are Lipschitz but not $C^1$), proving the first-order theorems for `LipschitzBoundary` and deriving the $C^1$ versions via `HasC1Boundary.lipschitzBoundary` covers both books and both main theorems of Gomes–Ricciardi without duplication.

3. **Gomes–Ricciardi Section 2.1 (`final_version.tex` lines 681–687, `GR-DISTANCE` in `GomesRicciardi2026-graph.md` line 521) — Tubular Neighborhood Regularity for $C^k$ ($k \ge 1$) vs. $C^2$:**
   Lines 681–687 of `final_version.tex` state that if $\partial\Omega$ is $C^k$ for $k \ge 1$, then there exists $\delta > 0$ such that the signed distance $d_\Omega$ is $C^k$ in the tubular neighborhood $\Omega_{-\delta,\delta}$ and every point has a unique nearest boundary projection. For $k = 1$, a $C^1$ boundary need not have positive reach (a unique nearest-point projection collar) and $d_\Omega$ need not be $C^1$ off $\partial\Omega$; the theorem holds for $k \ge 2$ (and in fact Assumption `hp2` Item `item5` at line 698 assumes $\Omega$ is $C^2$). In Group 5 (`exists_c2_signedDistance_collar`), we state the tubular collar theorem under the $C^2$ hypothesis (`k = 2`) actually used in `thm:duality`.
