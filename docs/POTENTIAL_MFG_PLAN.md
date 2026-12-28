# Plan: Potential Games and Variational Structure (`MFG/Potential`)

**Task:** `POTENTIAL-PLAN`  
**Target chapter in `book/structure.toml`:** Part II (`MFG`, *"Mean-Field Games"*), chapter `Potential` (*"Potential games and variational structure"*), module root `lean/MFG/Potential/`  
**Primary mathematical source:** Diogo A. Gomes and Michele Ricciardi, *Variational Mean Field Games with Inflow Boundary Conditions* (2026), `literature/papers/GomesRicciardi2026/final_version.tex`, mapped in `paper_registry/analysis/GomesRicciardi2026-graph.md`  
**Companion plans:** `docs/CONVEX_DUALITY_PLAN.md`, `docs/GR_VARIATIONAL_PLAN.md`, `docs/GR_DOMAIN_PLAN.md`, `docs/CONTROL_PLAN.md`, `docs/PARABOLIC_PLAN.md`, `docs/TIME_DEPENDENT_EXISTENCE_PLAN.md`

---

## 1. What the Papers and Book Need, and Chapter Boundaries

### 1.1 Mathematical scope of potential mean-field games

A mean-field game is a **potential (or variational) game** when the Hamiltonian separates into a momentum part and a congestion/coupling derivative,
$$H_{\mathrm{tot}}(z, p, m) = H(z, p) - f(z, m), \qquad f(z, m) = \partial_m F(z, m),$$
with $p \mapsto H(z, p)$ convex and $m \mapsto F(z, m)$ convex on $[0, \infty)$ ($F(z, m) = +\infty$ for $m < 0$). Under this separability condition, the coupled forward–backward PDE system
$$\begin{cases}
-\partial_t u + H(z, \nabla_x u) \le f(z, m) \quad (\text{with equality where } m > 0), & u(T, \cdot) \le u_T, \\
\partial_t m - \operatorname{div}_x\big(m \nabla_p H(z, \nabla_x u)\big) = 0, & m(0, \cdot) = m_0,
\end{cases}$$
(and its stationary/ergodic counterpart on $\mathbb{T}^d$ with viscosity $\nu \ge 0$ and ergodic constant $\lambda \in \mathbb{R}$) is not merely a fixed-point problem or a monotone variational inequality: **the entire coupled system is the primal–dual Kuhn–Tucker / Fenchel–Rockafellar optimality condition of a pair of convex optimization problems in duality**:
1. **Primal problem (in the value function $u$):**
   $$\inf_{u} \mathcal{J}_{\mathrm{primal}}(u) := \iint F^*\!\big(z, -\partial_t u(z) + H(z, \nabla_x u(z))\big)\,dz - \int m_0(x) u(0, x)\,dx$$
   (plus lateral boundary term $-\iint_{\Gamma_T} j u\,d\mathcal{H}^{d-1}\,dt$ in Gomes–Ricciardi), over smooth or relaxed subsolutions satisfying $u(T, \cdot) \le u_T$ (or $u(T, \cdot) = u_T$).
2. **Dual problem (in the Benamou–Brenier density–flux pair $(m, w)$):**
   $$\inf_{(m, w)} \mathcal{J}_{\mathrm{dual}}(m, w) := \iint \Big(\Phi\big(z, m(z), w(z)\big) + F\big(z, m(z)\big)\Big)\,dz + \int u_T(x) m_T(x)\,dx$$
   over nonnegative $(m, w)$ satisfying the weak continuity equation $\partial_t m + \operatorname{div}_x w = 0$ with initial density $m_0$, where $\Phi(z, m, w) = m H^*(z, w / m) = m L(z, -w / m)$ is the convex perspective of the Lagrangian $L(z, v) = \sup_p \{\langle v, p\rangle - H(z, p)\}$.

### 1.2 Exact requirements from `GomesRicciardi2026` (`final_version.tex`)

Every theorem of `literature/papers/GomesRicciardi2026/final_version.tex` (cross-checked against `paper_registry/analysis/GomesRicciardi2026-graph.md`) decomposes cleanly into reusableconvex/functional analysis (`AnalysisBase`), reusable potential-MFG theory (`MFG/Potential`), and bounded-domain inflow geometry/regularization (`Papers/GomesRicciardi2026` + `AnalysisBase/Domains` / `AnalysisBase/Sobolev`):

| Source location in `GomesRicciardi2026/final_version.tex` | Mathematical content | Architectural home |
|---|---|---|
| §2, `eq:mfg` (lines 253–266); `ass:main1`–`ass:main7` (lines 387–436); `ass:main5b` (lines 476–484); `def:weaksol` / `solitem1`–`solitem4` (lines 488–534); `thm:main` (lines 536–547); `thm:mainalt` (lines 549–559) | First-order potential MFG with normal lateral inflow $j \in C(\Gamma_T)$, $j \ge 0$, on bounded $C^2$ convex $\Omega$ (`thm:main`) or open rectangle $U$ (`thm:mainalt`); weak solution definition with $u \in BV(Q_T) \cap L^{p_1}(Q_T)$, $\nabla u \in L^r_{\mathrm{loc}}(Q_T)$, $m \in L^q(Q_T)$, HJ inequality a.e. + equality $m$-a.e., weighted integrability $m|\nabla u|^r \in L^1(Q_T)$, weak continuity with inflow $j$ | Inflow weak solution & main theorems in `examples/GomesRicciardi2026`; boundary-free periodic weak solution & existence in `MFG/Potential` (Group P5); abstract zero-gap-to-solution bridge in `MFG/Potential` (Group P3) |
| §3.1, `eq:primal`–`eq:Hstar` (lines 817–829); `pro_1promfg` (lines 851–898) | Smooth primal functional, first variation $u + \varepsilon \varphi$ ($\varphi(T, \cdot) = 0$), identification $m := (F^*)'(-\partial_t u + H(x, Du))$, derivation of weak continuity equation and HJ relation | Periodic cylinder smooth Euler–Lagrange in `MFG/Potential` (**P2.3**, fixing vacuum case `GR-CLASSICAL-VACUUM`); inflow version in `examples/GomesRicciardi2026` |
| §3.2, `eq:defM` (lines 918–931); `eq:defPhi` (lines 933–940); `eq:dual_intro` & `remark35` / `eq:seconda` (lines 942–968) | Weak continuity constraint set $\mathcal{M}(m_0, j)$, perspective integrand $\Phi(t, x, m, w)$, equivalence between terminal-trace and smooth-reference $\bar{u}$ formulations of $\mathcal{J}_{\mathrm{dual}}$ | Perspective convexity/lsc in `AnalysisBase/Convex` (`GR_VARIATIONAL_PLAN.md` G5); flux-Hamiltonian defect in `MFG/Potential` (**P1.3–P1.4**); $\bar{u}$-shift identity in `MFG/Potential` (**P4.1**) |
| §3.2, `duality` / `dualityA` / `dualityB` (lines 987–1251) | Fenchel–Rockafellar strong duality $\min_{(m,w) \in \mathcal{M}} \mathcal{J}_{\mathrm{dual}}(m, w) = -\inf_{u \in \mathcal{C}} \mathcal{J}_{\mathrm{primal}}(u)$ on $E_0 \times E_1 = C^1(\overline{Q}_T) \times (C(\overline{Q}_T) \times C(\overline{Q}_T; \mathbb{R}^d))$; Radon-measure Lebesgue decomposition excluding singular parts; attainment in $L^1 \times L^1$; strict convexity uniqueness of $(m, w)$ | Abstract FR, Signed Riesz, and measure-conjugate exclusion in `AnalysisBase` (`GR_VARIATIONAL_PLAN.md` G1–G8); transport-set uniqueness & periodic strong duality in `MFG/Potential` (**P4.2–P4.4**); inflow `duality` in `examples/GomesRicciardi2026` |
| §4, `prop_regM` (lines 1255–1331) | Finite dual action implies $m \in L^q$, $w \in L^{\frac{qr}{qr-q+1}}$, and strict convexity on $\{m > 0\}$ | Measure-space action coercivity in `AnalysisBase/Convex` (`GR_VARIATIONAL_PLAN.md` G9); dual-minimizer regularity & uniqueness in `MFG/Potential` (**P4.2–P4.4**) |
| §5, `eq:primal_rel` / `eq:defK` (lines 1358–1387); `lem:regularization` (lines 1425–1585); `lem:regularization2` (lines 1587–1778); `pro:ex_relax` (lines 1785–1911); `prop:primal_eq_relaxed` / `cor:dual` (lines 1916–2056) | Relaxed subsolution space $\mathscr{K}$ ($u \in BV$, $\nabla u \in L^r_{\mathrm{loc}}$, $-\partial_t u + H(x, \nabla u) \le \alpha$ distributionally with $u(T, \cdot) \le u_T$ baked in); mollified recovery sequences ($C^2$ convex reflection vs $3^N$ rectangular reflection); $BV$ + weak-$L^{q'}$ compactness of relaxed minimizers; no relaxation gap $\inf_{\mathcal{C}} = \min_{\mathscr{K}}$ and relaxed weak duality | Domain reflection & lateral-trace mollification in `AnalysisBase/Domains` + `examples/GomesRicciardi2026` (`GR_DOMAIN_PLAN.md`); general measure-space relaxed weak duality in `MFG/Potential` (**P3.1**); boundary-free periodic cylinder relaxation & existence in `MFG/Potential` (**P5.1–P5.3**) |
| §6, `thm:main_proof` (lines 2060–2310: `u:fenchel-cost` / `cost_true` lines 2258–2262, `eq:lim_zero` / `drift_true` lines 2116–2156, `u:HJ-contact` lines 2150–2162); `reverse` (lines 2164–2220) | Zero duality gap forces: (i) coupling defect $= 0$ a.e. $\implies \tilde{\alpha} = \max(\alpha, f(\cdot, 0)) = f(\cdot, m)$; (ii) flux defect $= 0$ a.e. $\implies w = -m D_p H(\cdot, \nabla u)$ and $m |\nabla u|^r \in L^1$; (iii) measure decomposition of $-\partial_t u + H(\cdot, \nabla u) \le \tilde{\alpha}$ forces equality $m$-a.e.; converse `reverse` shows any weak MFG solution minimizes both primal and dual | **Core reusable engine of `MFG/Potential`: Group P1 (`P1.1–P1.4`) + Group P3 (`P3.1–P3.5`)** (with smooth counterpart in **P2.1–P2.2**) |
| §7, `lem81` / `gen_dual_eq` (lines 2317–2367); `uniq_var3` (lines 2374–2443) | Time-localized energy equality on $[t_1, t_2] \times \Omega$; ordered minimizers $u_1 \le u_2$ have $\nabla u_1 = \nabla u_2$ and $u_1 = u_2$ $m$-a.e.; stability of $\mathscr{K}$ under $\max(u_1, u_2)$ yields uniqueness of $u$ a.e. on $\{m > 0\}$ | **Reusable partial-uniqueness module in `MFG/Potential`: Group P6 (`P6.1–P6.3`)**, cross-referenced from `MFG/Uniqueness` |

### 1.3 Survey of the other registered papers for variational connections

Per `TASK.md`, we inspected all other registered papers in `literature/papers/` and `paper_registry/`:

1. **`FerreiraGomesTada2021` (`literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`):**
   - **Lines 134–166 (`\eqref{OP}`), 231–289 (`Hk`, `Hmono`, `Hcoer`, `MTh1`), 534–536, and §4 `\label{VP}` (lines 1107–1145, Proposition `EMVP1`):** Studies stationary nonlocal Dirichlet MFGs in $\Omega \subset \mathbb{R}^d$ via the higher-order elliptic regularization $L_k[\mathbf{m}, u] = g(m(x), h(\mathbf{m}))$.
   - **Variational connection and why it is NOT a potential MFG:** In §4 (`lines 1110–1140`), for a **frozen** pair $(m_1, u_1)$, the single linear-plus-monotone equation $\varepsilon (-\Delta)^{2k} w + \varepsilon w - \Delta w + H_0(x, Dw) = g(w + \theta(x), h(\mathbf{m}_1))$ is solved by minimizing the strictly convex functional
     $$I_{(m_1, u_1)}[w] := \int_\Omega \left(\frac{\varepsilon}{2} |\Delta^k w|^2 + \frac{\varepsilon}{2} w^2 + \frac{1}{2} |Dw|^2 + G(w(x) + \theta(x)) + w H_0(x, Du_1)\right) dx$$
     over $\mathcal{A}_0 = \{w \in H^{2k}(\Omega) \cap H^1_0(\Omega) : \cdots \text{ and } w + \theta \ge 0\}$, where $G'(s) = g(s, h(\mathbf{m}_1))$. This is a **single-PDE Hilbert-space direct-method step inside Schaefer's fixed-point theorem**, not a potential-MFG primal–dual saddle structure (the nonlocal coupling $g(m, h(\mathbf{m}))$ is non-symmetric and global uniqueness/convergence uses Lasry–Lions/Minty monotonicity `Hmono`, lines 239–245). Accordingly, the abstract reflexive coercive convex minimization belongs to `AnalysisBase/Convex`, and `EMVP1` itself belongs to `examples/FerreiraGomesTada2021`.
2. **`FerreiraGomesUcer2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`):**
   - Formulates general non-separable stationary MFGs on $\mathbb{T}^d$ as monotone variational inequalities (`MFG/Monotone`, `MFG/Stationary`). No convex potential exists in general when $D_m H \ne -\nabla_m F$ or $H$ fails to separate. When $H_{\mathrm{tot}}(x, p, m) = H(x, p) - f(x, m)$ *is* separable with strictly increasing $f$, the stationary problem specializes to the ergodic potential MFG whose primal–dual saddle structure we formalize in **P2.4** (`torus_stationary_potential_mfg_saddle_point`).
3. **`GomesUcer2026` (`literature/papers/GomesUcer2026/main.tex` and unincluded `appendices.tex`):**
   - `main.tex` (lines 224–318) treats general coupled time-dependent first-order MFGs $H(t, x, p, m)$ on $[0, T] \times \mathbb{T}^d$ under Lasry–Lions monotonicity, strictly generalizing the separable potential case $H_0(t, x, p) - f(t, x, m)$. Existence uses viscous/higher-order regularization and monotonicity, not convex duality (`MFG/Weak`, `docs/TIME_DEPENDENT_EXISTENCE_PLAN.md`).
   - As documented in `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md` (line 214), the repository folder also contains an unincluded file `appendices.tex` holding an incomplete old duality remark that is not `\input`-ed by `main.tex` and should not be formalized.
4. **`GomesPimentelSanchezMorgado2015` (`cpde_final.tex`) and `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`):**
   - Both papers study viscous second-order time-dependent MFGs on $\mathbb{T}^d$ with local separable coupling $g(m)$ (`cpde_final.tex` lines 383–390 `ag`, subquadratic $H$) or superquadratic $H$ (`super-April2015.tex` lines 303–312). In the first-order energy estimate (`cpde_final.tex` lines 712–763 `pehm`; `super-April2015.tex` lines 557–568), they write $g = G'$ for a convex primitive $G$ and integrate $\partial_t G(\eta_\varepsilon * m^\varepsilon)$ against the mollified equation to obtain a priori bounds, then prove smooth existence via Schauder's fixed-point theorem and parabolic bootstrap (`PDEBase/Parabolic`, `MFG/Smoothing`, `MFG/Classical`). Once smooth solutions exist, **P2.2** (and its viscous parabolic extension) immediately certifies that their classical solutions minimize the viscous potential-MFG functionals, though neither paper uses variational minimization in its existence proof.

### 1.4 Architectural demarcation across chapters (`book/structure.toml`)

| Chapter (`book/structure.toml`) | Exact responsibility | Excluded from `MFG/Potential` |
|---|---|---|
| `AnalysisBase/Convex` & `AnalysisBase/FunctionalAnalysis` (`GR_VARIATIONAL_PLAN.md` G1–G10) | `conjugate`, `subdifferential`, `fenchel_moreau`, `fenchel_rockafellar`, `zero_gap_iff_subgradients`, `affine_constraint_conjugate`, `signed_riesz_representation`, scalar half-line power conjugates (`CouplingPrimitive`, `ConjugateOptimizer`), `perspective` convexity/lsc, `erealIntegral`, Radon-measure singular-part exclusion, abstract action $L^q$ bounds, Ioffe/weak lsc | Pure convex/functional/measure theorems with no MFG PDE coupling or continuity-equation structure |
| `PDEBase/Control` (`CONTROL_PLAN.md`) | Single-agent Bolza Lagrangian control vs viscosity solutions of $-\partial_t u + H(x, \nabla u) = 0$ (no density $m$, no congestion $F(m)$, no continuity equation) | Deterministic single-agent trajectory value functions and dynamic programming |
| `PDEBase/FokkerPlanck` & `PDEBase/HamiltonJacobi` | Standalone continuity/Fokker–Planck equations with prescribed drift and standalone HJ viscosity/weak subsolutions with prescribed source | Uncoupled PDE theory prior to Fenchel coupling |
| **`MFG/Potential` (this plan, Groups P1–P6)** | **Coupled potential-MFG variational theory:** (P1) pointwise coupling & Hamiltonian–flux Fenchel defects and vacuum complementarity $\tilde\alpha = \max(\alpha, f(0)) = f(m)$; (P2) classical/smooth cylinder & stationary ergodic torus primal–dual optimality, weak duality, converse verification, and smooth primal Euler–Lagrange; (P3) measure-space relaxed weak duality, zero-gap-implies-weak-MFG-solution engine, and weak converse; (P4) dual problem $\bar{u}$-shift equivalence, strict-convexity density/flux uniqueness, and periodic cylinder strong duality + $L^q \times L^{\frac{qr}{qr-q+1}}$ attainment; (P5) periodic cylinder $BV$ relaxation (`inf_C = min_K`) and weak potential-MFG existence; (P6) time-localized energy equality and partial value uniqueness $u_1 = u_2$ a.e. on $\{m > 0\}$ | Lateral inflow $j$ on $\Gamma_T$, $C^2$ convex signed-distance reflection, $3^N$ rectangular reflection, and non-potential Lasry–Lions monotone operators |
| `MFG/Weak` | General (non-potential) weak MFG definitions and monotone existence (`GomesUcer2026`) | Potential-specific primal/dual minimization and Fenchel zero-gap arguments (note: `MFG/Potential` coordinates weak-solution conventions with `MFG/Weak`) |
| `MFG/Uniqueness` | Lasry–Lions duality uniqueness (`∫ (u₁ - u₂)(m₁ - m₂)`), weak–strong uniqueness | Variational partial uniqueness of $u$ on $\{m > 0\}$ via sup-closure of $\mathscr{K}$ (`uniq_var3` lives in `MFG/Potential/PartialUniqueness.lean` and is cross-referenced in `MFG/Uniqueness` book prose) |
| `Papers/GomesRicciardi2026` (`examples/GomesRicciardi2026`) | Lateral inflow $j \ge 0$ on $\Gamma_T$, unnormalized growing mass $\int_\Omega m(t) = \int_\Omega m_0 + \int_0^t \int_{\partial\Omega} j$, `lem:regularization` ($C^2$ convex reflection) & `lem:regularization2` ($3^N$ rectangular reflection) built on `GR_DOMAIN_PLAN.md`, inflow instantiation of Groups P1, P3, P4, P6 to prove `thm:main` and `thm:mainalt` | General potential-MFG Fenchel defect, zero-gap-to-solution, dual uniqueness, and partial uniqueness arguments (imported from `MFG/Potential`) |

---

## 2. What Mathlib, `lean/`, and Read-Only Siblings Already Have

### 2.1 Important branch-state note (`POTENTIAL-PLAN` clone vs `main`)

- **This `POTENTIAL-PLAN` clone** is pinned at Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (no `TauCeti` in `lake-manifest.json`), with `lean/AnalysisBase/Spec/Convex/Basic.lean` and initial convex/torus/cylinder modules (`Convex/{Duality,Subgradient,WeakLowerSemicontinuity}.lean`, `Domains/{TorusModel,TorusWeakDerivative,TorusSmoothing,PeriodicConvolution}.lean`, `Sobolev/{Cylinder,CylinderGreen,CylinderRepresentative,CylinderTrace,CylinderTraceTheorem,Torus*}.lean`).
- **Current `main`** has already advanced to Mathlib `074063781836922cb02701cd12943c9f51731afa` + `TauCeti` `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`, and **has already proved and landed `CONVEX_DUALITY_PLAN.md` plus Groups G1–G4 and G7 of `GR_VARIATIONAL_PLAN.md`**. Groups G5, G6, G8, G9, and G10 of `GR_VARIATIONAL_PLAN.md` remain pending on `main`.
- Groups **P1 and P2** of this plan are engineered so that their statements compile **already today** against `AnalysisBase.Spec.Convex.Basic` and `AnalysisBase.Sobolev.CylinderGreen` (verified in Section 3), while seamlessly reusing `main`'s proved convex modules in their proofs!

### 2.2 Confirmed declarations in `lean/` (`POTENTIAL-PLAN` and `main`)

| Module | Status | Confirmed declarations |
|---|---|---|
| `AnalysisBase/Spec/Convex/Basic.lean` | On `POTENTIAL-PLAN` & `main` | `AnalysisBase.Convex.IsProper`, `AnalysisBase.Convex.subdifferential`, `AnalysisBase.Convex.conjugate`, `AnalysisBase.Convex.infConvolution` |
| `AnalysisBase/Domains/TorusModel.lean` & `TorusWeakDerivative.lean` | On `POTENTIAL-PLAN` & `main` | `AnalysisBase.Domains.torusMeasure`, `IsPeriodic`, `partialDeriv`, `torusSection`, `SmoothPeriodic`, `SmoothPeriodic.toTorus`, `SmoothPeriodic.derivToTorus`, `HasWeakDeriv`, `periodic_cell_integration_by_parts` |
| `AnalysisBase/Domains/PeriodicConvolution.lean` & `TorusSmoothing.lean` | On `POTENTIAL-PLAN` & `main` | Periodic mollifiers, $L^p$ approximation, and commutation of smoothing with weak derivatives on `UnitAddTorus (Fin d)` (needed for Group P5 periodic cylinder recovery) |
| `AnalysisBase/Sobolev/Cylinder.lean` & `CylinderGreen.lean` | On `POTENTIAL-PLAN` & `main` | `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`, `CylinderLp`, `C1PeriodicTest`, `C1PeriodicTest.toCylinder`, `C1PeriodicTest.timeDeriv`, `C1PeriodicTest.spaceDeriv`, `C1PeriodicTest.VanishesAt`, `C1PeriodicTest.InteriorTime`, `HasWeakTimeDeriv`, `HasWeakSpaceDeriv`, `SobolevGraph`, `ae_eq_zero_of_integral_c1PeriodicTest_interiorTime`, `CylinderGreen.green`, `CylinderGreen.green_c1`, `CylinderGreen.green_c1_zero_terminal`, `CylinderGreen.spatial_green_c1` |
| `AnalysisBase/Sobolev/CylinderRepresentative.lean`, `CylinderTrace.lean`, `CylinderTraceTheorem.lean` | On `POTENTIAL-PLAN` & `main` | Temporal AC representatives and continuous initial/terminal slice traces on `[0, T] × 𝕋^d` |
| `AnalysisBase/Convex/Conjugate.lean` & `Biconjugation.lean` | Landed on `main` | `fenchel_young`, `fenchel_equality`, `conjugate_convex`, `conjugate_lowerSemicontinuous`, `fenchel_moreau`, `inverse_subgradient`, `zero_mem_subdifferential_iff` |
| `AnalysisBase/Convex/FenchelRockafellar.lean`, `Optimality.lean`, `AffineConstraint.lean` | Landed on `main` | `weak_duality`, `perturbation_conjugate`, `fenchel_rockafellar`, `zero_gap_iff_subgradients`, `subgradients_certify_optima`, `optima_satisfy_subgradients_of_strong_duality`, `primal_minimizer_has_dual_partner`, `affine_constraint_conjugate`, `affine_constraint_proper_closed_convex` |
| `AnalysisBase/Convex/PowerConjugate.lean`, `CouplingPrimitive.lean`, `ConjugateOptimizer.lean` | Landed on `main` | `conjugate_norm_rpow`, `conjugate_power_bounds`, `conjugate_halfLine_threshold`, `conjugate_halfLine_power_bounds`, `coupling_endpoint`, `coupling_primitive`, `continuous_coupling_primitive`, `continuous_halfLine_conjugate`, `continuous_conjugate`, `conjugate_optimizer`, `halfLine_conjugate_optimizer` |
| `AnalysisBase/FunctionalAnalysis/SignedRiesz.lean` | Landed on `main` | `signed_riesz_representation`, `signed_riesz_norm`, `coordinate_riesz_representation`, `coordinate_signed_integral_exists` |
| `GR_VARIATIONAL_PLAN.md` Groups G5, G6, G8, G9, G10 | Planned for `AnalysisBase` (not yet on `main`) | G5: `perspective`, `perspective_convex`, `perspective_lowerSemicontinuous`, `perspective_equality`, `perspective_add_strictConvex`; G6: `erealIntegral*`, `continuous_integral_continuousMap`; G8: `conjugate_hamiltonian_composition`, `conjugate_continuous_integral_of_absolutelyContinuous`, `finite_conjugate_excludes_singular_part`; G9: `finite_action_memLp`, `action_strict_integral`; G10: `weak_lowerSemicontinuous_integral`, `weighted_integral_le_liminf_of_weakly_tendsto` |

### 2.3 Confirmed declarations in Mathlib (verified via `#check` in `PotentialPlanScratch.lean`)

- **Inner-product Riesz map and Fréchet derivatives:** `innerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜` (`Mathlib.Analysis.InnerProductSpace.Dual`), `HasFDerivAt`, `HasDerivAt`, `HasDerivWithinAt`, `ConvexOn`, `StrictConvexOn`, `ConvexOn.map_integral_le`.
- **Differentiation under the integral sign (for smooth primal Euler–Lagrange P2.3):** `hasDerivAt_integral_of_dominated_loc_of_deriv_le` and `hasDerivAt_integral_of_dominated_loc_of_lip` (`Mathlib.Analysis.Calculus.ParametricIntegral`).
- **Signed measures and Lebesgue–Radon–Nikodym decomposition (for HJ source measure lowering in P3.4 and dual attainment in P4.3):** `MeasureTheory.SignedMeasure`, `MeasureTheory.SignedMeasure.singularPart`, `MeasureTheory.SignedMeasure.rnDeriv`, `MeasureTheory.SignedMeasure.MutuallySingular` (`Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue`).
- **Fundamental lemma of calculus of variations:** `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (`Mathlib.Analysis.Calculus.BumpFunction.InnerProduct`), already lifted to cylinder tests in `AnalysisBase.Sobolev.Cylinder.ae_eq_zero_of_integral_c1PeriodicTest_interiorTime`.
- **What Mathlib lacks:** Mathlib has no perspective functional $m L(-w/m)$, no half-line congestion-conjugate complementarity characterization, no Benamou–Brenier density-flux duality, no relaxed Hamilton–Jacobi subsolution spaces, and no potential-MFG primal–dual theory.

### 2.4 Read-only siblings and pinned external repositories

- **`TauCeti` (`1f9b4414105d86e487a4ac4c3d3397076a44d0d2`, pinned on `main`):**
  - Has `TauCeti.IsContinuityEquation`, `TauCeti.isContinuityEquation_map`, `TauCeti.exists_isContinuityEquation_map` (`TauCeti/MeasureTheory/OptimalTransport/ContinuityEquation/Basic.lean`), one-step JKO Wasserstein Euler–Lagrange `TauCeti.integral_inner_eq_neg_mul_of_mem_moreauYosidaResolvent` (`TauCeti/MeasureTheory/OptimalTransport/Wasserstein/EulerLagrange.lean`), and `TauCeti.exists_affine_le_of_lt` / `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq` (`TauCeti/Analysis/Convex/FenchelMoreau.lean`).
  - **Gap:** `TauCeti`'s continuity equation is specialized to curves of probability measures $(t \mapsto \mu_t : \mathbb{R} \to \mathcal{P}(X))$ with time-integrated test functions on $\mathbb{R} \times \mathbb{R}^d$, and `TauCeti` has **zero** Benamou–Brenier density-flux perspective conjugation, **zero** Fenchel–Rockafellar theorem, and **zero** potential-MFG theory. Remember also `AGENTS.md`: `TauCeti` may only be imported by `Interface/` modules, never by `Spec/`, `Challenges/`, or non-interface library files.
- **`PriceMFG` (`priceMajidMelihKhaled/PriceMFG`):**
  - Has a 1D ODE calculus-of-variations fundamental lemma `covFundamentalLemma` (`PriceMFG/EulerLagrange.lean`) for single-agent trajectory actions, with no PDE continuity-equation or Fenchel–Rockafellar MFG duality.
- **`StationaryMFG`, `WeakStrongUniqueness`, `LpSpaces`, `DeGiorgi`, `EllipticPDE`:**
  - Inspected; none contains potential/variational MFG duality, perspective functionals, or relaxed subsolution spaces (all MFG siblings use Minty/Lasry–Lions monotonicity).

---

## 3. Proposed Lean 4 Statements for Groups P1 and P2 (Compiled with `sorry`)

### 3.1 Setting choices (`plan.md` §14) and non-vacuity design

1. **Group P1 (`lean/MFG/Potential/Defect.lean`) — general Hilbert/scalar setting where no geometry enters:**
   - Coupling Fenchel defect (**P1.1**, **P1.2**) is stated for `f F : ℝ → ℝ` on `[0, ∞)` using `AnalysisBase.Convex.conjugate`. To prevent `(⊤ : EReal).toReal = 0` vacuity when $f$ is bounded above (e.g. $f(m) = 1 - e^{-m}$), finiteness is explicitly guarded by `conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) < ⊤` (which holds automatically for all $\alpha \in \mathbb{R}$ when $f(m) \to +\infty$, via `halfLine_conjugate_optimizer` on `main`).
   - Hamiltonian–flux defect (**P1.3**, **P1.4**) is stated on any real inner product space `{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]`, with Fréchet derivative `HasFDerivAt H (innerSL ℝ g) p`. Since $H : E \to \mathbb{R}$ is real-valued everywhere, `hamiltonianLagrangian H v ≥ -H 0 > ⊥`, so `perspective (hamiltonianLagrangian H) m w < ⊤` guarantees finiteness (neither `⊥` nor `⊤`). Notably, **P1.4** handles both $m > 0$ and the vacuum $m = 0$ uniformly in the single equivalence `(perspective < ⊤ ∧ defect = 0) ↔ w = -m • g`!
2. **Group P2 (`lean/MFG/Potential/ClassicalOptimality.lean`) — explicit periodic cylinder and torus settings (`plan.md` §14):**
   - Time-dependent statements (**P2.1–P2.3**) use the project's established cylinder types `cylinderMeasure d T`, `torusMeasure d`, and `C1PeriodicTest d` from `AnalysisBase.Sobolev.Cylinder`.
   - Stationary/ergodic statements (**P2.4**) use `torusMeasure d` and `SmoothPeriodic d` from `AnalysisBase.Domains.TorusWeakDerivative`, covering **both** first-order ($\nu = 0$) and viscous second-order ($\nu > 0$) ergodic potential MFGs in one theorem.
   - Every Bochner integral in **P2.1–P2.4** is backed by explicit `Integrable` hypotheses (or boundedness of `C1PeriodicTest` / `SmoothPeriodic` slices and derivatives on finite-measure spaces), eliminating any totalized `∫ = 0` vacuity. Notice also the algebraic cancellation in **P2.1**: pointwise at each $z$, adding the coupling defect and the Hamiltonian–flux defect cancels $m(z) H(z, \nabla_x v(z))$ *before* integration, so no extra integrability assumption on $z \mapsto m(z) H(z, \nabla_x v(z))$ is needed!
   - **P2.3** (`cylinder_smooth_primal_minimizer_euler_lagrange`) corrects the classical vacuum oversight (`GR-CLASSICAL-VACUUM`, Section 5.1): without assuming $m > 0$, minimizing $\mathcal{J}_{\mathrm{primal}}(u + \varepsilon \varphi)$ yields $-\partial_t u + H(z, \nabla_x u) \le f(z, m)$ everywhere a.e. with equality on $\{m > 0\}$, recovering equality everywhere whenever $m > 0$.

### 3.2 Specification flags for the owner (`Spec/` discipline)

Per `TASK.md`, we introduce **zero** opaque wrapper structures for Groups P1–P4, and flag two specification items explicitly for owner decision:
1. **`perspective` (`AnalysisBase/Spec/Convex`):** Already proposed with the exact same signature in `docs/GR_VARIATIONAL_PLAN.md` Group G5 (`AnalysisBase.Convex.perspective`). In `PotentialPlanScratch.lean` below it appears only because `POTENTIAL-PLAN` branched before Group G5 landed; in production, `MFG/Potential` will import `AnalysisBase.Convex.perspective` directly rather than defining a second copy. The helpers `halfLineExtend`, `hamiltonianLagrangian`, `c1SpaceGrad`, `smoothTorusGrad`, and `smoothTorusLaplacian` are transparent `abbrev`s (all unfolded definitionally by Lean's kernel) and need no `Spec/` lock-in.
2. **Relaxed subsolution and weak potential-MFG predicates (Groups P5–P6 only):**
   - Groups **P1–P4** and **P6.1** need no new `Spec/` definitions at all.
   - For **P5.1–P5.3** (periodic cylinder relaxation and weak potential-MFG existence) and **P6.2–P6.3** (partial uniqueness on $\{m > 0\}$), the owner should choose before challenge creation between:
     - **Option A (Recommended for `MFG/Spec/Potential/Periodic.lean`):** Two minimal transparent predicates on `(0, T) × UnitAddTorus (Fin d)` — `IsPeriodicRelaxedSubsolution` (encoding $u \in L^1$, spatial weak gradient $\nabla_x u \in L^r$, and distributional inequality $-\partial_t u + H(z, \nabla_x u) \le \alpha$ against nonnegative `φ : C1PeriodicTest d` with `φ.VanishesAt 0`, baking $u(T, \cdot) \le u_T$ into the test inequality at $t = T$ just as GR `eq:defK` line 1378 does) and `IsPeriodicWeakPotentialMFG` (aligning with `MFG/Weak` once `TIME-DEPENDENT-PLAN` / `MFG/Spec/Weak` is finalized).
     - **Option B:** Keep hypotheses unbundled in `Challenges/MFG/Potential/` until `MFG/Spec/Weak` lands, then unify.

### 3.3 Scratch-compiled Lean 4 code for Groups P1 and P2

Verified outside the repository at `~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/PotentialPlanScratch.lean` (SHA-256 `c78ce698261ba60ec7a1d4ad572b2afc9ebeadd7497adf871ed6a9ac75d07471`, 423 lines, max column 97) via:
```bash
cd ~/WorkLocal/lean4mfg/delegated/POTENTIAL-PLAN && \
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  ~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/PotentialPlanScratch.lean
```
with exit code `0` and only the 8 `sorry` warnings on `P1.1`–`P1.4` and `P2.1`–`P2.4`:

```lean
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Sobolev.CylinderGreen

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal ContDiff
open AnalysisBase.Convex AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace MFG.Potential

open Classical in
/-- Perspective functional of an `EReal`-valued Lagrangian `L`, with the sign convention
`Φ(m, w) = m L(-w / m)` for `m > 0`, `0` at `(0, 0)`, and `⊤` otherwise.
Flagged in Section 3.2: owned by `AnalysisBase/Spec/Convex` per `docs/GR_VARIATIONAL_PLAN.md`
Group G5 (`AnalysisBase.Convex.perspective`), reproduced here because `POTENTIAL-PLAN`
branched before Group G5 landed. -/
noncomputable def perspective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → EReal) (m : ℝ) (w : E) : EReal :=
  if 0 < m then (m : EReal) * L (-m⁻¹ • w)
  else if m = 0 ∧ w = 0 then 0
  else ⊤

/-- Transparent abbreviation extending a scalar primitive `F : ℝ → ℝ` by `⊤` on `(-∞, 0)`. -/
noncomputable abbrev halfLineExtend (F : ℝ → ℝ) (m : ℝ) : EReal :=
  if 0 ≤ m then (F m : EReal) else ⊤

/-- Transparent abbreviation for the Fenchel conjugate of a real Hamiltonian `H : E → ℝ`
on a real inner product space, evaluated via the Riesz pairing `innerSL ℝ`. -/
noncomputable abbrev hamiltonianLagrangian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (v : E) : EReal :=
  conjugate (fun p : E => (H p : EReal)) (innerSL ℝ v)

/-- Spatial gradient of a `C¹` periodic cylinder test as a `EuclideanSpace ℝ (Fin d)` vector. -/
noncomputable abbrev c1SpaceGrad {d : ℕ} (φ : C1PeriodicTest d)
    (z : ℝ × UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => φ.spaceDeriv i z)

/-- Spatial gradient of a smooth periodic torus test as a `EuclideanSpace ℝ (Fin d)` vector. -/
noncomputable abbrev smoothTorusGrad {d : ℕ} (φ : SmoothPeriodic d)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => φ.derivToTorus i x)

/-- Classical Laplacian of a smooth periodic torus test evaluated on `UnitAddTorus (Fin d)`. -/
noncomputable abbrev smoothTorusLaplacian {d : ℕ} (φ : SmoothPeriodic d)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (partialDeriv i φ) (torusSection d x)

/-! ## Group P1: Pointwise Fenchel defect and vacuum complementarity (`MFG/Potential`) -/

/-- **P1.1 (`coupling_fenchel_defect_nonneg_and_eq_zero_iff`).**
For a strictly increasing coupling `f` on `[0, ∞)` with primitive `F`, the half-line Fenchel
defect `(F^*(α)).toReal + F(m) - α m` is nonnegative whenever `m ≥ 0` and `F^*(α) < ⊤`, and
vanishes if and only if the potential-MFG vacuum-complementarity relation
`(0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0)` holds. -/
theorem coupling_fenchel_defect_nonneg_and_eq_zero_iff
    {f F : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    (hF_deriv : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    {α m : ℝ} (hm : 0 ≤ m)
    (hconj : conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) < ⊤) :
    0 ≤ (conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
        F m - α * m ∧
      ((conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
          F m - α * m = 0 ↔
        (0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0)) := by
  sorry

/-- **P1.2 (`clipped_source_preserves_conjugate_and_identifies_coupling`).**
Clipping the Hamilton–Jacobi source `α` from below at the vacuum threshold `f 0` increases `α`,
leaves the half-line conjugate `F^*` unchanged in `EReal`, and collapses the zero-defect
complementarity condition to the single equation `max α (f 0) = f m` on `[0, ∞)`. -/
theorem clipped_source_preserves_conjugate_and_identifies_coupling
    {f F : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    (hF_deriv : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (α : ℝ) :
    α ≤ max α (f 0) ∧
      conjugate (halfLineExtend F) (max α (f 0) • ContinuousLinearMap.id ℝ ℝ) =
        conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) ∧
      ∀ m : ℝ, 0 ≤ m →
        conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) < ⊤ →
        (conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
            F m - α * m = 0 →
          max α (f 0) = f m := by
  sorry

/-- **P1.3 (`hamiltonian_flux_defect_nonneg`).**
Pointwise Fenchel–Young inequality between a Hamiltonian `H : E → ℝ` and the density-flux
perspective `perspective (hamiltonianLagrangian H) m w`: whenever `m ≥ 0` and the perspective
is `< ⊤`, `m H(p) + Φ(m, w) + ⟪w, p⟫ ≥ 0`. -/
theorem hamiltonian_flux_defect_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → ℝ) {m : ℝ} (hm : 0 ≤ m) {w p : E}
    (hpersp : perspective (hamiltonianLagrangian H) m w < ⊤) :
    0 ≤ m * H p + (perspective (hamiltonianLagrangian H) m w).toReal + ⟪w, p⟫ := by
  sorry

/-- **P1.4 (`hamiltonian_flux_defect_eq_zero_iff`).**
For a convex Hamiltonian `H : E → ℝ` with Fréchet derivative `innerSL ℝ g` at `p`, and `m ≥ 0`,
finite perspective together with vanishing Hamiltonian-flux defect holds if and only if the
momentum flux equals `w = -m • g`, in which case `Φ(m, -m • g) = m (⟪g, p⟫ - H p)`. -/
theorem hamiltonian_flux_defect_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E → ℝ} (hH_conv : ConvexOn ℝ univ H)
    {p g : E} (hH_diff : HasFDerivAt H (innerSL ℝ g) p)
    {m : ℝ} (hm : 0 ≤ m) (w : E) :
    ((perspective (hamiltonianLagrangian H) m w < ⊤ ∧
        m * H p + (perspective (hamiltonianLagrangian H) m w).toReal + ⟪w, p⟫ = 0) ↔
      w = -m • g) ∧
      (perspective (hamiltonianLagrangian H) m (-m • g)).toReal =
        m * (⟪g, p⟫ - H p) := by
  sorry

/-! ## Group P2: Classical variational optimality and saddle-point structure (`MFG/Potential`) -/

/-- **P2.1 (`cylinder_primal_dual_weak_duality_c1`).**
Weak duality on `(0, T) × 𝕋^d` between any `C¹` periodic primal test `v` satisfying
`v(T, ·) ≤ uT` and any nonnegative finite-action density-flux pair `(m, w)` with initial
density `m0` and terminal density `mT ≥ 0`: `-J_dual(m, w, mT) ≤ J_primal(v)`. -/
theorem cylinder_primal_dual_weak_duality_c1
    {d : ℕ} {T : ℝ}
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {m0 mT uT : UnitAddTorus (Fin d) → ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (v : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hF_deriv : ∀ z m, 0 ≤ m → HasDerivWithinAt (F z) (f z m) (Ici 0) m)
    (hm_nonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmT_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ mT x)
    (hvT : ∀ᵐ x ∂torusMeasure d, v.toCylinder (T, x) ≤ uT x)
    (hconj_fin : ∀ᵐ z ∂cylinderMeasure d T,
      conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hpersp_fin : ∀ᵐ z ∂cylinderMeasure d T,
      perspective (hamiltonianLagrangian (H z)) (m z) (w z) < ⊤)
    (hcont : (∫ z, (m z * v.timeDeriv z + ⟪w z, c1SpaceGrad v z⟫)
        ∂cylinderMeasure d T) =
      (∫ x, mT x * v.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d))
    (hm_int : Integrable m (cylinderMeasure d T))
    (hw_int : Integrable w (cylinderMeasure d T))
    (hF_int : Integrable (fun z => F z (m z)) (cylinderMeasure d T))
    (hpersp_int : Integrable
      (fun z => (perspective (hamiltonianLagrangian (H z)) (m z) (w z)).toReal)
      (cylinderMeasure d T))
    (hconj_int : Integrable
      (fun z => (conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
      (cylinderMeasure d T))
    (hm0_int : Integrable m0 (torusMeasure d))
    (hmT_int : Integrable mT (torusMeasure d))
    (huTmT_int : Integrable (fun x => uT x * mT x) (torusMeasure d)) :
    -((∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z) (w z)).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        ∫ x, uT x * mT x ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        ∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d := by
  sorry

/-- **P2.2 (`cylinder_classical_solution_minimizes_primal_and_dual`).**
Converse verification theorem on `(0, T) × 𝕋^d`: if `(u, m, mT)` satisfies the potential-MFG
Hamilton–Jacobi complementarity relations and weak continuity equation with flux
`w = -m • dH(·, ∇_x u)`, then `(u, (m, w, mT))` has zero duality gap and simultaneously
minimizes the primal functional over `C¹` competitors and the dual functional over finite-action
transport competitors. -/
theorem cylinder_classical_solution_minimizes_primal_and_dual
    {d : ℕ} {T : ℝ}
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m0 mT uT : UnitAddTorus (Fin d) → ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    (u : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hF_deriv : ∀ z s, 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Ici 0) s)
    (hH_conv : ∀ z, ConvexOn ℝ univ (H z))
    (hH_diff : ∀ z p, HasFDerivAt (H z) (innerSL ℝ (dH z p)) p)
    (hm_nonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmT_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ mT x)
    (huT_comp : ∀ᵐ x ∂torusMeasure d,
      u.toCylinder (T, x) ≤ uT x ∧ (0 < mT x → u.toCylinder (T, x) = uT x))
    (hHJ_comp : ∀ᵐ z ∂cylinderMeasure d T,
      -u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z (m z) ∧
        (0 < m z → -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z)))
    (hconj_u_fin : ∀ᵐ z ∂cylinderMeasure d T,
      conjugate (halfLineExtend (F z))
        ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hcont : ∀ v : C1PeriodicTest d,
      (∫ z, (m z * v.timeDeriv z +
          ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad v z⟫) ∂cylinderMeasure d T) =
        (∫ x, mT x * v.toCylinder (T, x) ∂torusMeasure d) -
          (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d))
    (hm_int : Integrable m (cylinderMeasure d T))
    (hw_int : Integrable (fun z => -m z • dH z (c1SpaceGrad u z)) (cylinderMeasure d T))
    (hF_int : Integrable (fun z => F z (m z)) (cylinderMeasure d T))
    (hpersp_int : Integrable
      (fun z => (perspective (hamiltonianLagrangian (H z)) (m z)
        (-m z • dH z (c1SpaceGrad u z))).toReal)
      (cylinderMeasure d T))
    (hconj_u_int : Integrable
      (fun z => (conjugate (halfLineExtend (F z))
        ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
      (cylinderMeasure d T))
    (hm0_int : Integrable m0 (torusMeasure d))
    (hmT_int : Integrable mT (torusMeasure d))
    (huTmT_int : Integrable (fun x => uT x * mT x) (torusMeasure d)) :
    (((∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        ∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) +
      ((∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z)
          (-m z • dH z (c1SpaceGrad u z))).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        ∫ x, uT x * mT x ∂torusMeasure d) = 0) ∧
    (∀ v : C1PeriodicTest d,
      (∀ᵐ x ∂torusMeasure d, v.toCylinder (T, x) ≤ uT x) →
      (∀ᵐ z ∂cylinderMeasure d T,
        conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤) →
      Integrable (fun z => (conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
        (cylinderMeasure d T) →
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d)) ∧
    (∀ (m' : ℝ × UnitAddTorus (Fin d) → ℝ)
        (w' : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
        (mT' : UnitAddTorus (Fin d) → ℝ),
      (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m' z) →
      (∀ᵐ x ∂torusMeasure d, 0 ≤ mT' x) →
      (∀ᵐ z ∂cylinderMeasure d T,
        perspective (hamiltonianLagrangian (H z)) (m' z) (w' z) < ⊤) →
      ((∫ z, (m' z * u.timeDeriv z + ⟪w' z, c1SpaceGrad u z⟫) ∂cylinderMeasure d T) =
        (∫ x, mT' x * u.toCylinder (T, x) ∂torusMeasure d) -
          (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d)) →
      Integrable m' (cylinderMeasure d T) →
      Integrable w' (cylinderMeasure d T) →
      Integrable (fun z => F z (m' z)) (cylinderMeasure d T) →
      Integrable (fun z =>
        (perspective (hamiltonianLagrangian (H z)) (m' z) (w' z)).toReal)
        (cylinderMeasure d T) →
      Integrable mT' (torusMeasure d) →
      Integrable (fun x => uT x * mT' x) (torusMeasure d) →
      (∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z)
          (-m z • dH z (c1SpaceGrad u z))).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        (∫ x, uT x * mT x ∂torusMeasure d) ≤
      (∫ z, ((perspective (hamiltonianLagrangian (H z)) (m' z) (w' z)).toReal + F z (m' z))
          ∂cylinderMeasure d T) +
        (∫ x, uT x * mT' x ∂torusMeasure d)) := by
  sorry

/-- **P2.3 (`cylinder_smooth_primal_minimizer_euler_lagrange`).**
First variation of the smooth primal potential-MFG functional on `(0, T) × 𝕋^d` (with vacuum
complementarity properly retained): if `u : C1PeriodicTest d` is stationary/minimal under all
`C¹` perturbations `u + ε φ` with `φ.VanishesAt T`, then there exists an integrable density
`m ≥ 0` satisfying a.e. Hamilton–Jacobi complementarity `-∂_t u + H(z, ∇_x u) ≤ f(z, m)` (with
equality where `m > 0`) and the weak continuity equation with drift `-dH(z, ∇_x u)`. -/
theorem cylinder_smooth_primal_minimizer_euler_lagrange
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m0 : UnitAddTorus (Fin d) → ℝ}
    (u : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hf_cont : ∀ z, ContinuousOn (f z) (Ici 0))
    (hF_zero : ∀ z, F z 0 = 0)
    (hF_deriv : ∀ z s, 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Ici 0) s)
    (hF_meas : ∀ s, 0 ≤ s → Measurable (fun z => F z s))
    (hf_lb : ∃ C0 : ℝ, ∀ᵐ z ∂cylinderMeasure d T, -C0 ≤ f z 0)
    (hf_coercive : ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂cylinderMeasure d T, R ≤ f z M)
    (hH_conv : ∀ z, ConvexOn ℝ univ (H z))
    (hH_diff : ∀ z p, HasFDerivAt (H z) (innerSL ℝ (dH z p)) p)
    (hH_meas : ∀ p, Measurable (fun z => H z p))
    (hH_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ᵐ z ∂cylinderMeasure d T,
      ∀ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R → |H z p| ≤ C ∧ ‖dH z p‖ ≤ C)
    (hm0_int : Integrable m0 (torusMeasure d))
    (hu_min : ∀ (φ : C1PeriodicTest d), φ.VanishesAt T → ∀ ε : ℝ,
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-(u.timeDeriv z + ε * φ.timeDeriv z) +
            H z (c1SpaceGrad u z + ε • c1SpaceGrad φ z)) •
              ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * (u.toCylinder (0, x) + ε * φ.toCylinder (0, x)) ∂torusMeasure d)) :
    ∃ m : ℝ × UnitAddTorus (Fin d) → ℝ,
      Integrable m (cylinderMeasure d T) ∧
      (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) ∧
      (∀ᵐ z ∂cylinderMeasure d T,
        -u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z (m z) ∧
          (0 < m z → -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z))) ∧
      ∀ φ : C1PeriodicTest d, φ.VanishesAt T →
        (∫ z, (m z * φ.timeDeriv z +
            ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad φ z⟫) ∂cylinderMeasure d T) +
          (∫ x, m0 x * φ.toCylinder (0, x) ∂torusMeasure d) = 0 := by
  sorry

/-- **P2.4 (`torus_stationary_potential_mfg_saddle_point`).**
Stationary/ergodic potential-MFG variational characterization on `𝕋^d` (covering both
first-order `ν = 0` and second-order viscous `ν > 0`): weak duality holds between `(v, μ)` and
unit-mass stationary Fokker–Planck pairs `(m, w)`, and any complementarity solution `(u, λ, m)`
with flux `w = -m • dH(·, ∇ u)` achieves zero duality gap and minimizes both functionals. -/
theorem torus_stationary_potential_mfg_saddle_point
    {d : ℕ} (ν : ℝ)
    {f F : UnitAddTorus (Fin d) → ℝ → ℝ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m : UnitAddTorus (Fin d) → ℝ}
    (u : SmoothPeriodic d) (lam : ℝ)
    (hf_mono : ∀ x, StrictMonoOn (f x) (Ici 0))
    (hF_deriv : ∀ x s, 0 ≤ s → HasDerivWithinAt (F x) (f x s) (Ici 0) s)
    (hH_conv : ∀ x, ConvexOn ℝ univ (H x))
    (hH_diff : ∀ x p, HasFDerivAt (H x) (innerSL ℝ (dH x p)) p)
    (hm_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ m x)
    (hm_mass : (∫ x, m x ∂torusMeasure d) = 1)
    (hHJ_comp : ∀ᵐ x ∂torusMeasure d,
      -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam ≤ f x (m x) ∧
        (0 < m x →
          -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam = f x (m x)))
    (hconj_u_fin : ∀ᵐ x ∂torusMeasure d,
      conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
          ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hfp : ∀ v : SmoothPeriodic d,
      (∫ x, (ν * m x * smoothTorusLaplacian v x +
          ⟪-m x • dH x (smoothTorusGrad u x), smoothTorusGrad v x⟫) ∂torusMeasure d) = 0)
    (hm_int : Integrable m (torusMeasure d))
    (hw_int : Integrable (fun x => -m x • dH x (smoothTorusGrad u x)) (torusMeasure d))
    (hF_int : Integrable (fun x => F x (m x)) (torusMeasure d))
    (hpersp_int : Integrable
      (fun x => (perspective (hamiltonianLagrangian (H x)) (m x)
        (-m x • dH x (smoothTorusGrad u x))).toReal)
      (torusMeasure d))
    (hconj_u_int : Integrable
      (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
          ContinuousLinearMap.id ℝ ℝ)).toReal)
      (torusMeasure d)) :
    (((∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam) +
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
          (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) = 0) ∧
    (∀ (v : SmoothPeriodic d) (μ : ℝ),
      (∀ᵐ x ∂torusMeasure d,
        conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ) < ⊤) →
      Integrable (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
          ContinuousLinearMap.id ℝ ℝ)).toReal) (torusMeasure d) →
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam ≤
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - μ) ∧
    (∀ (m' : UnitAddTorus (Fin d) → ℝ)
        (w' : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ᵐ x ∂torusMeasure d, 0 ≤ m' x) →
      (∫ x, m' x ∂torusMeasure d) = 1 →
      (∀ᵐ x ∂torusMeasure d,
        perspective (hamiltonianLagrangian (H x)) (m' x) (w' x) < ⊤) →
      ((∫ x, (ν * m' x * smoothTorusLaplacian u x +
          ⟪w' x, smoothTorusGrad u x⟫) ∂torusMeasure d) = 0) →
      Integrable m' (torusMeasure d) →
      Integrable w' (torusMeasure d) →
      Integrable (fun x => F x (m' x)) (torusMeasure d) →
      Integrable (fun x =>
        (perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal)
        (torusMeasure d) →
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
          (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) ≤
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal + F x (m' x))
          ∂torusMeasure d)) := by
  sorry

end MFG.Potential
```

---

## 4. Deliverable Groups (`MFG/Potential`, Smallest Useful First)

Every group below belongs to **`MFG/Potential`** (`book/structure.toml` Part II, chapter `Potential`, directory `lean/MFG/Potential/`), contains **3 to 5 theorems** (23 theorems total), and is ordered from smallest self-contained algebraic building blocks to weak relaxation, existence, and partial uniqueness.

### Group P1 — Pointwise Fenchel Defect and Vacuum Complementarity (4 theorems)
- **Book chapter:** `MFG/Potential` (`lean/MFG/Potential/Defect.lean`)
- **Prerequisites:** `AnalysisBase/Spec/Convex/Basic.lean` (plus `GR_VARIATIONAL_PLAN.md` G5 `perspective` once landed on `main`)
- **Theorems (exact statements compiled in Section 3.3):**
  1. `coupling_fenchel_defect_nonneg_and_eq_zero_iff` — Nonnegativity of $(F^*(\alpha)).\mathrm{toReal} + F(m) - \alpha m$ on $m \ge 0$, with vanishing iff $(0 < m \land \alpha = f(m)) \lor (m = 0 \land \alpha \le f(0))$.
  2. `clipped_source_preserves_conjugate_and_identifies_coupling` — Source clipping $\tilde{\alpha} = \max(\alpha, f(0))$ satisfies $\alpha \le \tilde{\alpha}$, $F^*(\tilde{\alpha}) = F^*(\alpha)$, and turns zero coupling defect into $\tilde{\alpha} = f(m)$ everywhere on $[0, \infty)$.
  3. `hamiltonian_flux_defect_nonneg` — Pointwise Fenchel–Young nonnegativity $m H(p) + \Phi(m, w) + \langle w, p\rangle \ge 0$ on any real inner product space `E`.
  4. `hamiltonian_flux_defect_eq_zero_iff` — For convex differentiable $H$ (`HasFDerivAt H (innerSL ℝ g) p`) and $m \ge 0$, finite perspective plus zero defect holds iff $w = -m \bullet g$, with $\Phi(m, -m \bullet g) = m(\langle g, p\rangle - H(p))$.

### Group P2 — Classical Variational Optimality and Saddle-Point Structure (4 theorems)
- **Book chapter:** `MFG/Potential` (`lean/MFG/Potential/ClassicalOptimality.lean`)
- **Prerequisites:** Group P1, `AnalysisBase/Sobolev/CylinderGreen.lean`, `AnalysisBase/Domains/TorusWeakDerivative.lean`, Mathlib `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
- **Theorems (exact statements compiled in Section 3.3):**
  1. `cylinder_primal_dual_weak_duality_c1` — Weak duality $-\mathcal{J}_{\mathrm{dual}}(m, w, m_T) \le \mathcal{J}_{\mathrm{primal}}(v)$ on `(0, T) × 𝕋^d` for `v : C1PeriodicTest d` with $v(T, \cdot) \le u_T$.
  2. `cylinder_classical_solution_minimizes_primal_and_dual` — Converse verification (`reverse` in classical form): any complementarity solution $(u, m, m_T)$ has zero duality gap and simultaneously minimizes both primal and dual functionals.
  3. `cylinder_smooth_primal_minimizer_euler_lagrange` — First variation of $\mathcal{J}_{\mathrm{primal}}$ (`pro_1promfg` with `GR-CLASSICAL-VACUUM` corrected): any `C¹` primal minimizer generates $m \ge 0$ solving HJ complementarity and weak continuity with drift $-dH(\cdot, \nabla_x u)$.
  4. `torus_stationary_potential_mfg_saddle_point` — Stationary/ergodic primal–dual saddle-point characterization on `𝕋^d` for all $\nu \in \mathbb{R}$ (covering both first-order $\nu = 0$ and second-order viscous $\nu > 0$ ergodic potential MFGs, and variational characterization of the ergodic constant $\lambda$).

### Group P3 — Relaxed Weak Duality and Zero-Gap-to-Solution Engine (5 theorems)
- **Book chapter:** `MFG/Potential` (`lean/MFG/Potential/WeakDuality.lean`)
- **Prerequisites:** Group P1, `GR_VARIATIONAL_PLAN.md` G9–G10 (`finite_action_memLp`, `weighted_integral_le_liminf_of_weakly_tendsto`), Mathlib `SignedMeasure.singularPart` / `rnDeriv`
- **Design insight (`plan.md` §14):** Stated over an arbitrary finite measure space `(Q, μ)` with an **abstract mollified recovery hypothesis** on $(u, \nabla u, \alpha)$ against $(m, w)$: namely, existence of sequences $(u_n, g_n, \alpha_n)$ such that $\int (m \partial_t u_n + \langle w, g_n\rangle) + \mathcal{B}(u_n) = 0$, $g_n \to \nabla u$ a.e. (locally), $\alpha_n \rightharpoonup \alpha$ weakly in $L^{q'}$, and $\liminf_n (\int F^*(\alpha_n) - \mathcal{B}(u_n)) \le \int F^*(\alpha) - \mathcal{B}(u)$. This single reusable theorem group then serves **both** periodic `MFG/Potential` (Group P5, via periodic convolution) and bounded-domain inflow `Papers/GomesRicciardi2026` (via `lem:regularization` / `lem:regularization2`) with **zero proof duplication**!
- **Theorems:**
  1. `relaxed_primal_dual_weak_duality` (`cor:dual` / `dual_leq`, GR lines 1995–2056) — Passing to the limit along recovery sequences yields $\int \alpha m\,d\mu \le \int (m H(z, \nabla u) + \langle w, \nabla u\rangle)\,d\mu + \mathcal{B}(u)$ and $-\mathcal{J}_{\mathrm{dual}}(m, w) \le \mathcal{J}_{\mathrm{rel}}(u, \alpha)$.
  2. `zero_gap_identifies_clipped_coupling` (`u:fenchel-cost` / `cost_true`, GR lines 2258–2262) — Zero relaxed duality gap forces coupling Fenchel defect $= 0$ $\mu$-a.e., hence $\tilde{\alpha} := \max(\alpha, f(\cdot, 0)) = f(\cdot, m)$ $\mu$-a.e. (`solitem3` upper bound once combined with subsolution property).
  3. `zero_gap_identifies_flux_and_weighted_gradient` (`eq:lim_zero`, `drift_true`, `solitem4`, GR lines 2116–2156, 2264–2282) — Zero relaxed duality gap forces Hamiltonian–flux defect $= 0$ $\mu$-a.e., hence $w = -m \bullet dH(\cdot, \nabla u)$ $\mu$-a.e. (`solitem1` drift identification) and $m \|\nabla u\|^r \in L^1(\mu)$ (`solitem4`).
  4. `nonneg_defect_measure_vanishes_on_density_support` (`u:HJ-contact` / `solitem2`, GR lines 2150–2162) — If $\nu := \tilde{\alpha}\,\mu - (-\partial_t u + H(\cdot, \nabla u))$ is a nonnegative Radon/signed distribution whose total pairing against $m$ vanishes (from zero duality gap), then the density of $\nu$ vanishes $m\,\mu$-a.e., yielding $-\partial_t u + H(z, \nabla u) = f(z, m)$ $m\,\mu$-a.e.
  5. `weak_solution_minimizes_relaxed_and_dual` (`reverse`, GR lines 2164–2220) — Converse theorem: any weak potential-MFG solution admitting recovery sequences has zero relaxed duality gap and minimizes both $\mathcal{J}_{\mathrm{rel}}$ and $\mathcal{J}_{\mathrm{dual}}$.

### Group P4 — Dual Problem Reformulation, Attainment, and Density/Flux Uniqueness (4 theorems)
- **Book chapter:** `MFG/Potential` (`lean/MFG/Potential/DualExistence.lean`)
- **Prerequisites:** Group P1, `AnalysisBase/Convex/{FenchelRockafellar,Optimality,AffineConstraint}.lean`, `AnalysisBase/FunctionalAnalysis/SignedRiesz.lean`, `GR_VARIATIONAL_PLAN.md` G5–G9
- **Theorems:**
  1. `dual_terminal_trace_eq_reference_shift` (`remark35` / `eq:seconda`, GR lines 942–968) — Given any `uBar : C1PeriodicTest d` with `uBar.toCylinder (T, ·) = uT`, the terminal pairing $\int_{\mathbb{T}^d} u_T m_T$ equals $\int_{\mathbb{T}^d} m_0 \bar{u}(0, \cdot) + \iint_{(0, T) \times \mathbb{T}^d} (m \partial_t \bar{u} + \langle w, \nabla_x \bar{u}\rangle)$, allowing $\mathcal{J}_{\mathrm{dual}}(m, w)$ to be defined on weak solutions of $\partial_t m + \operatorname{div}_x w = 0$ tested only against `φ.VanishesAt T` (without assuming an $L^1$ terminal trace $m_T$).
  2. `dual_minimizer_unique_of_strict_convex` (`dualityB` + `prop_regM`, GR lines 1232–1251, 1308–1331) — On any convex subset of density–flux pairs, strict convexity of $m \mapsto F(z, m)$ on $[0, \infty)$ and strict convexity of $p \mapsto H^*(z, p)$ force uniqueness a.e. of any finite-action dual minimizer $(m, w)$ (`m₁ =ᵐ m₂` and `w₁ =ᵐ w₂`).
  3. `periodic_fenchel_rockafellar_strong_duality` (`duality` / `dualityA` + `prop_regM` on `[0, T] × 𝕋^d`, GR lines 987–1231, 1255–1307) — Fenchel–Rockafellar strong duality on the periodic cylinder with initial datum $m_0 \in L^1(\mathbb{T}^d)$, $m_0 \ge 0$, and terminal cost $u_T \in C^1(\mathbb{T}^d)$: $\min_{(m, w) \in \mathcal{M}_{\mathrm{per}}(m_0)} \mathcal{J}_{\mathrm{dual}}(m, w) = -\inf_{v \in \mathcal{C}_{\mathrm{per}}(u_T)} \mathcal{J}_{\mathrm{primal}}(v)$, attained at a unique $(m, w) \in L^q \times L^{\frac{qr}{qr-q+1}}$.
  4. `weak_potential_mfg_unique_density_and_flux` — Combining **P3.5** (`weak_solution_minimizes_relaxed_and_dual`) with **P4.2** (`dual_minimizer_unique_of_strict_convex`): any two weak potential-MFG solutions share the same density $m_1 =ᵐ m_2$ and momentum flux $w_1 =ᵐ w_2$ (and hence $\nabla u_1 = \nabla u_2$ $m$-a.e.).

### Group P5 — Periodic Cylinder Relaxation and Weak Potential-MFG Existence (3 theorems)
- **Book chapter:** `MFG/Potential` (`lean/MFG/Potential/PeriodicRelaxation.lean`)
- **Prerequisites:** Groups P3–P4, `AnalysisBase/Domains/{PeriodicConvolution,TorusSmoothing}.lean`, cylinder $BV$ compactness (`GR_DOMAIN_PLAN.md` D1–D2 adapted to `[0, T] × 𝕋^d`, where **no spatial boundary reflection is needed**)
- **Theorems:**
  1. `periodic_relaxed_subsolution_recovery_and_no_gap` (periodic counterpart of `lem:regularization` + `prop:primal_eq_relaxed`, GR lines 1425–1585, 1916–1993) — Spatial periodic convolution plus temporal mollification/shift approximates any periodic relaxed subsolution $(u, \alpha) \in \mathscr{K}_{\mathrm{per}}(u_T)$ by smooth periodic subsolutions, yielding $\inf_{\mathcal{C}_{\mathrm{per}}(u_T)} \mathcal{J}_{\mathrm{primal}} = \inf_{\mathscr{K}_{\mathrm{per}}(u_T)} \mathcal{J}_{\mathrm{rel}}$.
  2. `periodic_relaxed_minimizer_exists` (periodic counterpart of `pro:ex_relax`, GR lines 1785–1911) — Coercivity in $W^{1,1}$ / $BV((0, T) \times \mathbb{T}^d)$ and weak-$L^{q'}$ compactness of sources yield existence of a relaxed minimizer $(u, \alpha) \in \mathscr{K}_{\mathrm{per}}(u_T)$.
  3. `periodic_potential_mfg_weak_solution_exists` (periodic benchmark of Cardaliaguet–Graber 2015 / `thm:main` with $j = 0$ on $\mathbb{T}^d$) — Combining **P4.3**, **P5.1**, **P5.2**, and **P3.2–P3.4** produces a weak solution $(u, m)$ of the first-order potential MFG system on `(0, T) × 𝕋^d`.

### Group P6 — Time-Localized Energy Identity and Partial Value Uniqueness on $\{m > 0\}$ (3 theorems)
- **Book chapter:** `MFG/Potential` (`lean/MFG/Potential/PartialUniqueness.lean`; cross-referenced in `book/MFG/Uniqueness/`)
- **Prerequisites:** Groups P1, P3, P4, plus stability of relaxed subsolutions under `max u₁ u₂`
- **Theorems:**
  1. `localized_subcylinder_energy_eq` (`lem81` / `gen_dual_eq`, GR lines 2317–2367, with endpoint typo `GR-LOCAL-ENDPOINT` fixed) — If the subcylinder relaxed energy inequality holds on $[0, t_1]$, $[t_1, t_2]$, and $[t_2, T]$ and global equality holds on $[0, T]$, then equality holds on $[t_1, t_2]$.
  2. `ordered_minimizers_eq_ae_on_pos_density` (`u:ordered-uniqueness`, GR lines 2380–2425) — If two relaxed primal minimizers satisfy $u_1 \le u_2$ a.e. and share the dual minimizer $(m, w)$, then $\nabla u_1 = \nabla u_2$ $m$-a.e. and the localized energy identity forces $u_1 = u_2$ a.e. on $\{m > 0\}$.
  3. `relaxed_minimizers_eq_ae_on_pos_density` (`uniq_var3`, GR lines 2374–2443) — Under sup-closure $(u_1, \alpha_1), (u_2, \alpha_2) \in \mathscr{K} \implies (\max(u_1, u_2), \max(\alpha_1, \alpha_2)) \in \mathscr{K}$, convexity of $F^*$ makes $\max(u_1, u_2)$ a relaxed minimizer dominating both $u_1$ and $u_2$, so **P6.2** yields $u_1 = u_2$ a.e. on $\{m > 0\}$.

### 4.1 Dependency graph and `Papers/GomesRicciardi2026` instantiation

```
AnalysisBase/Convex (main + GR_VARIATIONAL_PLAN G5–G10)
        │
        ▼
  Group P1 (Defect.lean) ──────────────────────┐
        │                                      │
        ├──────────────────────┐               ▼
        ▼                      ▼         Group P3 (WeakDuality.lean)
  Group P2               Group P4              │
  (ClassicalOptimality)  (DualExistence) ◄─────┤
                               │               │
                               ├───────────────┴──────────────┐
                               ▼                              ▼
                         Group P5                       Group P6
                         (PeriodicRelaxation)           (PartialUniqueness)
                                                              │
                                                              ▼
                         examples/GomesRicciardi2026 (imports P1, P3, P4.2, P6
                         + GR_DOMAIN_PLAN reflection/trace mollification
                         to prove thm:main and thm:mainalt without duplication)
```

---

## 5. Imprecisions and Convention Checks in the Sources (For Owner Review)

Following `AGENTS.md` and `TASK.md`, all mathematical imprecisions, unstated regularity hypotheses, and convention mismatches noticed in the source `.tex` files are stated neutrally below, together with how our planned Lean statements address them cleanly.

### 5.1 Primary source: `GomesRicciardi2026/final_version.tex`

1. **`GR-CLASSICAL-VACUUM` (`pro_1promfg`, lines 851–898, specifically line 889):**
   - *Source text:* Proposition `pro_1promfg` states without a positivity hypothesis `m > 0` that a smooth primal minimizer $u \in C^2(Q_T) \cap C^1(\overline{Q}_T)$ with $m := (F^*)'(t, x, -\partial_t u + H(t, x, Du))$ satisfies the classical equality $-\partial_t u + H(t, x, Du) = f(t, x, m)$ everywhere.
   - *Mathematical check:* Because $F(t, x, m) = +\infty$ for $m < 0$, $s \mapsto F^*(t, x, s)$ is identically $0$ on $(-\infty, f(t, x, 0)]$. Although $s \mapsto F^*(t, x, s)$ *is* $C^1(\mathbb{R})$ across the threshold $s = f(t, x, 0)$ (both one-sided derivatives vanish), $(F^*)'(t, x, s) = 0$ inverts only to $s \le f(t, x, 0)$, not $s = f(t, x, 0)$.
   - *Resolution in **P2.3**:* `cylinder_smooth_primal_minimizer_euler_lagrange` states the exact complementarity relation `-u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z (m z) ∧ (0 < m z → -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z))`, which is true unconditionally and immediately implies classical equality wherever $m > 0$.
2. **`GR-FSTAR-STRICT` (lines 891–894 and 1110–1115):**
   - *Source text:* Refers to $s \mapsto F^*(t, x, s)$ as strictly convex on $\mathbb{R}$.
   - *Mathematical check:* $F^*(t, x, s) = 0$ on $(-\infty, f(t, x, 0)]$, so it is flat below $f(t, x, 0)$ and strictly convex only on $[f(t, x, 0), \infty)$. Uniqueness in the paper actually uses strict convexity of $m \mapsto F(t, x, m)$ on $[0, \infty)$ (`ass:main5`) and strict convexity of $p \mapsto H^*(t, x, p)$ (from local $C^1$ smoothness of $H$ in $p$), not global strict convexity of $F^*$.
   - *Resolution:* Groups P1, P3, and P4 never assume global strict convexity of $F^*$; **P1.1–P1.2** use `StrictMonoOn f (Ici 0)` directly.
3. **`GR-CONJ-DOMAIN` (`eq:Fstar`, line 827):**
   - *Source text:* Displays $F^*(t, x, s) = \sup_{m \ge 0} \{s m - F(t, x, m)\}$ alongside $F(t, x, m) = \int_0^m f(t, x, \tau)\,d\tau$ without always repeating the $+\infty$ extension on $(-\infty, 0)$.
   - *Resolution:* `halfLineExtend F` explicitly sets values to `⊤` for $m < 0$, so `AnalysisBase.Convex.conjugate (halfLineExtend F)` equals $\sup_{m \ge 0} \{s m - F(m)\}$ definitionally.
4. **`GR-PERSPECTIVE` (`eq:Hstar` line 825 vs `eq:defPhi` line 935):**
   - *Source text:* Defines $H^*(t, x, q) = \sup_{p \in \mathbb{R}^d} \{-p \cdot q - H(t, x, p)\}$ (with a minus sign!) and $\Phi(t, x, m, w) = m H^*(t, x, w / m)$ for $m > 0$.
   - *Convention check:* Relative to the standard Fenchel conjugate $L(v) = \sup_p \{\langle v, p\rangle - H(p)\} = \text{conjugate } H (\text{innerSL } \mathbb{R}\ v)$, GR's $H^*(q)$ equals $L(-q)$, so $\Phi(m, w) = m L(-w / m)$. Both `GR_VARIATIONAL_PLAN.md` Group G5 and `PotentialPlanScratch.lean` encode `perspective L m w = (m : EReal) * L (-m⁻¹ • w)`, matching GR's flux convention $\partial_t m + \operatorname{div}_x w = 0$ with $w = -m \nabla_p H(\cdot, \nabla u)$ on the nose.
5. **`GR-TERMINAL-TRACE` & `GR-DUAL-SCOPE` (`eq:dual` line 821, `eq:dual_intro` line 943, `remark35` / `eq:seconda` lines 942–968):**
   - *Source text:* Writes $\int_\Omega u_T(x) m(T, x)\,dx$ in `eq:dual` before proving a terminal trace for general $(m, w) \in \mathcal{M}(m_0, j)$, then replaces it in `remark35` / `eq:seconda` via a smooth extension $\bar{u}$ of $u_T$ using $u_T \in C^2(\overline{\Omega})$ (`ass:main7`). Also switches between unconstrained $(m, w) \in L^1 \times L^1$ (`dualityA`) and continuity-constrained $(m, w) \in \mathcal{M}(m_0, j)$ (`duality`).
   - *Resolution:* In **P2.1–P2.2**, $m_T$ is an explicit integrable function so terminal complementarity $m_T (u_T - u(T, \cdot)) \ge 0$ is transparent; in **P4.1** (`dual_terminal_trace_eq_reference_shift`), equivalence with the $m_T$-free `uBar`-shifted functional is proved explicitly; and **P4.3** uses the constrained formulation on $\mathcal{M}_{\mathrm{per}}(m_0)$ via `affine_constraint_conjugate`.
6. **`GR-DATA-CLOSURE`, `GR-EXTENDED-CODOMAIN`, `GR-SMOOTH-WITNESS`, `GR-FINITE-ACTION` (lines 987–1150, 1255–1331):**
   - *Checks:* Continuity of $(t, x) \mapsto F^*(t, x, \phi_0(t, x))$ on $\overline{Q}_T$ requires joint continuity of $(t, x, m) \mapsto f(t, x, m)$ (`ass:main4`); dual functionals take values in `EReal` (`(-∞, +∞]`); qualification in `duality` uses the trivial feasible witness $\bar{\phi}_0 \equiv C_0$, $\bar{\phi}_1 \equiv 0$; and strict convexity in `dualityB` applies on finite-action pairs (`perspective < ⊤`, $F(m)$ integrable). All four are already handled in `GR_VARIATIONAL_PLAN.md` G6–G9 and carried into Group P4.
7. **`GR-SOURCE-NORMALIZATION` (`u:fenchel-cost`, lines 2258–2262) & `GR-COMMON-RECOVERY` (lines 2000–2160):**
   - *Source text:* Replaces $\alpha$ by $\tilde{\alpha} = \max(\alpha, f(\cdot, 0))$ inside the proof of `thm:main` because $F^*(\alpha) = F^*(\tilde{\alpha})$ and $\alpha \le \tilde{\alpha}$ preserves $-\partial_t u + H(\cdot, \nabla u) \le \tilde{\alpha}$; also simultaneously passes to the limit in both $\mathscr{K}$ and $m |\nabla u_\varepsilon - \nabla u|^r \to 0$ along a single mollified sequence.
   - *Resolution:* **P1.2** (`clipped_source_preserves_conjugate_and_identifies_coupling`) isolates the source-clipping lemma cleanly, and **P3** hypotheses assume a single joint recovery sequence $(u_n, g_n, \alpha_n)$ (verified once in **P5.1** for $\mathbb{T}^d$ and once in `lem:regularization`/`lem:regularization2` for inflow domains).
8. **`GR-SOBOLEV-EXPONENT` (`def:weaksol` line 495 vs `pro:ex_relax` lines 1860–1875):**
   - *Source text:* Line 495 defines the global integrability exponent $p_1 := \frac{N + r}{N}$ for $u \in BV(Q_T) \cap L^{p_1}(Q_T)$ on $Q_T \subset \mathbb{R}^{N+1}$, while lines 1860–1875 cite the spatial Sobolev exponent $\frac{N}{N-1}$ when applying $BV(Q_T)$ embedding on the $(N+1)$-dimensional cylinder $Q_T$.
   - *Mathematical check (important for owner decision before challenge creation):* On $Q_T \subset \mathbb{R}^{N+1}$ ($N \ge 1$), global $BV(Q_T)$ control embeds $u$ globally into $L^{\frac{N+1}{N}}(Q_T)$ (and compactly into $L^p(Q_T)$ for $1 \le p < \frac{N+1}{N}$). When $r > 1$, $\frac{N + r}{N} > \frac{N + 1}{N}$: that higher parabolic/anisotropic exponent holds **globally on $(0, T) \times \mathbb{T}^d$** (where $\nabla_x u \in L^r((0, T) \times \mathbb{T}^d)$ is global, Group P5) and **locally inside $Q_T$** (where $\nabla_x u \in L^r_{\mathrm{loc}}(Q_T)$), whereas up to $\partial\Omega$ in `examples/GomesRicciardi2026` global $BV(Q_T)$ alone gives $L^{\frac{N+1}{N}}(Q_T)$ unless $\nabla_x u \in L^r(Q_T)$ is controlled globally or `solitem` states $u \in BV(Q_T) \cap L^{\frac{N+1}{N}}(Q_T) \cap L^{\frac{N+r}{N}}_{\mathrm{loc}}(Q_T)$.
9. **`GR-LOCAL-ENDPOINT` (`lem81` / `gen_dual_eq`, line 2324) & `GR-AE-TIME` (lines 2317–2443):**
   - *Source text:* Line 2324 writes $m(t_2, x) u(t_1, x)$ in one boundary integral where $m(t_2, x) u(t_2, x)$ is intended; §7 also evaluates $BV$ slices $u(t_1, \cdot), u(t_2, \cdot)$ on good time slices outside a null set.
   - *Resolution in **P6.1–P6.3**:* Uses `m(t₂, x) u(t₂, x)` and quantifies subcylinder endpoints over good time slices `(t₁, t₂)` off a Lebesgue-null set in `(0, T)`.
10. **`GR-EXAMPLE` (Section 2.2 motivation example) & `GR-EDITORIAL` (`ass:main5b` duplicate label):**
    - *Checks:* Section 2.2's quadratic motivation example has $q' = 2$, $r = 2$, so $r > q' = 2$ is strict while equality $r = 2 = q'$ falls under `ass:main5b` rather than `ass:main5`; `ass:main5b` also carries minor LaTeX duplicate-label / symbol typos in the `.tex` source, none of which affect the mathematical statements once `ass:main5` ($r \ge q'$ or $r > q'$ per owner preference) is written explicitly in Lean.

### 5.2 Secondary sources checked in Section 1.3

11. **`FGT-OP-REGULARITY` (`FerreiraGomesTada2021/FGT_Jan2020.tex`, line 151 vs model $g = m^r$):**
    - Line 151 states $g \in C^1([0, \infty) \times \mathbb{R})$ in the general setup of `\eqref{OP}`, whereas the model power $g(m) = m^r$ with $0 < r < 1$ fails $C^1$ at $m = 0$ (though its primitive $G(m) = \frac{1}{r+1} m^{r+1}$ *is* $C^1([0, \infty))$!). Does not affect `MFG/Potential`, and recorded for `examples/FerreiraGomesTada2021`.
12. **`GU-EXCLUDED-APPENDIX` (`GomesUcer2026/appendices.tex`):**
    - Unincluded draft file in `literature/papers/GomesUcer2026/` containing an incomplete duality remark; excluded from `MFG/Potential` and `examples/GomesUcer2026`.
