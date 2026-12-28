# Plan: Monotone Weak Solutions and Variational Inequalities for Mean-Field Games

This document plans the shared library theory of weak solutions of mean-field games (MFG) via monotone operators and variational inequalities across `AnalysisBase/Monotone`, `MFG/Systems`, and `MFG/Weak`, factoring out the arguments repeated in:

1. **FGU** — Ferreira, Gomes, Üçer (`FerreiraGomesUcer2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), stationary discounted first-order MFG on $\mathbb{T}^d$ under simple-power, congestion, and weak-power growth.
2. **GU** — Gomes, Üçer (`GomesUcer2026`, `literature/papers/GomesUcer2026/main.tex`), time-dependent first-order MFG on $Q = (0, T) \times \mathbb{T}^d$ with general $(p, m)$-coupled Hamiltonians and BV value functions.
3. **FGT** — Ferreira, Gomes, Tada (`FerreiraGomesTada2021`, `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`), time-dependent degenerate second-order and nonlocal MFG on $\Omega_T = (0, T) \times \mathbb{T}^d$.

---

## 1. What the Three Papers Need

Across all three papers, existence and weak-to-strong regularity follow the same five-step monotone-operator architecture:

| Component | FGU (`FGU-monotone_revised.tex`) | GU (`main.tex`) | FGT (`FGT_Jan2020.tex`) |
|---|---|---|---|
| **Ambient domain** | $\mathbb{T}^d$ | $Q = (0, T) \times \mathbb{T}^d$ | $\Omega_T = (0, T) \times \mathbb{T}^d$ |
| **Solution pair** | $(m, u) \in L^1(\mathbb{T}^d) \times W^{1,1}(\mathbb{T}^d)$, $m \ge 0$ (lines 263, 288) | $(m, u) \in L^1(Q; \mathbb{R}_0^+) \times BV(Q)$ (line 244) | $(m, \tilde{u}) \in L^1(\Omega_T) \times L^\gamma(0, T; W^{1,\gamma}(\mathbb{T}^d))$, $m \ge 0$ (lines 376–380) |
| **Test space $D$ in weak VI** | $(\mu, \upsilon) \in L^\infty(\mathbb{T}^d) \times W^{1,\infty}(\mathbb{T}^d)$, $\operatorname{ess\,inf} \mu > 0$ (lines 302–303) | $(\mu, \upsilon) \in C(\overline{Q}; \mathbb{R}_0^+) \times C^1(\overline{Q})$, $\mu(0)=m_0$, $\upsilon(T)=u_T$ (lines 329–331) | $(\eta, v) \in \widehat{\mathcal{A}} \times \mathcal{B} \subset H^{2k}(\Omega_T)^2$, $\eta \ge 0$, $\eta(0)=m_0$, $\int_{\mathbb{T}^d}\eta\,dx=1$, $v(T)=u_T$ (lines 360–371, 381) |
| **Lasry–Lions monotonicity** | Pointwise coupled $(p, m) \mapsto (-H, m D_p H)$ on $\mathbb{R}^d \times \mathbb{R}^+$ + boundary limits $H(\cdot,\cdot,0), J(\cdot,\cdot,0)$ (lines 385–443) | Pointwise coupled $(p, m) \mapsto (-H, m D_p H)$ on $\mathbb{R}^d \times \mathbb{R}_0^+$ (lines 539–559) | Separable convex $H(x,p)$ + monotone coupling $g(m, h(m))$, stated as operator axiom `Hmono` on $\mathcal{A} \times \mathcal{B}$ (lines 780–795, 880–908) |
| **Skew linear differential cancellation** | Discount terms $-\upsilon(\mu - m) + \mu(\upsilon - u)$ cancel $-u_1 m_2 - u_2 m_1$ in $(A w_1 - A w_2)(w_1 - w_2)$ (lines 850–866) | Time + trace terms $(\upsilon_1 - \upsilon_2)_t(\mu_1 - \mu_2) - (\mu_1 - \mu_2)(\upsilon_1 - \upsilon_2)_t - m_0(\dots)$ cancel on $u_T + W_T^{1,\gamma}(Q)$ (lines 1474–1497) | Parabolic terms $(v_1 - v_2)_t(\eta_1 - \eta_2) + (\eta_1 - \eta_2)_t(v_1 - v_2)$ + spatial $a_{ij}$ terms integrate to $\ge 0$ under $\eta_i(0)=m_0$, $v_i(T)=u_T$ (lines 562–596, 2836–2864) |
| **Strong $\implies$ Weak** | HJ complementarity $u+H-V \le 0$, $m(u+H-V)=0$ + monotonicity + weak transport for $\varphi = \upsilon - u$ (lines 878–894) | Distributional HJ $-u_t + H \le 0$, $-u_t^{\mathrm{ac}}+H=0$ on $\{m>0\}$ + monotonicity + weak transport + singular/terminal inequality (lines 563–593) | Classical solution satisfies pre-IBP operator $F[m, u] = 0$, hence weak VI immediately; converse `ECS1` proves uniqueness (lines 2388–2423) |
| **Regularized VI & splitting** | $A_\varepsilon = A + \varepsilon R_{\bar{\beta},\bar{\gamma}}$ on $L_+^{\bar{\beta}} \times W^{1,\bar{\gamma}}$ (`defAepsi`, lines 925–933; `thm:strongAepsi`, lines 1046–1094; splitting `lem:strong.is.strong`, lines 1147–1186; energy test, lines 1205–1216); plus $H^\varepsilon$ infimal convolution in T3 (lines 1754–1779) | $A_\varepsilon = A + \varepsilon R_{\beta,\gamma}$ on $L^\beta(Q;\mathbb{R}_0^+) \times (u_T + W_T^{1,\gamma}(Q))$ (`defAepsi` & `prop:regularized-solutions`, lines 1500–1551; splitting `lem:strong-epsi`, lines 1553–1597) | High-order elliptic-in-$(t,x)$ perturbation $+\varepsilon(I + \sum_{|\beta|=2k}\partial_{t,x}^{2\beta})$ on $\mathcal{A} \times \mathcal{B}$ (`MP`/`DMPWS1`, lines 490–559; cone/subspace splitting `rmkmEL`, lines 600–640) |
| **Minty limit ($\varepsilon \to 0$)** | Same-space weak limit in $L^{\bar{\beta}} \times W^{1,\bar{\gamma}}$ for T1/T2 (lines 1275–1315, 1363–1379); operator-stabilizing $H^\varepsilon = H$ on bounded $(\mu, D\upsilon)$ in T3 (lines 1923–1990) | Coarser-space $L^\beta \times BV(Q)$ limit: Green IBP before $\varepsilon \to 0$, endpoint defect $(\mu(0)-m_0)(u(0)\,dx - du_0) = 0$ since $\mu(0)=m_0$, and $\varepsilon R = O(\varepsilon^{1-1/\gamma}) \to 0$ (`sec:minty`, lines 2042–2109) | Coarser-space $L^1 \times L^\gamma(W^{1,\gamma})$ limit after spatial-mean gauge shift $\tilde{u}_\varepsilon = u_\varepsilon - \langle u_\varepsilon \rangle(t)$ (`Equtu`, lines 2081–2154) and $\varepsilon L_{2k} = O(\sqrt{\varepsilon}) \to 0$ (`TOP`, lines 2158–2346) |
| **Weak $\implies$ Strong** | T1: direct cone/subspace test on $L_+^{\bar{\beta}} \times W^{1,\bar{\gamma}}$ (`lem:strong.is.strong`, lines 1147–1186). T2: restricted domain $K$ (`def-domainK`, lines 1326–1350) + minimal density corrections $\mu(x) = \inf\{\mu_0 \ge m(x) : \dots\}$, truncation $\max(\mu,\delta)$, and two-limit transport sandwich (`lem:weak.is.strong`, lines 1385–1566) | Enlarging test classes (`lem:mu-improved`, lines 2152–2220; `lem:upsilon-improved`, lines 2226–2602), half-residual minimal density correction (`lem:vi-gives-hjb`, lines 2608–2703), and convex-ray transport recovery (`lem:transport-tested-upsilon.minus.u`, lines 2743–2862) | Smooth/positive weak $\implies$ classical (`Elam1` & `ECS1`, lines 2352–2423: spatial divergence perturbation $\eta = m + \delta\varphi_{x_i} \in \widehat{\mathcal{A}}$ recovers HJ up to time gauge $\mu(t)$; shifting $u = \tilde{u} + \int_t^T \mu$ + testing $v = \tilde{u} + \delta\psi$ gives FP); distributional inequalities in model cases (`Pwsm1`, `Pwsu1`, lines 2488–2668) |

### Detailed Line Citations by Paper

1. **FGU (`FerreiraGomesUcer2025/FGU-monotone_revised.tex`):**
   - Definitions: system `smfg` (245–255), strong solution `def:strong` (`def:hjb-strong`, `def:transport-strong`, 261–277; sign remark `rmk:onDefStrong`, 278–282), weak solution `def:weak` / `def:weak-solution-concept` (286–304), main theorems `thm:main-simple.power.growth` (314–316), `thm:main-congestion.growth` (320–322), `thm:main-weak.power.growth` (327–329).
   - Structural hypotheses: boundary limits `(H2)` `a:Hat0` (385–396) and `(H3)` `a:mDpHat0` (398–414), Lasry–Lions monotonicity `onH.monotone` / `hmon` (420–430), convexity/antitonicity/boundary-extension remark `rmk:cxty` (432–443).
   - Abstract & coupled VI: `def:prelim` (784–796), `thm:monotone.abstract-weak` (801–830), `rmk:hemicontinuous-upgrade` (832–841), coupled operator $A$ and **Strong $\implies$ Weak** (`subs:solutions`, 846–894).
   - Simple-power & Minty limit: $A_\varepsilon$ (`defAepsi`, 925–933), coercivity `prop:coercAepsi` (939–988), hemicontinuity `lem:hemicont` (990–1044), regularized strong VI `thm:strongAepsi` (1046–1094), **Strong-VI $\implies$ Strong PDE** `lem:strong.is.strong` (1147–1186), energy test (1205–1216), Minty limit (1275–1315).
   - Congestion **Weak-VI $\implies$ Strong PDE**: restricted convex set $K$ (`def-domainK`, 1326–1350), weak VI `thm:weakAepsi.congestion` (1363–1379), `lem:weak.is.strong` (1385–1566: upward minimal correction 1425–1474, downward correction 1477–1512, two-limit transport sandwich 1515–1566).
   - Weak-growth Minty limit: infimal convolution monotonicity `lem:H.delta.monotone` (1754–1779), local stabilization `observation` (1923–1941), Minty passage to `def:weak` (1945–1990).

2. **GU (`GomesUcer2026/main.tex`):**
   - Definitions: system `mfg` (205–219), strong ("MFG-solution") `def.strong.sol` (`basic-integrability`, distributional HJ, `def:transport-strong`, trace $u(T)\le u_T$, `def:singular-and-terminal`, 243–282; motivation 284–305), weak ("VI-solution") `def.weak.sol` / `weak-sol` with extended integral in $(-\infty, +\infty]$ (328–346), main theorems `weak.exists` (352–367) and `weak.is.strong` (373–377).
   - Monotonicity & **Strong $\implies$ Weak**: `onH.monotone` / `hmon` (539–553), `rmk:cxty` (555–559), `strong.is.weak` (563–593).
   - Affine VI & regularization: `def:prelim` (1130–1140), `def:abstract-vi` (1145–1157), `rmk:hemicontinuous-upgrade` (1159–1162), `thm:monotone.abstract-weak` (1168–1185), operator `defA` on $K = L^\beta(Q;\mathbb{R}_0^+) \times (u_T + W_T^{1,\gamma}(Q))$ (1456–1498), regularized VI `defAepsi` & `prop:regularized-solutions` (1500–1551), **Strong-VI $\implies$ Regularized PDE** `lem:strong-epsi` (1553–1597).
   - Minty limit with BV traces: `sec:minty` (`variational-ineq-epsi` 2071–2079, Green limit & initial-defect cancellation `green-limit-argument` 2083–2109).
   - **Weak-VI $\implies$ Strong**: `lem:mu-improved` (2152–2220), `lem:upsilon-improved` (2226–2602), half-residual minimal density correction `lem:vi-gives-hjb` (2608–2703), full $L^\beta$ densities `full-test-functions` (2705–2741), convex-ray transport limit `lem:transport-tested-upsilon.minus.u` (2743–2786), `weak.is.strong` assembly (2789–2862).

3. **FGT (`FerreiraGomesTada2021/FGT_Jan2020.tex`):**
   - Definitions: degenerate/nonlocal system `OP` / `Highd1o` (262–288), test spaces $\mathcal{A}, \widehat{\mathcal{A}}, \mathcal{A}_0, \mathcal{B}, \mathcal{B}_0 \subset H^{2k}(\Omega_T)$ (360–371), pre-IBP weak solution `DOPWS1` / `DRF2` (374–422), main existence theorem `TOP` (428–431).
   - Regularized problem & splitting: `MP` / `HighdRP` with boundary conditions `BCum` (490–529), regularized weak solution `DMPWS1` (`(E2)` cone VI + `(E3)` subspace equality, 540–559), `rmk:intparts` (562–596), complementarity `rmkmEL` (600–640), regularized existence `MT` (642–644).
   - Monotonicity & Minty limit: coupling monotonicity `gint` (780–795), operator monotonicity `Hmono` (880–908), mean-zero shift `Defutild` (1902–1906), weak convergence `WCWS1` (1910–1937), mass conservation `PAm` (1981–2003), regularized monotonicity `MORF` (2008–2077), gauge invariance `Equtu` (2081–2154), Minty passage `Proof of Theorem TOP` (2158–2346).
   - Weak-to-classical & extensions: `Elam1` (2352–2383), `ECS1` (2388–2423), distributional inequalities `Pwsm1` (2488–2518) and `Pwsu1` (2533–2668), density-constrained/congestion formulations `dwsfr1`, `frtm1`, `dwsfr2` (2736–2915, 3275–3305).

---

## 2. What Mathlib, `lean/`, Unlanded Work, and Read-Only Siblings Already Have

### 2.1 Pinned Mathlib (`v4.35.0`, `.lake/packages/mathlib`)
- **Dual pairings, cones, and submodules:** `StrongDual`, `Submodule`, `Convex`, `ConvexCone`, `PointedCone`.
- **Order & filter limits:** `Filter.Tendsto`, `le_of_tendsto`, `le_of_tendsto_of_tendsto`, `csInf_le`, `le_csInf`, `AntitoneOn`, `MonotoneOn`, `ConvexOn`.
- **Measure & integration:** `MeasureTheory.Integrable`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_prod`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.continuousOn_of_dominated`, `MeasureTheory.ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite`, `ContinuousLinearMap.lpPairing`.

### 2.2 Project `lean/` on Worker Baseline (`5577fde`)
- `AnalysisBase.Spec.Monotone.Basic`: `IsMonotoneOperator`, `IsCoerciveOperator`, `IsHemicontinuousOperator`.
- `AnalysisBase.Monotone.VariationalInequality`: `exists_weak_vi` (Debrunner–Flor weak VI on closed convex $D$), `strong_vi_of_weak_vi` (Minty's ray upgrade), `exists_strong_vi` (coercive unbounded strong VI).
- `AnalysisBase.Monotone.Stampacchia`: `existsUnique_stampacchia`.
- `AnalysisBase.FunctionalAnalysis.WeakCompactness` & `Mazur`: `reflexive_prod`, `reflexive_of_isClosed`, `exists_subseq_weakly_tendsto_of_reflexive`, `exists_tendsto_convexHull_tail_of_weakly_tendsto`.
- `AnalysisBase.Sobolev`: `Torus.W1p`, `Torus.TorusDensity`, `Torus.TorusPoincare`, `Torus.TorusLattice`, `Cylinder.SobolevGraph`, `Cylinder.CylinderGreen`, `Cylinder.CylinderTraceTheorem` (`sliceTrace`, `initialTrace`, `terminalTrace`, `terminalDataAffineSubspace`).
- `lean/MFG/`: empty placeholder (`.gitkeep` only).

### 2.3 Newer `main` Commits Landed After `5577fde` (Do Not Re-Propose)
- `AnalysisBase.Monotone.AffineVariationalInequality`: `exists_strong_vi_affine` (translation of VI onto $u_0 + K_0$), `isCoerciveOperator_of_rpow_lower_bound`.
- `AnalysisBase.Monotone.OperatorCalculus`: `IsMonotoneOperator.{mono,add,smul,add_smul_coercive}`, `IsHemicontinuousOperator.{mono,add,smul}`, `isHemicontinuousOperator_of_continuousOn`, `IsCoerciveOperator.{add_monotone,smul}`, `isCoerciveOperator_of_isBounded`, `exists_strong_vi_regularized`.
- `AnalysisBase.Monotone.Pullback`: `IsMonotoneOperator.{pullback,sum}`, `IsHemicontinuousOperator.{pullback,sum}`, `isCoerciveOperator_of_power_lower_bound`.
- `AnalysisBase.Monotone.PowerMap`: `powerMap`, `norm_powerMap`, `inner_powerMap_self`, `inner_powerMap_sub_ge`, `inner_powerMap_sub_nonneg`, `inner_powerMap_sub_eq_zero_iff`, `continuous_powerMap`, `abs_inner_powerMap_le_young`.
- `AnalysisBase.Monotone.VanishingRegularization`: `weak_vi_of_strong_vi`, `IsMonotoneOperator.add_smul`, `weak_vi_of_regularized_weak_vi`, `weak_vi_on_testSet_of_regularized_weak_vi`, `weak_vi_of_regularized_strong_vi`, `exists_weak_vi_of_regularized_strong_vi`, `exists_strong_vi_of_regularized_strong_vi` (handles same-space weak convergence $u_n \rightharpoonup u_0$ in $X$ with bounded $u_n$ and fixed $A$).
- `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/`: paper-local implementations of FGU SimplePower and Congestion (`Spec/Definitions.lean`, `SimplePower/{Convexity,StrongProperty,Limit}.lean`, `Congestion/{Correction,HJInequality,HJEquality,Transport}.lean`). These currently live inside `examples/FerreiraGomesUcer2025/` and are not yet factored into `MFG/Systems` or `MFG/Weak`.

### 2.4 Unlanded Delegated Clones
- `GU-HAMILTONIAN-BOUNDS` (`lean/MFG/Systems/HamiltonianBounds.lean`): `MFG.Systems.antitone_convex_of_coupled_monotone`, `MFG.Systems.upper_bound_of_gradient_growth`, `MFG.Systems.lagrangian_lower_bound` (for Hamiltonians defined on $\mathbb{R}^d \times [0, \infty)$; does not yet cover FGU's positive-density domain $(0, \infty)$ with boundary limits `Hext`/`J` or FGT's separable $H_0(p) - g$ structure).

### 2.5 Read-Only Siblings (Reference Only; `MFG` Never Imports External Repos Directly)
- `<sibling folders>/stationary MFG/StationaryMFG/`: `Hamiltonian/Monotone.lean`, `Monotone/AbstractWeak.lean`, `Theorems/SimplePower/*`, `Theorems/Congestion/{WeakIsStrong,PaperAbstractHJB,PaperHJBComplement,PaperAbstractTransport}.lean`, `Theorems/InfimalConvolution/{Monotone,LimitPassage,PaperMain}.lean`.
- `<sibling folders>/WeakStrongUniqueness/WeakStrongMFG/`: `Stationary/{Defs,Uniqueness}.lean` (`IsStrongSolution_S`, `IsWeakSolution_S`, IBP bridge `IsWeakSolution_S.E4`), `TimeDependent/{Defs,Uniqueness}.lean`, `Quadratic/Minty.lean`.

### 2.6 Summary of the Remaining Library Gap
Even with `VanishingRegularization.lean` on `main`, four shared mechanisms are still missing from `AnalysisBase/Monotone`, `MFG/Systems`, and `MFG/Weak`:
1. **Product cone $\times$ affine-subspace VI splitting** (`AnalysisBase/Monotone`): extracting cone complementarity $\ell(\eta, 0) \ge 0$, $\ell(m, 0) = 0$, subspace Euler–Lagrange equality $\ell(0, \varphi) = 0$, and the coupled energy identity $\ell(m, u - u_b) = 0$ from any strong VI on $K_1 \times (u_b + W_0)$.
2. **Coarser-space / stabilizing-operator Minty limit & convex-ray variation** (`AnalysisBase/Monotone`): `VanishingRegularization.lean` requires $u_n \rightharpoonup u_0$ in the *same* Banach space $X$ with fixed $A$ and bounded $\|u_n\|_X$, which fails in GU ($u_\varepsilon$ bounded in $BV(Q)$, $\varepsilon \|u_\varepsilon\|_{W^{1,\gamma}}^\gamma \le C$, endpoint trace defect), FGT ($\sqrt{\varepsilon}\|(m_\varepsilon, u_\varepsilon)\|_{H^{2k}} \le C$, weak convergence of $(m_\varepsilon, \tilde{u}_\varepsilon)$ in $L^1 \times L^\gamma(W^{1,\gamma})$), and FGU T3 ($A_{H^{\varepsilon_n}}$ varies with $n$ and stabilizes locally on each test).
3. **Separable-to-Lasry–Lions & boundary-extension algebra** (`MFG/Systems`): connecting FGT's separable $H_0(p) - g$ to coupled Lasry–Lions monotonicity and extending positive-density monotonicity to $m = 0$.
4. **Measure-generic `Strong ⇒ Weak`, gauge-shift invariance, and `Weak ⇒ Strong` density-correction / two-limit transport calculus** (`MFG/Weak`).

---

## 3. Proposed Exact Lean 4 Statements for the First Useful Groups

All 10 declarations below (covering **Group 1** in `AnalysisBase.Monotone` and **Group 2** in `MFG.Systems` / `MFG.Weak`) were compiled with `sorry` against the pinned Mathlib (`v4.35.0`) and `AnalysisBase.Spec.Monotone.Basic` in `~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/WeakMfgPlanScratch.lean` with `autoImplicit = false`, `relaxedAutoImplicit = false`, and `linter.mathlibStandardSet = true` (zero errors, zero linter warnings).

### Setting Choices (`plan.md` §14) & Specification Note
- **Group 1 (`AnalysisBase.Monotone`)** uses general real normed spaces `X₁`, `X₂`, `X` because no spatial geometry enters and three distinct Banach/Hilbert product spaces instantiate it (`L^{\bar{\beta}} \times W^{1,\bar{\gamma}}` in FGU, `L^\beta(Q) \times W^{1,\gamma}(Q)` in GU, and `H^{2k}(\Omega_T)^2` in FGT).
- **Group 2 (`MFG.Systems` / `MFG.Weak`)** uses `EuclideanSpace ℝ (Fin d)` for momentum $p \in \mathbb{R}^d$ (matching `GU-HAMILTONIAN-BOUNDS` and `plan.md` §14) and a general `Measure Ω` / product `μ_T.prod μ_X` so torus (`torusMeasure d`), unit-cube, and cylinder (`cylinderMeasure d T`) domains share a single theorem without coordinate conversions.
- **No new `Spec/` definitions are required** to state or prove Groups 1–5. If desired later for conciseness across paper specs, a predicate `MFG.Systems.IsLasryLionsMonotone` could be proposed for **owner approval** in `lean/MFG/Spec/Systems/Basic.lean`; all statements below avoid unapproved definitions by writing readable hypotheses directly.

### Mathematical Formulations (Groups 1 & 2)

1. **`cone_complementarity_of_prod_vi`:** If $K_1 \subseteq X_1$ is a pointed convex cone ($0 \in K_1$, closed under addition and $\mathbb{R}_{\ge 0}$-scaling), $(m, u) \in K_1 \times K_2$, and $\ell \in (X_1 \times X_2)^*$ satisfies $\ell((\mu, v) - (m, u)) \ge 0$ for all $(\mu, v) \in K_1 \times K_2$, then $\ell(\eta, 0) \ge 0$ for all $\eta \in K_1$ and $\ell(m, 0) = 0$.
2. **`subspace_eq_zero_of_prod_vi`:** If $m \in K_1$, $u - u_b \in W_0$ for a subspace $W_0 \le X_2$, and $\ell((\mu, v) - (m, u)) \ge 0$ for all $\mu \in K_1$ and $v \in u_b + W_0$, then $\ell(0, \varphi) = 0$ for all $\varphi \in W_0$.
3. **`energy_eq_zero_of_prod_vi`:** Under both hypotheses above, $\ell(m, u - u_b) = 0$.
4. **`minty_limit_of_monotone_perturbation`:** If $A_n$ is monotone on $K_n$, $u_n \in K_n$ eventually solves $\langle A_n(u_n), v - u_n \rangle \ge 0$ on $K_n$, $w$ eventually lies in $K_n$, and $\langle A_n(w), w - u_n \rangle = \Phi_n + e_n$ eventually with $\Phi_n \to L$ and $e_n \to 0$, then $L \ge 0$.
5. **`directional_nonneg_of_segment_vi`:** If $F(x, \cdot)$ is positively homogeneous along rays, $F((1-t)u + tv, (1-t)u + tv - u) \ge 0$ for $t \in (0, 1]$, and $t \mapsto F((1-t)u + tv, v - u)$ tends to $F(u, v - u)$ as $t \to 0^+$, then $F(u, v - u) \ge 0$.
6. **`lasryLions_of_convex_sub_monotone`:** If $H_0(p) + \langle G(p), q - p \rangle \le H_0(q)$ on $\mathbb{R}^d$ and $(g_1 - g_2)(m_1 - m_2) \ge 0$ for $m_1, m_2 \ge 0$, then $(-(H_0(p_1)-g_1) + (H_0(p_2)-g_2))(m_1 - m_2) + \langle m_1 G(p_1) - m_2 G(p_2), p_1 - p_2 \rangle \ge 0$ (via the Bregman identity $\sum_{i \ne j} m_i (H_0(p_j) - H_0(p_i) - \langle G(p_i), p_j - p_i \rangle) \ge 0$).
7. **`lasryLions_boundary_extension_left`:** Right-hand continuity $H(p_1, m) \to H_0$ and $m G(p_1, m) \to J_0$ as $m \to 0^+$ extends Lasry–Lions monotonicity from $(0, \infty)$ to $m_1 = 0$.
8. **`pointwise_strong_to_weak_lower_bound`:** From $m, \mu \ge 0$, $H_p \le r$, $m(r - H_p) = 0$, and Lasry–Lions monotonicity between $(q, \mu)$ and $(p, m)$, one has $(s - r)(\mu - m) + \langle J_p, q - p \rangle \le (s - H_q)(\mu - m) + \langle \mu G_q, q - p \rangle$.
9. **`strong_implies_weak_integral_ineq`:** Integrating (8) against any measure $\nu$ with explicit `Integrable` witnesses and scalar boundary/singular term $B$ transfers $0 \le \int [(s-r)(\mu-m) + \langle J_p, q-p\rangle]\,d\nu + B$ to $0 \le \int [(s-H_q)(\mu-m) + \langle \mu G_q, q-p\rangle]\,d\nu + B$.
10. **`weak_pairing_gauge_invariant_of_zero_spatial_integral`:** If $\int_X \mathrm{fp}(t, x)\,d\mu_X = 0$ for $\mu_T$-a.e. $t$, shifting $u(t, x) \mapsto u(t, x) - c(t)$ leaves $\int_{T \times X} [\mathrm{hj}\cdot(\eta - m) + \mathrm{fp}\cdot(v - u)]\,d(\mu_T \otimes \mu_X)$ unchanged.

### Compiled Lean 4 Signatures

```lean
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.mathlibStandardSet true

open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

namespace AnalysisBase.Monotone

theorem cone_complementarity_of_prod_vi
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} (hK₁_zero : (0 : X₁) ∈ K₁)
    (hK₁_add : ∀ ⦃η₁⦄, η₁ ∈ K₁ → ∀ ⦃η₂⦄, η₂ ∈ K₁ → η₁ + η₂ ∈ K₁)
    (hK₁_smul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃η⦄, η ∈ K₁ → c • η ∈ K₁)
    {K₂ : Set X₂} {m : X₁} {u : X₂} (hm : m ∈ K₁) (hu : u ∈ K₂)
    (ℓ : StrongDual ℝ (X₁ × X₂))
    (hvi : ∀ ⦃μ⦄, μ ∈ K₁ → ∀ ⦃v⦄, v ∈ K₂ → 0 ≤ ℓ ((μ, v) - (m, u))) :
    (∀ η ∈ K₁, 0 ≤ ℓ (η, 0)) ∧ ℓ (m, 0) = 0 := by
  sorry

theorem subspace_eq_zero_of_prod_vi
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} {W₀ : Submodule ℝ X₂} {u_b : X₂}
    {m : X₁} {u : X₂} (hm : m ∈ K₁) (hu : u - u_b ∈ W₀)
    (ℓ : StrongDual ℝ (X₁ × X₂))
    (hvi : ∀ ⦃μ⦄, μ ∈ K₁ → ∀ ⦃v : X₂⦄, v - u_b ∈ W₀ → 0 ≤ ℓ ((μ, v) - (m, u))) :
    ∀ φ ∈ W₀, ℓ (0, φ) = 0 := by
  sorry

theorem energy_eq_zero_of_prod_vi
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} (hK₁_zero : (0 : X₁) ∈ K₁)
    (hK₁_add : ∀ ⦃η₁⦄, η₁ ∈ K₁ → ∀ ⦃η₂⦄, η₂ ∈ K₁ → η₁ + η₂ ∈ K₁)
    (hK₁_smul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃η⦄, η ∈ K₁ → c • η ∈ K₁)
    {W₀ : Submodule ℝ X₂} {u_b : X₂}
    {m : X₁} {u : X₂} (hm : m ∈ K₁) (hu : u - u_b ∈ W₀)
    (ℓ : StrongDual ℝ (X₁ × X₂))
    (hvi : ∀ ⦃μ⦄, μ ∈ K₁ → ∀ ⦃v : X₂⦄, v - u_b ∈ W₀ → 0 ≤ ℓ ((μ, v) - (m, u))) :
    ℓ (m, u - u_b) = 0 := by
  sorry

theorem minty_limit_of_monotone_perturbation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → Set X} {A : ℕ → X → StrongDual ℝ X}
    (hmono : ∀ᶠ n in atTop, IsMonotoneOperator (K n) (A n))
    {u : ℕ → X} (hu_mem : ∀ᶠ n in atTop, u n ∈ K n)
    (hvi : ∀ᶠ n in atTop, ∀ v ∈ K n, 0 ≤ A n (u n) (v - u n))
    {w : X} (hw_mem : ∀ᶠ n in atTop, w ∈ K n)
    {Φ e : ℕ → ℝ} {L : ℝ}
    (hsplit : ∀ᶠ n in atTop, A n w (w - u n) = Φ n + e n)
    (hΦ : Tendsto Φ atTop (nhds L))
    (he : Tendsto e atTop (nhds 0)) :
    0 ≤ L := by
  sorry

theorem directional_nonneg_of_segment_vi
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (F : X → X → ℝ) {u v : X}
    (hhom : ∀ t ∈ Ioc (0 : ℝ) 1,
      F ((1 - t) • u + t • v) (t • (v - u)) = t * F ((1 - t) • u + t • v) (v - u))
    (hvi : ∀ t ∈ Ioc (0 : ℝ) 1,
      0 ≤ F ((1 - t) • u + t • v) ((1 - t) • u + t • v - u))
    (hcont : Tendsto (fun t : ℝ => F ((1 - t) • u + t • v) (v - u))
      (nhdsWithin 0 (Ioi 0)) (nhds (F u (v - u)))) :
    0 ≤ F u (v - u) := by
  sorry

end AnalysisBase.Monotone

namespace MFG.Systems

theorem lasryLions_of_convex_sub_monotone
    {d : ℕ} {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsupp : ∀ p q : EuclideanSpace ℝ (Fin d), H₀ p + ⟪G p, q - p⟫ ≤ H₀ q)
    {m₁ m₂ g₁ g₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hg : 0 ≤ (g₁ - g₂) * (m₁ - m₂))
    (p₁ p₂ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (-(H₀ p₁ - g₁) + (H₀ p₂ - g₂)) * (m₁ - m₂) +
      ⟪m₁ • G p₁ - m₂ • G p₂, p₁ - p₂⟫ := by
  sorry

theorem lasryLions_boundary_extension_left
    {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hmono : ∀ p₁ p₂ : EuclideanSpace ℝ (Fin d), ∀ m₁ > (0 : ℝ), ∀ m₂ > (0 : ℝ),
      0 ≤ (-H p₁ m₁ + H p₂ m₂) * (m₁ - m₂) + ⟪m₁ • G p₁ m₁ - m₂ • G p₂ m₂, p₁ - p₂⟫)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d)} {H₀ : ℝ} {J₀ : EuclideanSpace ℝ (Fin d)}
    (hH₀ : Tendsto (H p₁) (nhdsWithin 0 (Ioi 0)) (nhds H₀))
    (hJ₀ : Tendsto (fun m : ℝ => m • G p₁ m) (nhdsWithin 0 (Ioi 0)) (nhds J₀))
    {m₂ : ℝ} (hm₂ : 0 < m₂) :
    0 ≤ (-H₀ + H p₂ m₂) * (0 - m₂) + ⟪J₀ - m₂ • G p₂ m₂, p₁ - p₂⟫ := by
  sorry

end MFG.Systems

namespace MFG.Weak

theorem pointwise_strong_to_weak_lower_bound
    {d : ℕ} {p q Jp Gq : EuclideanSpace ℝ (Fin d)}
    {m μ r s Hp Hq : ℝ}
    (hm : 0 ≤ m) (hμ : 0 ≤ μ)
    (hhj_le : Hp ≤ r)
    (hhj_comp : m * (r - Hp) = 0)
    (hmono : 0 ≤ (-Hq + Hp) * (μ - m) + ⟪μ • Gq - Jp, q - p⟫) :
    (s - r) * (μ - m) + ⟪Jp, q - p⟫ ≤ (s - Hq) * (μ - m) + ⟪μ • Gq, q - p⟫ := by
  sorry

theorem strong_implies_weak_integral_ineq
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {d : ℕ}
    {p q Jp Gq : Ω → EuclideanSpace ℝ (Fin d)}
    {m μ r s Hp Hq : Ω → ℝ} {B : ℝ}
    (hm : ∀ᵐ z ∂ν, 0 ≤ m z) (hμ : ∀ᵐ z ∂ν, 0 ≤ μ z)
    (hhj_le : ∀ᵐ z ∂ν, Hp z ≤ r z)
    (hhj_comp : ∀ᵐ z ∂ν, m z * (r z - Hp z) = 0)
    (hmono : ∀ᵐ z ∂ν,
      0 ≤ (-Hq z + Hp z) * (μ z - m z) + ⟪μ z • Gq z - Jp z, q z - p z⟫)
    (hint_low : Integrable (fun z => (s z - r z) * (μ z - m z) + ⟪Jp z, q z - p z⟫) ν)
    (hint_high : Integrable (fun z => (s z - Hq z) * (μ z - m z) + ⟪μ z • Gq z, q z - p z⟫) ν)
    (htransport : 0 ≤ (∫ z, ((s z - r z) * (μ z - m z) + ⟪Jp z, q z - p z⟫) ∂ν) + B) :
    0 ≤ (∫ z, ((s z - Hq z) * (μ z - m z) + ⟪μ z • Gq z, q z - p z⟫) ∂ν) + B := by
  sorry

theorem weak_pairing_gauge_invariant_of_zero_spatial_integral
    {T_dom X_dom : Type*} [MeasurableSpace T_dom] [MeasurableSpace X_dom]
    (μ_T : Measure T_dom) (μ_X : Measure X_dom) [SFinite μ_T] [SFinite μ_X]
    {hj fp η m v u : T_dom × X_dom → ℝ} {c : T_dom → ℝ}
    (hint_orig : Integrable (fun z => hj z * (η z - m z) + fp z * (v z - u z)) (μ_T.prod μ_X))
    (hint_shift : Integrable (fun z : T_dom × X_dom => fp z * c z.1) (μ_T.prod μ_X))
    (hfp_zero : ∀ᵐ t ∂μ_T, ∫ x, fp (t, x) ∂μ_X = 0) :
    (∫ z, (hj z * (η z - m z) + fp z * (v z - (u z - c z.1))) ∂(μ_T.prod μ_X)) =
      ∫ z, (hj z * (η z - m z) + fp z * (v z - u z)) ∂(μ_T.prod μ_X) := by
  sorry

end MFG.Weak
```

---

## 4. Deliverable Groups (2–6 Results Each, Mapped to `book/structure.toml`)

1. **Group 1 — Product Cone $\times$ Subspace VI Splitting & General Minty Limit (`AnalysisBase/Monotone`, 5 results, compiled above):**
   - `cone_complementarity_of_prod_vi`, `subspace_eq_zero_of_prod_vi`, `energy_eq_zero_of_prod_vi`, `minty_limit_of_monotone_perturbation`, `directional_nonneg_of_segment_vi`.
   - Zero dependencies beyond `AnalysisBase.Spec.Monotone.Basic` and Mathlib; complements `VanishingRegularization.lean` without overlap.

2. **Group 2 — Lasry–Lions Pointwise Algebra & Boundary Extension (`MFG/Systems`, 4 results):**
   - `lasryLions_of_convex_sub_monotone` and `lasryLions_boundary_extension_left` (compiled above), plus two-sided boundary extension `lasryLions_boundary_extension` (`m₁, m₂ ≥ 0` when both boundary limits are finite, FGU `rmk:cxty` line 441) and positive-density `antitone_convex_of_coupled_monotone_pos` (unifying `GU-HAMILTONIAN-BOUNDS` on `[0, ∞)` with FGU's `(0, ∞)` domain).

3. **Group 3 — Coupled Operator Monotonicity, `Strong ⇒ Weak`, and Gauge Invariance (`MFG/Weak`, 5 results):**
   - `pointwise_strong_to_weak_lower_bound`, `strong_implies_weak_integral_ineq`, and `weak_pairing_gauge_invariant_of_zero_spatial_integral` (compiled above), plus:
   - `strong_implies_weak_lintegral_ineq`: extended-integral `(-∞, +∞]` variant (integrable negative part via `HasFiniteIntegral (fun z => (f z)⁻) ν`) needed by GU Proposition `strong.is.weak` when power-growth bounds on $H$ are absent.
   - `isMonotoneOperator_of_lasryLions_and_skew_bilinear`: abstract monotonicity of $A(m, u) = N_{H,J}(m, Du) + B(m, u)$ on $K_1 \times (u_b + W_0)$ whenever $N_{H,J}$ is a Lasry–Lions Nemytskii pairing and the linear differential part satisfies $B(m_1 - m_2, u_1 - u_2)(m_1 - m_2, u_1 - u_2) \ge 0$ (`= 0` in FGU discount and GU cylinder time+trace; `≥ 0` in FGT degenerate parabolic).

4. **Group 4 — Minimal Density-Correction Calculus for `Weak ⇒ HJB Complementarity` (`MFG/Weak`, 4 results):**
   - Measure-generic abstraction of FGU `lem:weak.is.strong` Steps 1–2 (lines 1425–1512) and GU `lem:vi-gives-hjb` (lines 2646–2703) on any $\sigma$-finite measure `(Ω, ν)`:
     1. Measurability of minimal positive sublevel corrections $\mu^+(z) = \inf\{a > 0 : m(z) \le a \wedge g(z, a) \le k\}$ and $\mu^-(z) = \min(m(z), \inf\{a > 0 : g(z, a) \le -k\})$ for Carathéodory residuals $g(z, \cdot)$ antitone and continuous on $(0, \infty)$.
     2. Pointwise complementarity $(\mu^+(z) - m(z))(g(z, \mu^+(z)) - k) = 0$ and $(\mu^-(z) - m(z))(g(z, \mu^-(z)) + k) \ge 0$.
     3. `ae_le_zero_of_truncated_density_vi`: passing $\delta \downarrow 0$ in $0 \le \int g(z, \max(\mu^+(z), \delta))(\max(\mu^+(z), \delta) - m(z))\,d\nu$ yields $g(z, m(z)) \le 0$ a.e. (and finiteness of the right-hand limit at $m(z) = 0$).
     4. `ae_eq_zero_on_pos_of_truncated_density_vi`: passing $\delta \downarrow 0$ with $\max(\mu^-(z), \delta)$ yields $g(z, m(z)) = 0$ a.e. on $\{z \mid 0 < m(z)\}$.

5. **Group 5 — Two-Limit Density-Truncation & Ray Sandwich for `Weak ⇒ Transport` (`MFG/Weak`, 3 results):**
   - Measure-generic abstraction of FGU `lem:weak.is.strong` Step 3 (lines 1515–1566) and GU `lem:transport-tested-upsilon.minus.u` (lines 2743–2786):
     1. `transport_ineq_of_density_truncation_sandwich`: bounding the singular Hamiltonian term $(r_\varphi - H_\varphi(m_\delta))(m_\delta - m)$ from below by an integrable lower envelope that vanishes as $m_\delta = \max(m, \delta) \downarrow m$ yields the unscaled transport inequality without evaluating $H(Du + D\varphi, 0)$.
     2. `transport_eq_of_two_sided_ray_vi`: applying `directional_nonneg_of_segment_vi` to $\pm\varphi$ with dominated convergence on $t \in (0, 1]$ yields the distributional transport equality on smooth test functions.
     3. `transport_eq_of_dense_subspace`: extending distributional transport from dense $C^\infty$ / $C^1$ tests to $W^{1,q}$ via `ContinuousLinearMap.lpPairing`.

6. **Group 6 — Paper-Level Consumer Instantiations (`Papers/FerreiraGomesUcer2025`, `Papers/GomesUcer2026`, `Papers/FerreiraGomesTada2021`, 3–5 results per package):**
   - Refactor FGU `SimplePower/StrongProperty.lean` and `Congestion/{Correction,HJInequality,HJEquality,Transport}.lean` onto Groups 1–5 and add FGU Theorem 3 (`thm:main-weak.power.growth`) via `minty_limit_of_monotone_perturbation`.
   - Instantiate GU `strong.is.weak`, `lem:strong-epsi`, `sec:minty` (combining `minty_limit_of_monotone_perturbation` with `CylinderGreen`), and `lem:vi-gives-hjb` / `lem:transport-tested-upsilon.minus.u`.
   - Instantiate FGT `rmkmEL`, `MORF`/`Equtu`/`TOP`, and `Elam1`/`ECS1` once high-order cylinder spaces $H^{2k}(\Omega_T)$ are formalized.

---

## 5. Imprecisions and Convention Subtleties in the Sources

1. **Extended vs. Bochner integrals in weak-solution definitions (vacuous-`∫` hazard in Lean):**
   - **GU `def.weak.sol` (lines 328–346) and `strong.is.weak` (lines 563–593):** Proposition `strong.is.weak` assumes only `prob.mfg` + `onH.monotone` (without `onH.powergrowth`). Without growth bounds in $(t, x)$, $H(t, x, D\upsilon, \mu)$ is only Carathéodory and need not belong to $L^1(Q)$ even for $(\mu, \upsilon) \in C(\overline{Q}; \mathbb{R}_0^+) \times C^1(\overline{Q})$. GU's Remark (lines 341–346) handles this by interpreting the first integral in `weak-sol` as an *extended* Lebesgue integral in $(-\infty, +\infty]$: in `strong.is.weak` (lines 570–578), the lower bound is in $L^1(Q)$ by `basic-integrability`, proving that the negative part of the weak-VI integrand is integrable so its extended integral is well-defined. Formalizing general `def.weak.sol` in Lean with a plain Bochner `∫` (which returns `0` when non-integrable) would make `0 ≤ ∫` hold vacuously on non-integrable terms unless either `Integrable` (under `onH.powergrowth`) or integrability of the negative part (`HasFiniteIntegral f⁻`) is bundled.
   - **FGU `def:weak` (lines 286–304) and `subs:solutions` (lines 878–894):** `def:weak` states only that $V$ is measurable (line 287; $V \in L^{\bar{\beta}'}$ is added in Theorems 1–3) and writes `0 ≤ ∫ [...] dx` without an explicit integrability clause (`Papers/FerreiraGomesUcer2025/Spec/Definitions.lean:275` already bundles `Integrable` to prevent vacuity). Also, `def:weak` writes $\operatorname{ess\,inf}_{\mathbb{T}^d} \mu > 0$ (line 303), whereas pointwise evaluation of $H(x, D\upsilon(x), \mu(x))$ on $\mathbb{R}^d \times \mathbb{R}^+$ requires either choosing an everywhere-positive representative $\mu(x) \ge c > 0$ or extending the integrand by $0$ on a null set. Finally, `subs:solutions` (line 893) inserts $\varphi = \upsilon - u \in W^{1,q}(\mathbb{T}^d)$ into `def:transport-strong` (defined for $\varphi \in C^\infty(\mathbb{T}^d)$ at line 274), implicitly relying on smooth density in $W^{1,q}(\mathbb{T}^d)$ under $m, m D_p H(\cdot, Du, m) \in L^{q'}(\mathbb{T}^d)$.

2. **FGT coupling regularity vs. model power examples (`FGT_Jan2020.tex`, lines 267, 495, 833, 2437, 2716, 3253):**
   - Problem `OP` (line 267), regularized `MP` (line 495), and extensions `fr1`/`fr2` (lines 2716, 3253) assume $g \in C^1(\mathbb{R}_0^+ \times \mathbb{R})$, whereas Remark `esth1` (line 833) and Section 8 (`exaHg`, lines 2437, 2534) use $g(m, \theta) = m^r + \theta$ with $0 < r \le 1$, which is only continuous (not $C^1$) at $m = 0$ for $0 < r < 1$. None of the weak-VI or Minty arguments require $C^1$ regularity of $g$ at $m = 0$: continuity on $[0, \infty) \times \mathbb{R}$ plus monotonicity suffices.

3. **FGT Lemma `Elam1` & Proposition `ECS1` (`FGT_Jan2020.tex`, lines 2352–2423):**
   - At line 2372, testing `(D2)` with $\eta = m + \delta \varphi_{x_i}$ is written after spatial integration by parts as $+\delta \int_{\Omega_T} \partial_{x_i}(\dots + g(m + \delta\varphi, h(m + \delta\varphi)) + V)\varphi\,dx\,dt \ge 0$: (i) inside $g$ and $h$, the perturbation is $\delta\varphi_{x_i}$ rather than $\delta\varphi$; (ii) spatial IBP on $\mathbb{T}^d$ flips the overall sign to $-\delta$ (harmless because line 2375 varies both signs of $\delta$); and (iii) dividing `(D2)` by $\delta$ and passing $\delta \to 0$ *before* integrating $\varphi_{x_i}$ by parts avoids differentiating $g(m + \delta\varphi_{x_i}, h(m + \delta\varphi_{x_i}))$ altogether.
   - `Elam1` yields $\mu \in C(0, T)$ (line 2355), whereas `ECS1` writes $\mu \in C(\Omega_T)$ and integrates $\int_t^T \mu(s)\,ds$ up to $T$ (line 2399), which requires $\mu \in L^1(0, T)$ (guaranteed if $(m, \tilde{u}) \in H^{2k}(\Omega_T) \hookrightarrow C^{1,l}(\overline{\Omega}_T)$ and $V \in C(\overline{\Omega}_T)$; note `OP` line 267 writes $V \in L^\infty(\Omega_T) \cap C(\Omega_T)$).
   - Because $\tilde{u}_\varepsilon = u_\varepsilon - \langle u_\varepsilon \rangle(t)$ subtracts the spatial mean, $\tilde{u}$ in `DOPWS1` (lines 374–398) does not retain the pointwise terminal trace $\tilde{u}(T, x) = u_T(x)$; the terminal condition is encoded through $v \in \mathcal{B}$ ($v(T, \cdot) = u_T$) and recovered in `ECS1` only after restoring $\int_t^T \mu(s)\,ds$.

4. **FGT operator-level `Hmono` vs. pointwise convexity/monotonicity (`FGT_Jan2020.tex`, lines 880–908, 2836–2864):**
   - FGT postulates $L^2 \times L^2$ monotonicity of $F$ on $\mathcal{A} \times \mathcal{B}$ as Hypothesis `Hmono` rather than deriving it from convexity of $H$, semi-definiteness of $(a_{ij})$, and `gint`. Notice that spatial IBP $\int_{\mathbb{T}^d} (a_{ij}\eta)_{x_i x_j} v\,dx = \int_{\mathbb{T}^d} \eta\, a_{ij} v_{x_i x_j}\,dx$ holds for *variable* $a_{ij}(t, x)$ as well (making the elliptic part symmetric and zero in $(F[w_1] - F[w_2])(w_1 - w_2)$!), while time IBP cancels $(v_1 - v_2)_t(\eta_1 - \eta_2) + (\eta_1 - \eta_2)_t(v_1 - v_2)$ under $\eta_i(0) = m_0$ and $v_i(T) = u_T$, reducing `Hmono` directly to Group 2's `lasryLions_of_convex_sub_monotone` plus `gint`.

5. **Exponent and sign conventions to normalize across `MFG/Systems` and `MFG/Weak`:**
   - **Density exponent:** FGU writes $H \sim -c m^\beta$ ($\beta > 0$) with $m \in L^{\bar{\beta}}$, $\bar{\beta} = \beta + 1$; GU writes $H \sim -c m^{\beta - 1}$ ($\beta > 1$) with $m \in L^\beta$. Setting $\beta_{\mathrm{GU}} = \bar{\beta}_{\mathrm{FGU}} = \beta_{\mathrm{FGU}} + 1$ aligns all Lebesgue and Sobolev exponents ($\gamma = \alpha \beta'$).
   - **HJ sign:** Monotone operators always carry the $-H$ sign (`-u - H + V` in FGU `A`, `+u_t - H` in GU `defA`, `u_t + a_{ij} u_{x_i x_j} - H + g + V` in FGT `F`), whereas strong HJB subsolutions are written as $u + H - V \le 0$ in FGU (`def:strong`), $-u_t + H \le 0$ in GU (`def.strong.sol`), and $\ge 0$ in FGT (`rmkmEL`, with sign-reversal noted at line 2684). Group 2's `pointwise_strong_to_weak_lower_bound` (`Hp ≤ r`) avoids sign confusion by parameterizing the linear differential term $r$ directly.
