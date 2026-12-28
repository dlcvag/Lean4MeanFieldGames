# First-Order Mean-Field Games Plan (`MFG/FirstOrder` and Supporting Chapters)

This document plans the general theory of first-order mean-field games (`MFG/FirstOrder`, together with its interfaces in `MFG/Systems`, `PDEBase/FokkerPlanck`, `MFG/Potential`, `MFG/Weak`, and `MFG/Uniqueness`), separating reusable library results from paper-specific analyses in `paper_registry/analysis/GomesUcer2026-graph.md` and `paper_registry/analysis/GomesRicciardi2026-graph.md`, and detailing the general first-order results—Lagrangian flows and the continuity equation, weak solutions in the sense of Cardaliaguet, vanishing viscosity, and regularity of the density—that belong in the book chapter beyond what those two papers prove.

---

## 1. What the Papers Need vs. General First-Order MFG Theory

### 1.1 Gomes–Üçer (`GomesUcer2026`, `literature/papers/GomesUcer2026/main.tex`)

`GomesUcer2026` studies time-dependent first-order mean-field games on the periodic cylinder $Q = (0, T) \times \mathbb{T}^d$ with non-separable, Lasry–Lions monotone Hamiltonians $H : [0, T] \times \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}$ (`prob.mfg`, lines 204–219):
$$
\begin{cases}
-u_t + H(t, x, Du, m) = 0 & \text{in } (0, T) \times \mathbb{T}^d, \\
m_t - \operatorname{div}\bigl(m D_p H(t, x, Du, m)\bigr) = 0 & \text{in } (0, T) \times \mathbb{T}^d, \\
m(0, \cdot) = m_0, \quad u(T, \cdot) = u_T & \text{on } \mathbb{T}^d.
\end{cases}
$$

- **Definitions and structural lemmas in `GomesUcer2026` that belong in the reusable library (`MFG/Systems`, `MFG/Weak`, `MFG/FirstOrder`, `PDEBase/FokkerPlanck`)**:
  1. **Pointwise Lasry–Lions monotonicity and convexity consequences (`MFG/Systems`)**:
     - Assumption `onH.monotone` (`hmon`, lines 540–549): for all $(t, x) \in Q$, $m_1, m_2 \ge 0$, and $p_1, p_2 \in \mathbb{R}^d$,
       $$-(m_1 - m_2)\bigl(H(t, x, p_1, m_1) - H(t, x, p_2, m_2)\bigr) + \bigl(m_1 D_p H(t, x, p_1, m_1) - m_2 D_p H(t, x, p_2, m_2)\bigr) \cdot (p_1 - p_2) \ge 0.$$
     - Remark `rmk:cxty` (lines 555–559): setting $p_1 = p_2$ yields that $m \mapsto H(t, x, p, m)$ is nonincreasing on $[0, \infty)$ (line 557); setting $m_1 = m_2 = m > 0$ yields that $p \mapsto D_p H(t, x, p, m)$ is monotone, hence $p \mapsto H(t, x, p, m)$ is convex (line 558).
     - Assumption `onH.strict-monotone` (lines 599–601): strict inequality whenever $m_1 \ne m_2$, implying strict antitonicity $H(t, x, p, m_2) < H(t, x, p, m_1)$ for $0 \le m_1 < m_2$.
     - Assumption `onH.powergrowth` (lines 610–624) and its immediate algebraic consequences: upper bound $H(t, x, p, m) \le c^{-1}|p|^\alpha + C V(t, x)$ (`res:H.upper.simple`, line 627) and Legendre lower bound $D_p H(t, x, p, m) \cdot p - H(t, x, p, m) \ge c(|p|^\alpha + m^{\beta-1}) - C(1 + m^{-1})V(t, x)$ (`dphdotp-minus-h.lower.bound`, line 631).
  2. **Strong/weak (Cardaliaguet-type) MFG solution vs. monotone VI solution (`MFG/FirstOrder`, `MFG/Weak`)**:
     - Definition `def.strong.sol` (lines 243–282, termed "MFG-solution" in `GomesUcer2026`, coinciding with the non-separable periodic version of Cardaliaguet's weak solution): a pair $(m, u) \in L^1(Q; \mathbb{R}^+_0) \times BV(Q)$ with spatial gradient $Du \in L^1(Q; \mathbb{R}^d)$, flux $m D_p H(\cdot, Du, m) \in L^1(Q; \mathbb{R}^d)$, and $m(u_t^{\text{ac}} - D_p H \cdot Du) \in L^1(Q)$ (`basic-integrability`, lines 247–251) satisfying:
       - distributional Hamilton–Jacobi subsolution $-u_t + H(t, x, Du, m) \le 0$ (`def:hjb-weak`, line 255, equivalent to $u_t^{\text{s}} \ge 0$ and $-u_t^{\text{ac}} + H(t, x, Du, m) \le 0$ a.e., lines 260–264) and almost-everywhere equality $-u_t^{\text{ac}} + H(t, x, Du, m) = 0$ on $\{m > 0\}$ (`def:hjb-strong`, line 258);
       - weak continuity equation against $\varphi \in C^1(\bar Q)$ with $\varphi(T, \cdot) = 0$ (`def:transport-strong`, lines 268–271):
         $$\iint_Q \bigl(m \varphi_t - m D_p H(t, x, Du, m) \cdot D\varphi\bigr)\,dx\,dt + \int_{\mathbb{T}^d} m_0(x)\varphi(0, x)\,dx = 0;$$
       - terminal trace inequality $u(T, \cdot) \le u_T$ a.e. on $\mathbb{T}^d$ (line 273);
       - global energy / complementarity inequality (`def:singular-and-terminal`, lines 275–280):
         $$\iint_Q m\bigl(u_t^{\text{ac}} - D_p H(t, x, Du, m) \cdot Du\bigr)\,dx\,dt + \int_{\mathbb{T}^d} m_0(x) u(0, x)\,dx - \int_{\mathbb{T}^d} m(T, x) u_T(x)\,dx \le 0,$$
         which formally encodes $u_t^{\text{s}} = 0$ on $\{m > 0\}$ and $u(T, \cdot) = u_T$ on $\{m(T, \cdot) > 0\}$ (lines 284–305).
     - Definition `def.weak.sol` (lines 328–339, "VI-solution"): $(m, u) \in L^\beta(Q; \mathbb{R}^+_0) \times L^\alpha(0, T; W^{1,\alpha}(\mathbb{T}^d))$ satisfying the monotone variational inequality (`weak-sol`, lines 331–336) against smooth test pairs $(\mu, \upsilon) \in C^\infty(\bar Q; \mathbb{R}^+_0) \times C^\infty(\bar Q)$.
     - Lemma `strong.is.weak` (lines 563–593): under `onH.monotone`, every MFG-solution (`def.strong.sol`) is a VI-solution (`def.weak.sol`).

- **Paper-specific results that stay in `Papers/GomesUcer2026`**:
  - High-order asymptotic deviation hypotheses controlling non-separable cross-terms: `onH.high-order-p.has-no-m` (lines 642–648), `onH.remedy-bound` (lines 651–659), `onH.highest-order-p.has-no-txm` (lines 661–669), and `onH.high-order-pm.has-no-tx` (lines 714–723).
  - High-order elliptic-in-spacetime $\gamma$-Laplacian regularized VI (`defAepsi` lines 1501–1506, `prop:regularized-solutions` lines 1509–1551, `lem:strong-epsi` lines 1553–1597), uniform a priori estimates (`sec:estimates` lines 1599–2038, including shifted difference-quotient estimate `cross-estimate` lines 1900–1951), Minty passage to the limit (`weak.exists` lines 352–367, 2042–2141), test-function space enlargement (`weak.is.strong` lines 373–377, 2144–2864), and maximal value function construction (`maximal-u-exists` lines 403–419, 2866–3879; `strong.exists` lines 428–442).

---

### 1.2 Gomes–Ricciardi (`GomesRicciardi2026`, `literature/papers/GomesRicciardi2026/final_version.tex`)

`GomesRicciardi2026` studies separable variational first-order mean-field games on $Q_T = [0, T] \times \Omega$ ($\Omega \subset \mathbb{R}^N$ bounded Lipschitz) with non-homogeneous Neumann inflow $m H_p(x, \nabla u) \cdot \nu = j \ge 0$ on $(0, T) \times \partial\Omega$ (`problem_mfg`, lines 376–391):
$$
\begin{cases}
-u_t + H(x, \nabla u) = f(t, x, m), & m_t - \operatorname{div}\bigl(m H_p(x, \nabla u)\bigr) = 0 \quad \text{in } (0, T) \times \Omega, \\
m(0, x) = m_0(x), & u(T, x) = u_T(x) \quad \text{in } \Omega.
\end{cases}
$$

- **Definitions and structural theorems in `GomesRicciardi2026` whose core (periodic / interior) versions belong in the reusable library (`MFG/Potential`, `PDEBase/FokkerPlanck`, `MFG/FirstOrder`, `MFG/Uniqueness`)**:
  1. **Convex primitives, Legendre–Fenchel conjugates, and Benamou–Brenier perspective integrand (`MFG/Potential`, `PDEBase/FokkerPlanck`)**:
     - Coupling potential $F(t, x, m) = \int_0^m f(t, x, s)\,ds$ (`def:F`, line 444) extended by $+\infty$ for $m < 0$, and its conjugate $F^*(t, x, \alpha) = \sup_{m \ge 0} (\alpha m - F(t, x, m))$ (`legtransF`, line 452), which vanishes for $\alpha \le f(t, x, 0)$ and grows as $C|\alpha|^p$ for $\alpha > f(t, x, 0)$ (`rem23`, lines 648–658; `vanish_Fstar`, line 653).
     - Spatial Lagrangian $L(x, p^*) = H^*(x, -p^*) = \sup_{p \in \mathbb{R}^d} (-p^* \cdot p - H(x, p))$ (`legtransH`, line 457) and the Benamou–Brenier perspective action integrand (`def:M`, lines 497–505):
       $$L_{\text{persp}}(x, m, w) = \begin{cases} m L(x, -w / m) & \text{if } m > 0, \\ 0 & \text{if } m = 0 \text{ and } w = 0, \\ +\infty & \text{otherwise.} \end{cases}$$
  2. **Coercive flux regularity and time-slice traces for the continuity equation (`PDEBase/FokkerPlanck`)**:
     - Proposition `prop_regM` (lines 913–960): if $m \in L^q(Q_T)$ ($q > 1$) is nonnegative and the perspective kinetic energy $\iint m |w/m|^{r'}\,dx\,dt < \infty$ ($r' = r/(r-1)$), then by Young/Hölder's inequality $w \in L^\beta(Q_T; \mathbb{R}^d)$ with $\beta = \frac{qr}{qr - q + 1} = \frac{q r'}{q + r' - 1} > 1$ (`stimaLw`, line 935), with norm controlled by $\|m\|_{L^q}$ and the perspective action (`stimaLw2`, line 939).
     - Proposition `pro33` and Remark `remark35` (lines 974–1081): any distributional solution $(m, w) \in L^q \times L^\beta$ of $\partial_t m + \operatorname{div} w = 0$ defines a continuous map $t \mapsto m(t) \in (C^1)'$ (`generalformula`, line 1004) satisfying conservation of total mass (`stimamL1`, line 908 when $j = 0$).
  3. **Weak solutions in the sense of Cardaliaguet–Graber (`defmfg`, lines 779–818, citing `Card1order`, `cardaliaguetMeanFieldGames2014`, `cgbt`, `Tono2019` at line 829)**:
     - A pair $(u, m) \in BV(Q_T) \times L^q(Q_T)$ with $m \ge 0$ and $(1 + m)|\nabla u|^r \in L^1(Q_T)$ (`solitem4`, line 810) satisfying:
       1. Distributional HJ subsolution $-u_t + H(x, \nabla u) \le f(t, x, m)$ with terminal trace inequality (`solitem1`, lines 782–795);
       2. Pointwise HJ equality $-u_t^{\text{ac}} + H(x, \nabla u) = f(t, x, m)$ a.e. on $\{m > 0\}$ (`solitem2`, lines 796–800);
       3. Weak continuity equation $\partial_t m + \operatorname{div} w = 0$ with $w = -m H_p(x, \nabla u)$ (`solitem3`, lines 801–809);
       4. Global primal-dual energy identity (`solitem5`, `dual_eq`, lines 811–817).
  4. **Primal-dual variational equivalence, subsolution Hölder regularity, and partial uniqueness (`MFG/FirstOrder`, `MFG/Potential`, `MFG/Uniqueness`)**:
     - Classical Euler–Lagrange equivalence (`pro_1promfg`, lines 851–898).
     - Fenchel–Rockafellar duality between primal HJ subsolution problem and dual Benamou–Brenier continuity problem (`duality`, line 1108; `dualityA`, line 1124; `dualityB`, line 1270).
     - One-sided temporal $C^{0, \gamma}$ Hölder bound for HJ subsolutions with $L^q$ right-hand side (`lem:holder`, lines 1676–1735, adapting Cardaliaguet `Card1order` Lemma 3.3).
     - Dual energy inequality (`cor:dual`, lines 1799–1839, `dual_leq`, line 1802) and equivalence between relaxed primal-dual minimizers and Cardaliaguet weak solutions (`teo:ex_mfg`, lines 2047–2162; `reverse`, lines 2164–2225).
     - Uniqueness of the density $m$ and of $\nabla u$ on $\{m > 0\}$ (`uniq_var3`, lines 2276–2341).

- **Paper-specific results that stay in `Papers/GomesRicciardi2026`**:
  - Non-homogeneous Neumann boundary inflow $m H_p(x, \nabla u) \cdot \nu = j \ge 0$ on $\partial\Omega$, the boundary work term $\iint_{(0,T)\times\partial\Omega} u j\,d\mathcal{H}^{N-1}\,dt$ in `var1`/`var2`/`var3`/`defmfg`, and the boundary flattening / reflection-extension compactification around $\partial\Omega$ in `dualityA` (lines 1143–1225) and `lem:holder` (lines 1690–1730).

---

### 1.3 What the General Chapter (`MFG/FirstOrder` and Interfaces) Should State Beyond Both Papers

Per `book.md` (line 65: *"First-order games and vanishing viscosity"*) and the task specification, the general theory of first-order mean-field games in the library covers four pillars that unify and extend what `GomesUcer2026` and `GomesRicciardi2026` use:

1. **Lagrangian Flows, Characteristic Curves, and the Continuity Equation (`PDEBase/FokkerPlanck`, `PDEBase/Control`, `MFG/FirstOrder`)**:
   - **Characteristic flow pushforward (`Card1order` §2.1; `Ambrosiogiglisav` Ch. 8; `Santambrogiobook` Ch. 4)**: Given a spatial velocity field $b : [0, T] \times \mathbb{T}^d \to \mathbb{R}^d$ generating a characteristic flow $X : [0, T] \times \mathbb{T}^d \to \mathbb{T}^d$ with $\partial_t X(t, x) = b(t, X(t, x))$ and $X(0, x) = x$, the pushforward curve of measures $m_t = X(t, \cdot)_\# m_0$ solves the weak continuity equation $\partial_t m + \operatorname{div}(b m) = 0$ on $(0, T) \times \mathbb{T}^d$.
   - **Lagrangian measure / superposition formulation on path space (`Card1order` §2.3; `cardaliaguetIntroductionMeanField2020`)**: For a probability measure $\eta \in \mathcal{P}(C([0, T]; \mathbb{T}^d))$ concentrated on absolutely continuous curves $\gamma \in AC([0, T]; \mathbb{T}^d)$, the evaluation marginals $m_t = (e_t)_\# \eta$ and momentum disintegration $w_t = \int \dot{\gamma}(t)\,\eta(d\gamma)$ satisfy the weak continuity equation $\partial_t m + \operatorname{div} w = 0$ and Jensen's inequality for the Benamou–Brenier action:
     $$\int_0^T \int_{\mathbb{T}^d} L_{\text{persp}}(t, x, m_t(x), w_t(x))\,dx\,dt \le \int_{C([0, T]; \mathbb{T}^d)} \int_0^T L(t, \gamma(t), \dot{\gamma}(t))\,dt\,\eta(d\gamma).$$
   - **Benamou–Brenier perspective convexity and flux regularity (`Card1order` §2.2 & Lemma 2.5; `GomesRicciardi2026` Prop. `prop_regM`)**: Joint convexity and lower semicontinuity of $L_{\text{persp}}(x, m, w) = \sup_{a + H(x, b) \le 0} (a m + b \cdot w)$, and the coercive $L^\beta$ bound on $w$ with $\beta = \frac{qr}{qr - q + 1}$ whenever $m \in L^q$ and $\iint L_{\text{persp}}(x, m, w) < \infty$.

2. **Weak Solutions in the Sense of Cardaliaguet (`MFG/FirstOrder`, `MFG/Weak`, `MFG/Potential`)**:
   - **Unified Periodic Cardaliaguet Weak Solution (`Card1order` Def. 3.1; `cardaliaguetMeanFieldGames2014` Def. 2.2)**: On $Q = (0, T) \times \mathbb{T}^d$, a pair $(u, m) \in BV(Q) \times L^q(Q; \mathbb{R}^+_0)$ is a weak solution in the sense of Cardaliaguet if:
     1. $(1 + m)|\nabla u|^r \in L^1(Q)$;
     2. $-u_t + H(t, x, \nabla u, m) \le 0$ in the sense of distributions on $Q$, with terminal trace $u(T, \cdot) \le u_T$;
     3. $\partial_t m - \operatorname{div}(m D_p H(t, x, \nabla u, m)) = 0$ in the sense of distributions on $[0, T) \times \mathbb{T}^d$ with initial data $m(0, \cdot) = m_0$;
     4. Global duality / complementarity identity (or inequality $\le 0$, since the opposite inequality $\ge 0$ holds automatically for any subsolution/continuity pair).
   - **Three-Way Equivalence of Solution Concepts (`MFG/FirstOrder`)**:
     - **(A) Cardaliaguet Weak Solution $\Longleftrightarrow$ (B) Relaxed Primal-Dual Minimizers** (when $H(t, x, p, m) = H_0(t, x, p) - f(t, x, m)$ is separable variational, `Card1order` Thm. 3.5; `cardaliaguetMeanFieldGames2014` Thm. 3.3; `GomesRicciardi2026` Thm. `teo:ex_mfg` & Prop. `reverse`): zero duality gap between the relaxed subsolution problem $\inf_u \mathcal{I}(u)$ and the continuity action problem $\sup_{(m, w)} (-\mathcal{M}(m, w))$ is equivalent to the Fenchel defect vanishing a.e. ($w = -m D_p H_0(t, x, \nabla u)$ and $-u_t^{\text{ac}} + H_0(t, x, \nabla u) = f(t, x, m)$ on $\{m > 0\}$) and singular time measure $u_t^{\text{s}}$ vanishing on $\{m > 0\}$.
     - **(A) Cardaliaguet Weak Solution $\Longrightarrow$ (C) Monotone VI Solution** (for general non-separable monotone $H(t, x, p, m)$, `GomesUcer2026` Lemma `strong.is.weak`), and **(C) $\Longrightarrow$ (A)** under test-function approximation (`GomesUcer2026` Thm. `weak.is.strong`).

3. **Vanishing Viscosity Limit (`MFG/FirstOrder`)**:
   - Passage from viscous second-order solutions $(u^\varepsilon, m^\varepsilon)$ of
     $$-\varepsilon \Delta u^\varepsilon - \partial_t u^\varepsilon + H(t, x, \nabla u^\varepsilon, m^\varepsilon) = 0, \qquad \partial_t m^\varepsilon - \varepsilon \Delta m^\varepsilon - \operatorname{div}\bigl(m^\varepsilon D_p H(t, x, \nabla u^\varepsilon, m^\varepsilon)\bigr) = 0$$
     as $\varepsilon \downarrow 0^+$ to first-order VI and Cardaliaguet weak solutions via uniform energy bounds $\iint_Q m^\varepsilon(|\nabla u^\varepsilon|^\alpha + (m^\varepsilon)^{\beta-1}) \le C$ and Minty's trick / weak lower semicontinuity (`book.md` line 65; `cardaliaguetIntroductionMeanField2020`; `munozClassicalWeakSolutions2022`).

4. **Regularity of the Density and Value Function (`MFG/FirstOrder`)**:
   - **Coercive $L^\beta$ momentum and $L^\beta$ density bounds (`Card1order` Lemma 2.5; `GomesRicciardi2026` Prop. `prop_regM`; `GomesUcer2026` Lemma `lem:est1`)**: direct consequence of Legendre coercivity and the energy identity.
   - **One-sided spatial semiconcavity and temporal Hölder continuity of $u$ (`Card1order` Lemma 3.3; `GomesRicciardi2026` Lemma `lem:holder`)**: variational comparison of HJ subsolutions against radial/characteristic test trajectories yields $u(t_1, x) - u(t_2, x) \le C |t_2 - t_1|^\gamma$ for $t_1 < t_2$.
   - **First-order Sobolev regularity of the density via translation monotonicity (`graber2017sobolev`, cited in `GomesUcer2026` line 229; `GomesUcer2026` Proposition `cross-estimate`, lines 1900–1951)**: testing the Lasry–Lions monotonicity inequality between $(m(t, x), u(t, x))$ and its spatial translate $(m(t, x + y), u(t, x + y))$ yields difference-quotient bounds on $m^{\beta/2}$ and $D_p H(\nabla u)$:
     $$\iint_Q \bigl(m(t, x + y) - m(t, x)\bigr)\bigl(H(t, x, Du(t, x), m(t, x)) - H(t, x, Du(t, x), m(t, x + y))\bigr)\,dx\,dt \le C |y|^2,$$
     giving $\nabla(m^{\beta/2}) \in L^2(Q)$ when $H(t, x, p, m) = H_0(p) - m^{\beta-1}$.
   - **Displacement convexity / flow-interchange $L^p$ and $L^\infty$ density estimates (`gomes2018displacement`, `LavSantambrogio2017`, `bakaryanEstimatesPlanningProblem2021`, cited in `GomesRicciardi2026` line 371)**: testing the continuity equation with $U'(m)$ along the optimal drift $b = -D_p H(\nabla u)$ uses $\operatorname{div}(D_p H(\nabla u)) = \operatorname{tr}(D^2_{pp} H \, D^2 u)$ to control $\frac{d}{dt}\int_{\mathbb{T}^d} U(m)\,dx$.

---

## 2. What Mathlib, `lean/`, and Read-Only Siblings Already Have

### 2.1 Already in `lean/` (This Repository)

- **Periodic Torus (`lean/AnalysisBase/Domains/Torus*.lean`)**:
  - `UnitAddTorus (Fin d)` (`Mathlib.Topology.Instances.AddCircle`), `AnalysisBase.Domains.torusMeasure` (`TorusMeasure.lean` line 40), `SmoothPeriodic` (`TorusTestFunctions.lean` line 42), `periodic_cell_integration_by_parts` (`TorusIntegrationByParts.lean` line 154), `HasWeakDeriv` (`TorusWeakDeriv.lean` line 36), `torusAverage_tendsto` (`TorusConvolution.lean` line 258).
- **Space-Time Periodic Cylinder (`lean/AnalysisBase/Sobolev/Cylinder.lean`, `CylinderGreen.lean`, `CylinderTraceTheorem.lean`)**:
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure` (line 45): `(volume.restrict (Ioc 0 T)).prod torusMeasure` on `ℝ × UnitAddTorus (Fin d)`.
  - `AnalysisBase.Sobolev.Cylinder.CylinderLp` (line 53), `cylinder_fubini` (line 63).
  - `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest` (line 87), `C1PeriodicTest.toCylinder` (line 112), `C1PeriodicTest.timeDeriv` (line 117), `C1PeriodicTest.spaceDeriv` (line 122), `C1PeriodicTest.VanishesAt` (line 137), `C1PeriodicTest.InteriorTime` (line 142).
  - `AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv` (line 206), `HasWeakSpaceDeriv` (line 216), `SobolevGraph` (line 230), `sobolevGraph_reflexive` (line 403), `terminalWeakGraph` (line 436).
  - `AnalysisBase.Sobolev.CylinderGreen.green_c1` (line 206), `green_c1_zero_terminal` (line 240), `green_c1_zero_initial` (line 256), `spatial_green_c1` (line 272).
  - `AnalysisBase.Sobolev.CylinderTraceTheorem.sliceTrace` (line 262), `terminalTrace` (line 278), `initialTrace` (line 283), `mem_terminalWeakGraph_iff_terminalTrace_eq_zero` (line 366), `sobolev_time_green` (line 575), `sobolev_space_green_c1` (line 646).
- **Convex Analysis and Weak Lower Semicontinuity (`lean/AnalysisBase/Spec/Convex/Basic.lean`, `Convex/*.lean`)**:
  - `AnalysisBase.Convex.IsProper` (`Spec/Convex/Basic.lean` line 29), `subdifferential` (line 36), `conjugate` (line 43), `infConvolution` (line 49).
  - `AnalysisBase.Convex.exists_subgradient_of_continuousAt` (`Convex/Duality.lean` line 154), `eq_iSup_affine_minorants` (line 264).
  - `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient` (`Convex/Subgradient.lean` line 158), `contDiff_of_continuous_subgradient` (line 225).
  - `AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto` (`Convex/WeakLowerSemicontinuity.lean` line 213).
- **Monotone Operators and Variational Inequalities (`lean/AnalysisBase/Spec/Monotone/Basic.lean`, `Monotone/*.lean`)**:
  - `AnalysisBase.Monotone.IsMonotoneOperator` (`Spec/Monotone/Basic.lean` line 28), `IsCoerciveOperator` (line 36), `IsHemicontinuousOperator` (line 45).
  - `AnalysisBase.Monotone.exists_weak_vi` (`Monotone/MintyBrowder.lean` line 222), `strong_vi_of_weak_vi` (line 268), `exists_strong_vi` (line 295).
- **$L^p$ Theory and Nemytskii Operators (`lean/AnalysisBase/Lp/*.lean`)**:
  - `AnalysisBase.Lp.aestronglyMeasurable_nemytskii` (`Lp/Nemytskii.lean` line 55), `memLp_nemytskii` (line 112), `tendsto_nemytskii` (line 195).
  - `AnalysisBase.Lp.reflexive_lp` (`Lp/Reflexive.lean` line 182), `exists_subseq_weakly_tendsto_lp` (line 245).

### 2.2 Planned Upstream Foundations in `docs/BV_PLAN.md` and `docs/CONVEX_DUALITY_PLAN.md`

- `docs/BV_PLAN.md`: `totalVariation`, `IsBV`, `HasBVDerivMeasure`, Lebesgue decomposition of $\partial_t u = u_t^{\text{ac}}\,\mathcal{L}^{d+1} + u_t^{\text{s}}$ via Mathlib's `SignedMeasure.rnDeriv` and `SignedMeasure.singularPart`, and boundary traces on the cylinder.
- `docs/CONVEX_DUALITY_PLAN.md`: Fenchel–Rockafellar theorem (`fenchel_rockafellar_duality` / `zero_duality_gap_iff_optimality`) and integral conjugate identity (`conjugate_integral_eq_integral_conjugate`).

### 2.3 Available in Read-Only Siblings (`StationaryMFG` and `WeakStrongUniqueness`)

- `StationaryMFG/Hamiltonian/Monotone.lean`:
  - `StationaryMFG.Hamiltonian.antitone_in_m` (line 75): stationary proof that `IsMonotone` implies $m \mapsto H(x, p, m)$ is antitone.
  - `StationaryMFG.Hamiltonian.dpH_monotone_in_p` (line 124): stationary proof that `IsMonotone` implies $p \mapsto D_p H(x, p, m)$ is monotone for $m > 0$.
- `StationaryMFG/Hamiltonian/Estimates.lean`:
  - `StationaryMFG.Hamiltonian.lagrangian_lower_bound` (line 94) and `upper_bound_powergrowth` (line 205).
- `WeakStrongMFG/TimeDependent/Defs.lean` & `Mollifier.lean`:
  - `SmoothPeriodicST` (line 199), `timeConvST` (line 350), `timeConv_adjoint` (line 382): space-time convolution and Friedrichs commutator machinery on $[0, T] \times \mathbb{T}^d$.

### 2.4 Available in Mathlib v4.35.0

- **Measure pushforward and disintegration**: `MeasureTheory.Measure.map`, `MeasureTheory.integral_map`, `MeasureTheory.setIntegral_map`, `MeasureTheory.Measure.prod_apply`.
- **ODE flows and Gronwall**: `IsPicardLindelof`, `ODE_solution_unique`, `gronwallBound` (`Mathlib.Analysis.ODE.PicardLindelof`, `Mathlib.Analysis.ODE.Gronwall`).
- **Young, Hölder, and Jensen inequalities**: `Real.young_inequality_of_nonneg`, `MeasureTheory.MemLp.mul`, `MeasureTheory.lintegral_mul_le_one_div_add_one_div`, `ConvexOn.map_integral_le`.

---

## 3. Proposed Exact Lean 4 Statements for the First Useful Group

In accordance with `plan.md` §14, we work on the periodic space-time cylinder `ℝ × UnitAddTorus (Fin d)` with spatial velocity/gradient vectors in `Vec d := EuclideanSpace ℝ (Fin d)`.

> **Owner Approval Flag (`Spec/` Definitions)**:
> The following six declarations (`Vec`, `IsMonotoneHamiltonian`, `IsStrictlyMonotoneHamiltonian`, `HasPowerGrowth`, `perspLagrangian`, `IsWeakContinuityOn`, and `IsCardaliaguetWeakSolution`) are proposed for `lean/MFG/Spec/Systems.lean`, `lean/PDEBase/Spec/FokkerPlanck.lean`, and `lean/MFG/Spec/FirstOrder.lean` (and mirrored in `Challenges/`). They require owner approval before landing in `Spec/`.

All declarations and theorem statements below have been verified to typecheck with `lake env lean` (with `sorry` proofs, exit code 0).

```lean
import Mathlib

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace MFG.FirstOrder

/-- Spatial velocity / gradient vector in `ℝ^d`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Pointwise Lasry–Lions monotonicity of the first-order MFG operator
`(m, p) ↦ (-H(t, x, p, m), m D_p H(t, x, p, m))` on `[0, T] × 𝕋^d × ℝ^d × [0, ∞)`
(`GomesUcer2026`, Assumption `onH.monotone`, lines 540–549). -/
def IsMonotoneHamiltonian {d : ℕ} (T : ℝ)
    (H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ)
    (dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
    ∀ ⦃m₁ m₂ : ℝ⦄, 0 ≤ m₁ → 0 ≤ m₂ → ∀ p₁ p₂ : Vec d,
      0 ≤ -(m₁ - m₂) * (H (t, x) p₁ m₁ - H (t, x) p₂ m₂) +
        inner ℝ (m₁ • dpH (t, x) p₁ m₁ - m₂ • dpH (t, x) p₂ m₂) (p₁ - p₂)

/-- Strict pointwise Lasry–Lions monotonicity in the density variable when `m₁ ≠ m₂`
(`GomesUcer2026`, Assumption `onH.strict-monotone`, lines 599–601). -/
def IsStrictlyMonotoneHamiltonian {d : ℕ} (T : ℝ)
    (H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ)
    (dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d) : Prop :=
  IsMonotoneHamiltonian T H dpH ∧
  ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
    ∀ ⦃m₁ m₂ : ℝ⦄, 0 ≤ m₁ → 0 ≤ m₂ → m₁ ≠ m₂ → ∀ p₁ p₂ : Vec d,
      0 < -(m₁ - m₂) * (H (t, x) p₁ m₁ - H (t, x) p₂ m₂) +
        inner ℝ (m₁ • dpH (t, x) p₁ m₁ - m₂ • dpH (t, x) p₂ m₂) (p₁ - p₂)

/-- Power-growth and coercivity hypothesis on `(H, D_p H)` (`GomesUcer2026`,
Assumption `onH.powergrowth`, lines 610–624). -/
structure HasPowerGrowth {d : ℕ} (T : ℝ)
    (H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ)
    (dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d)
    (α β c C : ℝ) (V : ℝ × UnitAddTorus (Fin d) → ℝ) : Prop where
  one_lt_alpha : 1 < α
  one_lt_beta : 1 < β
  c_pos : 0 < c
  C_nonneg : 0 ≤ C
  V_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d), 0 ≤ V (t, x)
  h_zero_lower : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d), ∀ m ≥ 0,
    -c⁻¹ * m ^ (β - 1) - C * V (t, x) ≤ H (t, x) 0 m
  h_zero_upper : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d), ∀ p : Vec d,
    H (t, x) p 0 ≤ c⁻¹ * ‖p‖ ^ α + C * V (t, x)
  dph_growth : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d), ∀ m ≥ 0, ∀ p : Vec d,
    ‖dpH (t, x) p m‖ ≤ c⁻¹ * ‖p‖ ^ (α - 1) + C * (V (t, x)) ^ ((α - 1) / α)
  coercive : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d), ∀ m ≥ 0, ∀ p : Vec d,
    c * (m * ‖p‖ ^ α + m ^ β) - C * (1 + m) * V (t, x) ≤
      -m * H (t, x) p m + m * inner ℝ (dpH (t, x) p m) p

/-- The Benamou–Brenier perspective integrand `L_persp(L, m, w) ∈ EReal` associated with a
spatial Lagrangian `L : ℝ^d → ℝ`, density `m : ℝ`, and momentum flux `w : ℝ^d`
(`GomesRicciardi2026`, Eq. (2.11), lines 501–505; `Card1order`, Section 2.2):
`m * L(-w / m)` for `m > 0`, `0` for `m = 0 ∧ w = 0`, and `⊤` otherwise. -/
def perspLagrangian {d : ℕ} (L : Vec d → ℝ) (m : ℝ) (w : Vec d) : EReal :=
  if 0 < m then ((m * L (-(m⁻¹ • w))) : EReal)
  else if m = 0 ∧ w = 0 then (0 : EReal)
  else ⊤

/-- Weak formulation of the continuity equation `∂_t m + div w = 0` on `(0, T) × 𝕋^d` with
initial density `m₀`, tested against a pair `(φ, ∂_t φ, ∇_x φ)` vanishing at `t = T`
(`GomesUcer2026`, Eq. (1.9), lines 268–271; `GomesRicciardi2026`, Eq. (2.9), line 490). -/
def IsWeakContinuityOn {d : ℕ} (μX : Measure (UnitAddTorus (Fin d))) (T : ℝ)
    (m₀ : UnitAddTorus (Fin d) → ℝ)
    (m : ℝ × UnitAddTorus (Fin d) → ℝ)
    (w : ℝ × UnitAddTorus (Fin d) → Vec d)
    (φ : ℝ × UnitAddTorus (Fin d) → ℝ)
    (dtφ : ℝ × UnitAddTorus (Fin d) → ℝ)
    (dxφ : ℝ × UnitAddTorus (Fin d) → Vec d) : Prop :=
  (∫ z in Ioc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin d))),
      (m z * dtφ z + inner ℝ (w z) (dxφ z)) ∂(volume.prod μX)) +
    ∫ x : UnitAddTorus (Fin d), m₀ x * φ (0, x) ∂μX = 0

/-- Weak first-order MFG solution (in the sense of Cardaliaguet–Graber and Gomes–Üçer)
for a tuple `(m, u, dt_u_ac, dx_u, u_init, u_term, m_term)` on `(0, T) × 𝕋^d`
(`Card1order`, Definition 3.1; `GomesRicciardi2026`, Definition `defmfg`, lines 779–818;
`GomesUcer2026`, Definition `def.strong.sol`, lines 243–282). -/
structure IsCardaliaguetWeakSolution {d : ℕ}
    (μX : Measure (UnitAddTorus (Fin d))) (T : ℝ)
    (H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ)
    (dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d)
    (m₀ u_T : UnitAddTorus (Fin d) → ℝ)
    (m u dt_u_ac : ℝ × UnitAddTorus (Fin d) → ℝ)
    (dx_u : ℝ × UnitAddTorus (Fin d) → Vec d)
    (u_init u_term m_term : UnitAddTorus (Fin d) → ℝ) : Prop where
  m_nonneg : ∀ᵐ z ∂(volume.prod μX).restrict (Ioc (0 : ℝ) T ×ˢ univ), 0 ≤ m z
  hj_subsol_ae : ∀ᵐ z ∂(volume.prod μX).restrict (Ioc (0 : ℝ) T ×ˢ univ),
    -dt_u_ac z + H z (dx_u z) (m z) ≤ 0
  hj_contact_ae : ∀ᵐ z ∂(volume.prod μX).restrict (Ioc (0 : ℝ) T ×ˢ univ),
    0 < m z → -dt_u_ac z + H z (dx_u z) (m z) = 0
  terminal_le : ∀ᵐ x ∂μX, u_term x ≤ u_T x
  energy_ineq :
    (∫ z in Ioc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin d))),
        m z * (dt_u_ac z - inner ℝ (dpH z (dx_u z) (m z)) (dx_u z)) ∂(volume.prod μX)) +
      (∫ x : UnitAddTorus (Fin d), m₀ x * u_init x ∂μX) -
      (∫ x : UnitAddTorus (Fin d), m_term x * u_T x ∂μX) ≤ 0

/-! ### Group 1: Pointwise Consequences of Hamiltonian Monotonicity (`MFG/Systems`) -/

/-- Under `IsMonotoneHamiltonian`, `m ↦ H(t, x, p, m)` is antitone (nonincreasing) on `[0, ∞)`
(`GomesUcer2026`, Remark `rmk:cxty`, line 557). -/
theorem hamiltonian_antitone_in_m_of_monotone {d : ℕ} {T : ℝ}
    {H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ}
    {dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d}
    (hmon : IsMonotoneHamiltonian T H dpH)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : UnitAddTorus (Fin d)) (p : Vec d)
    {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hle : m₁ ≤ m₂) :
    H (t, x) p m₂ ≤ H (t, x) p m₁ := by
  sorry

/-- Under `IsStrictlyMonotoneHamiltonian`, `m ↦ H(t, x, p, m)` is strictly decreasing on `[0, ∞)`
(`GomesUcer2026`, Assumption `onH.strict-monotone`, lines 599–601). -/
theorem hamiltonian_strictAnti_in_m_of_strictlyMonotone {d : ℕ} {T : ℝ}
    {H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ}
    {dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d}
    (hmon : IsStrictlyMonotoneHamiltonian T H dpH)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : UnitAddTorus (Fin d)) (p : Vec d)
    {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hlt : m₁ < m₂) :
    H (t, x) p m₂ < H (t, x) p m₁ := by
  sorry

/-- Under `IsMonotoneHamiltonian`, `p ↦ D_p H(t, x, p, m)` is monotone on `ℝ^d` for any `m > 0`
(`GomesUcer2026`, Remark `rmk:cxty`, line 558). -/
theorem dpH_monotone_in_p_of_monotone {d : ℕ} {T : ℝ}
    {H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ}
    {dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d}
    (hmon : IsMonotoneHamiltonian T H dpH)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : UnitAddTorus (Fin d))
    {m : ℝ} (hm : 0 < m) (p₁ p₂ : Vec d) :
    0 ≤ inner ℝ (dpH (t, x) p₁ m - dpH (t, x) p₂ m) (p₁ - p₂) := by
  sorry

/-- A separable Hamiltonian `H(t, x, p, m) = H₀(t, x, p) - f(t, x, m)` with convex `H₀(t, x, ·)`
and nondecreasing coupling `m ↦ f(t, x, m)` satisfies `IsMonotoneHamiltonian`
(`GomesRicciardi2026`, Assumptions `item2`–`item3`, lines 610–620;
`GomesUcer2026`, Section 1.5, lines 874–895). -/
theorem separable_isMonotoneHamiltonian {d : ℕ} {T : ℝ}
    (H₀ : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ)
    (dpH₀ : ℝ × UnitAddTorus (Fin d) → Vec d → Vec d)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ)
    (hconv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d), ∀ p₁ p₂ : Vec d,
      H₀ (t, x) p₂ ≥ H₀ (t, x) p₁ + inner ℝ (dpH₀ (t, x) p₁) (p₂ - p₁))
    (hf : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      MonotoneOn (f (t, x)) (Ici 0)) :
    IsMonotoneHamiltonian T (fun z p m => H₀ z p - f z m) (fun z p _ => dpH₀ z p) := by
  sorry

/-- Under `IsMonotoneHamiltonian` and `HasPowerGrowth`, the Hamiltonian admits the upper bound
`H(t, x, p, m) ≤ c⁻¹ ‖p‖^α + C V(t, x)` for all `m ≥ 0`
(`GomesUcer2026`, Eq. `res:H.upper.simple`, line 627). -/
theorem hamiltonian_upper_bound_of_powerGrowth {d : ℕ} {T : ℝ}
    {H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ}
    {dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d}
    {α β c C : ℝ} {V : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hmon : IsMonotoneHamiltonian T H dpH)
    (hpg : HasPowerGrowth T H dpH α β c C V)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : UnitAddTorus (Fin d))
    {m : ℝ} (hm : 0 ≤ m) (p : Vec d) :
    H (t, x) p m ≤ c⁻¹ * ‖p‖ ^ α + C * V (t, x) := by
  sorry

/-- Under `IsMonotoneHamiltonian` and `HasPowerGrowth`, the Legendre transform expression
`D_p H(t, x, p, m) · p - H(t, x, p, m)` is bounded below by `c (‖p‖^α + m^(β - 1)) - C(1 + m⁻¹)V(t, x)`
for all `m > 0` (`GomesUcer2026`, Eq. `dphdotp-minus-h.lower.bound`, line 631). -/
theorem legendre_lower_bound_of_powerGrowth {d : ℕ} {T : ℝ}
    {H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ}
    {dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d}
    {α β c C : ℝ} {V : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hpg : HasPowerGrowth T H dpH α β c C V)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : UnitAddTorus (Fin d))
    {m : ℝ} (hm : 0 < m) (p : Vec d) :
    c * (‖p‖ ^ α + m ^ (β - 1)) - C * (1 + m⁻¹) * V (t, x) ≤
      inner ℝ (dpH (t, x) p m) p - H (t, x) p m := by
  sorry

/-! ### Group 2: Lagrangian Flows, Continuity Equation, and Flux Regularity (`PDEBase/FokkerPlanck`) -/

/-- Nonnegativity and coercive lower bound of the Benamou–Brenier perspective integrand when
`L(v) ≥ c₀ ‖v‖^{r'} - C₀` (`GomesRicciardi2026`, Proposition `prop_regM`, lines 913–960). -/
theorem perspLagrangian_lower_bound {d : ℕ} {L : Vec d → ℝ} {r' c₀ C₀ : ℝ}
    (hL : ∀ v : Vec d, c₀ * ‖v‖ ^ r' - C₀ ≤ L v)
    {m : ℝ} (hm : 0 < m) (w : Vec d) :
    ((c₀ * m ^ (1 - r') * ‖w‖ ^ r' - C₀ * m : ℝ) : EReal) ≤ perspLagrangian L m w := by
  sorry

/-- Coercive flux integrability from finite perspective action (`GomesRicciardi2026`,
Proposition `prop_regM`, lines 913–960; `Card1order`, Lemma 2.5):
By Young's inequality, for `q > 1`, `r' > 1`, and `β = q * r' / (q + r' - 1)`,
`‖w‖^β` is controlled pointwise by the perspective kinetic energy `m^{1 - r'} ‖w‖^{r'}` and `m^q`. -/
theorem flux_pow_le_kinetic_and_density_pow {d : ℕ} {q r' : ℝ}
    (hq : 1 < q) (hr' : 1 < r') {m : ℝ} (hm : 0 < m) (w : Vec d) :
    let β := q * r' / (q + r' - 1)
    ‖w‖ ^ β ≤ (β / r') * (m ^ (1 - r') * ‖w‖ ^ r') + (1 - β / r') * m ^ q := by
  sorry

/-- Pushforward of an initial measure `μ₀` along a characteristic flow `X(t, x)` satisfies the
weak continuity equation along any test function `φ` whose material derivative along `X` is
`dtφ + ⟨b, dxφ⟩` (`Card1order`, Section 2.1; `Ambrosiogiglisav`, Chapter 8). -/
theorem lagrangian_pushforward_weakContinuity {d : ℕ}
    (μ₀ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ₀]
    {T : ℝ} (hT : 0 ≤ T)
    (X : ℝ → UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    (b : ℝ × UnitAddTorus (Fin d) → Vec d)
    (φ dtφ : ℝ × UnitAddTorus (Fin d) → ℝ)
    (dxφ : ℝ × UnitAddTorus (Fin d) → Vec d)
    (hX0 : ∀ x, X 0 x = x)
    (hφT : ∀ x, φ (T, x) = 0)
    (hchain : ∀ x : UnitAddTorus (Fin d),
      (∫ t in Ioc (0 : ℝ) T,
          (dtφ (t, X t x) + inner ℝ (b (t, X t x)) (dxφ (t, X t x))) ∂volume) =
        φ (T, X T x) - φ (0, X 0 x))
    (hint : Integrable (fun p : ℝ × UnitAddTorus (Fin d) =>
      dtφ (p.1, X p.1 p.2) + inner ℝ (b (p.1, X p.1 p.2)) (dxφ (p.1, X p.1 p.2)))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod μ₀))
    (hint0 : Integrable (fun x => φ (0, x)) μ₀) :
    (∫ t in Ioc (0 : ℝ) T,
        (∫ x : UnitAddTorus (Fin d),
          (dtφ (t, X t x) + inner ℝ (b (t, X t x)) (dxφ (t, X t x))) ∂μ₀) ∂volume) +
      ∫ x : UnitAddTorus (Fin d), φ (0, x) ∂μ₀ = 0 := by
  sorry

/-! ### Group 3: Cardaliaguet Duality, Fenchel Defect Squeezing, and VI Equivalence (`MFG/FirstOrder`) -/

/-- Pointwise Fenchel–Young inequality relating a Hamilton–Jacobi subsolution residual
`-dt_u + H(dx_u) ≤ α` and a density-flux pair `(m, w)` with `m > 0`:
`m * dt_u + ⟨w, dx_u⟩ + m * L(-w / m) + m * α ≥ 0`
(`Card1order`, Lemma 3.4 & Theorem 3.5; `GomesRicciardi2026`, Corollary `cor:dual`
& Theorem `teo:ex_mfg`, lines 1799–1839 and 2092–2159). -/
theorem pointwise_cardaliaguet_duality_ineq {d : ℕ}
    {H L : Vec d → ℝ}
    (hfenchel : ∀ p v : Vec d, inner ℝ p v - H p ≤ L v)
    {m dt_u α : ℝ} {w dx_u : Vec d}
    (hm : 0 < m)
    (hsub : -dt_u + H dx_u ≤ α) :
    0 ≤ m * dt_u + inner ℝ w dx_u + m * L (-(m⁻¹ • w)) + m * α := by
  sorry

/-- Zero duality defect characterization: when the Fenchel inequality holds and
`m * dt_u + ⟨w, dx_u⟩ + m * L(-w / m) + m * α = 0` with `m > 0` and `-dt_u + H(dx_u) ≤ α`,
both the Hamilton–Jacobi contact equality `-dt_u + H(dx_u) = α` and the Legendre optimality identity
`L(-w / m) + H(dx_u) = -⟨w / m, dx_u⟩` hold
(`Card1order`, Theorem 3.5; `GomesRicciardi2026`, Theorem `teo:ex_mfg`, lines 2110–2155). -/
theorem eq_contact_and_legendre_of_duality_eq_zero {d : ℕ}
    {H L : Vec d → ℝ}
    (hfenchel : ∀ p v : Vec d, inner ℝ p v - H p ≤ L v)
    {m dt_u α : ℝ} {w dx_u : Vec d}
    (hm : 0 < m)
    (hsub : -dt_u + H dx_u ≤ α)
    (heq : m * dt_u + inner ℝ w dx_u + m * L (-(m⁻¹ • w)) + m * α = 0) :
    -dt_u + H dx_u = α ∧ L (-(m⁻¹ • w)) + H dx_u = -inner ℝ (m⁻¹ • w) dx_u := by
  sorry

/-- Pointwise variational inequality step (`GomesUcer2026`, Lemma `strong.is.weak`, lines 563–593):
At any point `z = (t, x)` where `m ≥ 0`, `-dt_u + H(z, dx_u, m) ≤ 0`, and
`m > 0 → -dt_u + H(z, dx_u, m) = 0`, for any test density `μ ≥ 0` and test gradient `dx_v`,
the monotone operator pairing dominates the single-agent test pairing. -/
theorem pointwise_strong_implies_vi_ineq {d : ℕ} {T : ℝ}
    {H : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → ℝ}
    {dpH : ℝ × UnitAddTorus (Fin d) → Vec d → ℝ → Vec d}
    (hmon : IsMonotoneHamiltonian T H dpH)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : UnitAddTorus (Fin d))
    {m μ dt_u : ℝ} {dx_u dx_v : Vec d}
    (hm : 0 ≤ m) (hμ : 0 ≤ μ)
    (hsub : -dt_u + H (t, x) dx_u m ≤ 0)
    (hcont : 0 < m → -dt_u + H (t, x) dx_u m = 0) :
    m * (dt_u - inner ℝ (dpH (t, x) dx_u m) dx_u) ≤
      μ * dt_u - m * inner ℝ (dpH (t, x) dx_u m) dx_v +
        (m - μ) * H (t, x) dx_v μ +
        inner ℝ (μ • dpH (t, x) dx_v μ) (dx_u - dx_v) := by
  sorry

end MFG.FirstOrder
```

---

## 4. Deliverable Groups Mapped to `book/structure.toml`

Each deliverable group contains 2–6 self-contained results, ordered from smallest/most foundational to full PDE/MFG theorems, and mapped to its exact chapter in `book/structure.toml`.

### Group 1 (`MFG/Systems` — `lean/MFG/Systems/MonotoneHamiltonian.lean`)
**Pointwise Lasry–Lions Monotonicity and Coercivity of First-Order Hamiltonians** (6 results, zero PDE dependencies):
1. `hamiltonian_antitone_in_m_of_monotone`: $m \mapsto H(t, x, p, m)$ is antitone on $[0, \infty)$ under `IsMonotoneHamiltonian` (`GomesUcer2026` Remark `rmk:cxty`, line 557).
2. `hamiltonian_strictAnti_in_m_of_strictlyMonotone`: strict antitonicity in $m$ under `IsStrictlyMonotoneHamiltonian` (`GomesUcer2026` line 599).
3. `dpH_monotone_in_p_of_monotone`: $p \mapsto D_p H(t, x, p, m)$ is monotone for $m > 0$ (`GomesUcer2026` line 558).
4. `separable_isMonotoneHamiltonian`: separable $H(t, x, p, m) = H_0(t, x, p) - f(t, x, m)$ with convex $H_0$ and nondecreasing $f$ satisfies `IsMonotoneHamiltonian` (and strictly so if $f$ is strictly increasing; `GomesRicciardi2026` lines 610–620; `GomesUcer2026` lines 874–895).
5. `hamiltonian_upper_bound_of_powerGrowth`: $H(t, x, p, m) \le c^{-1}\|p\|^\alpha + C V(t, x)$ (`GomesUcer2026` line 627).
6. `legendre_lower_bound_of_powerGrowth`: $\langle D_p H(t, x, p, m), p\rangle - H(t, x, p, m) \ge c(\|p\|^\alpha + m^{\beta-1}) - C(1 + m^{-1})V(t, x)$ (`GomesUcer2026` line 631).

### Group 2 (`PDEBase/FokkerPlanck` — `lean/PDEBase/FokkerPlanck/ContinuityEquation.lean`)
**Lagrangian Flows, Weak Continuity Equation, and Perspective Flux Regularity** (5 results):
1. `perspLagrangian_convex_and_lsc`: `perspLagrangian L` is jointly convex and lower semicontinuous on $\mathbb{R} \times \mathbb{R}^d$ via its representation as a supremum of affine functions $a m + \langle b, w\rangle$ over $a + H(b) \le 0$ (`Card1order` §2.2; `GomesRicciardi2026` Eq. (2.11)).
2. `perspLagrangian_lower_bound`: coercive lower bound $c_0 m^{1-r'}\|w\|^{r'} - C_0 m \le L_{\text{persp}}(L, m, w)$ for $m > 0$.
3. `flux_pow_le_kinetic_and_density_pow` & `flux_memLp_of_finite_perspective_action`: if $m \in L^q(Q)$ ($q > 1$) is nonnegative and $\iint_Q L_{\text{persp}}(L, m, w) < \infty$, then $w \in L^\beta(Q; \mathbb{R}^d)$ with $\beta = \frac{q r'}{q + r' - 1} = \frac{qr}{qr - q + 1}$ (`GomesRicciardi2026` Proposition `prop_regM`, lines 913–960; `Card1order` Lemma 2.5).
4. `lagrangian_pushforward_weakContinuity`: pushforward $m_t = X(t, \cdot)_\# \mu_0$ along a characteristic flow $X$ of velocity field $b$ satisfies `IsWeakContinuityOn` with flux $w = b m$ (`Card1order` §2.1; `Ambrosiogiglisav` Ch. 8).
5. `weakContinuity_slice_pairing` & `weakContinuity_mass_conservation`: time-slice distributional trace identity $\int_{\mathbb{T}^d} \varphi(t_2) m(t_2) - \int_{\mathbb{T}^d} \varphi(t_1) m(t_1) = \int_{t_1}^{t_2}\int_{\mathbb{T}^d} (m \partial_t \varphi + \langle w, \nabla \varphi\rangle)$ and conservation of total mass $\int_{\mathbb{T}^d} m(t) = \int_{\mathbb{T}^d} m_0$ (`GomesRicciardi2026` Proposition `pro33`, lines 974–1068, & Eq. `stimamL1`, line 908).

### Group 3 (`MFG/Potential` — `lean/MFG/Potential/PrimalDualFirstOrder.lean`)
**Coupling Conjugate Properties and Primal-Dual Variational Pairing** (4 results):
1. `couplingConjugate_eq_zero_of_le_f_zero`: for $F(m) = \int_0^m f(s)\,ds$ with continuous nondecreasing $f$ on $[0, \infty)$ and $F(m) = +\infty$ for $m < 0$, the conjugate $F^*(\alpha) = \sup_{m \ge 0}(\alpha m - F(m))$ vanishes for all $\alpha \le f(0)$ (`GomesRicciardi2026` Remark `rem23`, `vanish_Fstar`, line 653).
2. `couplingConjugate_growth`: two-sided $L^p$ power growth $c_1 (\alpha - f(0))_+^p - C_1 \le F^*(\alpha) \le c_2 (\alpha - f(0))_+^p + C_2$ (`GomesRicciardi2026` Eq. `growth_Fstar`, line 655).
3. `classical_mfg_solves_primal_dual`: any classical solution $(u, m)$ of the separable first-order MFG system minimizes the primal subsolution functional $\mathcal{I}$ and maximizes the dual continuity functional $-\mathcal{M}$ with $\mathcal{I}(u) = -\mathcal{M}(m, -m D_p H(\nabla u))$ (`GomesRicciardi2026` Proposition `pro_1promfg`, lines 851–898; `Card1order` Prop. 3.2).
4. `firstOrder_fenchel_rockafellar_duality`: zero duality gap $\inf_{(u, \alpha)} \mathcal{I}(u, \alpha) = \sup_{(m, w)} (-\mathcal{M}(m, w))$ on the periodic cylinder via the abstract Fenchel–Rockafellar theorem from `docs/CONVEX_DUALITY_PLAN.md` (`Card1order` Thm. 2.6; `GomesRicciardi2026` Thm. `duality`, line 1108).

### Group 4 (`MFG/FirstOrder` & `MFG/Weak` — `lean/MFG/FirstOrder/CardaliaguetWeak.lean`)
**Cardaliaguet Weak Solutions, Duality Defect Squeezing, and Monotone VI Equivalence** (5 results):
1. `pointwise_cardaliaguet_duality_ineq` & `integral_cardaliaguet_duality_ineq`: for any BV subsolution $-u_t + H(t, x, \nabla u) \le \alpha$ with $u(T, \cdot) \le u_T$ and any nonnegative weak continuity pair $(m, w)$,
   $$\int_{\mathbb{T}^d} u(0) m_0 - \int_{\mathbb{T}^d} u_T m(T) \le \iint_Q \bigl(L_{\text{persp}}(t, x, m, w) + m \alpha\bigr)\,dx\,dt$$
   (`Card1order` Lemma 3.4; `GomesRicciardi2026` Corollary `cor:dual`, lines 1799–1839).
2. `eq_contact_and_legendre_of_duality_eq_zero`: pointwise characterization of zero duality defect (`Card1order` Thm. 3.5; `GomesRicciardi2026` lines 2110–2155).
3. `cardaliaguetWeakSolution_iff_primalDualMinimizer`: a pair $(u, m)$ is a Cardaliaguet weak solution of the separable first-order MFG system if and only if $u$ minimizes the relaxed primal functional $\mathcal{I}_{\text{rel}}$ and $(m, -m D_p H(\nabla u))$ minimizes $\mathcal{M}$ (`Card1order` Thm. 3.5; `cardaliaguetMeanFieldGames2014` Thm. 3.3; `GomesRicciardi2026` Thm. `teo:ex_mfg` lines 2047–2162 & Prop. `reverse` lines 2164–2225).
4. `pointwise_strong_implies_vi_ineq` & `cardaliaguetWeak_implies_viSolution`: under `IsMonotoneHamiltonian`, every Cardaliaguet/Gomes–Üçer MFG solution satisfies the monotone variational inequality against smooth test pairs (`GomesUcer2026` Lemma `strong.is.weak`, lines 563–593).
5. `subsolution_one_sided_time_holder`: one-sided temporal $C^{0, \gamma}$ Hölder bound $u(t_1, x) - u(t_2, x) \le C |t_2 - t_1|^\gamma$ ($t_1 < t_2$) for HJ subsolutions with $-u_t + H(t, x, \nabla u) \le f \in L^q(Q)$ (`Card1order` Lemma 3.3; `GomesRicciardi2026` Lemma `lem:holder`, lines 1676–1735).

### Group 5 (`MFG/FirstOrder` — `lean/MFG/FirstOrder/DensityRegularity.lean` & `VanishingViscosity.lean`)
**Density Regularity and Vanishing Viscosity Limit** (4 results):
1. `translation_monotonicity_cross_estimate`: testing the Lasry–Lions monotonicity identity between $(m, u)$ and its spatial shift $(m(\cdot, \cdot + y), u(\cdot, \cdot + y))$ bounds the integrated shifted monotonicity defect by $O(|y|^2)$ (`graber2017sobolev`; `GomesUcer2026` Proposition `cross-estimate`, lines 1900–1951).
2. `sobolev_power_density_of_translation_estimate`: when $H(t, x, p, m) = H_0(t, x, p) - c m^{\beta-1}$, the translation monotonicity bound implies $\nabla(m^{\beta/2}) \in L^2(Q)$ via the difference-quotient criterion (`graber2017sobolev`).
3. `displacement_convexity_entropy_ dissipation`: along classical/smooth solutions of the first-order system on $\mathbb{T}^d$, for convex $U : [0, \infty) \to \mathbb{R}$ with $P(m) = m U'(m) - U(m)$,
   $$\frac{d}{dt}\int_{\mathbb{T}^d} U(m)\,dx + \int_{\mathbb{T}^d} P'(m)\,\nabla m \cdot D^2_{pp} H(\nabla u)\, D^2 u \cdot \nabla m\,dx \le 0$$
   (`gomes2018displacement`; `LavSantambrogio2017`).
4. `vanishing_viscosity_to_vi_solution`: weak cluster points as $\varepsilon \downarrow 0^+$ of viscous solutions $(m^\varepsilon, u^\varepsilon)$ under `IsMonotoneHamiltonian` and `HasPowerGrowth` satisfy the first-order monotone variational inequality (`book.md` line 65; `cardaliaguetIntroductionMeanField2020`).

### Group 6 (`MFG/Uniqueness` — `lean/MFG/Uniqueness/FirstOrderUniqueness.lean`)
**Partial Uniqueness of Density and Active-Support Gradient** (3 results):
1. `unique_density_of_strictlyMonotoneHamiltonian`: under `IsStrictlyMonotoneHamiltonian`, any two Cardaliaguet weak solutions $(u_1, m_1)$ and $(u_2, m_2)$ with the same initial density $m_0$ and terminal value $u_T$ satisfy $m_1 = m_2$ a.e. on $Q$ (`Card1order` Thm. 3.6; `GomesRicciardi2026` Thm. `uniq_var3`, lines 2276–2341; `GomesUcer2026` Remark line 601).
2. `unique_coupling_eval_of_separable`: for separable $H_0(t, x, p) - f(t, x, m)$ with nondecreasing $f$, $f(t, x, m_1) = f(t, x, m_2)$ a.e. even when $f$ is not strictly increasing (`GomesRicciardi2026` Thm. `uniq_var3`, line 2315).
3. `unique_gradient_on_density_support`: if $p \mapsto H_0(t, x, p)$ is strictly convex, then $\nabla u_1 = \nabla u_2$ a.e. on $\{m > 0\}$ (`Card1order` Thm. 3.6; `GomesRicciardi2026` Thm. `uniq_var3`, line 2279).

---

### Summary Table: Library (`MFG/*`, `PDEBase/*`) vs. Paper Packages (`Papers/*`)

| Mathematical Component | Target Location in `book/structure.toml` | Reason |
|---|---|---|
| Pointwise Lasry–Lions monotonicity `IsMonotoneHamiltonian`, antitonicity in $m$, convexity in $p$, power growth bounds | `MFG/Systems` | Shared across stationary (`FerreiraGomesTada2021`), time-dependent non-separable (`GomesUcer2026`), and separable (`GomesRicciardi2026`) MFGs |
| Characteristic flow pushforward, weak continuity equation, Benamou–Brenier perspective integrand $L_{\text{persp}}$, coercive flux bound $w \in L^\beta$, time-slice trace pairing | `PDEBase/FokkerPlanck` | General first-order transport / continuity PDE theory independent of Hamilton–Jacobi coupling |
| Coupling conjugate $F^*$, primal-dual functional definitions, Fenchel–Rockafellar duality on periodic cylinder | `MFG/Potential` | General variational MFG principle (Kantorovich / Benamou–Brenier relaxation) |
| Cardaliaguet weak solution definition, Fenchel defect squeezing, equivalence with primal-dual minimizers and VI solutions, subsolution Hölder regularity, translation Sobolev density regularity, vanishing viscosity | `MFG/FirstOrder` & `MFG/Weak` | Core chapter on first-order mean-field games |
| Uniqueness of $m$ under strict coupling monotonicity and of $\nabla u$ on $\{m > 0\}$ under strict Hamiltonian convexity | `MFG/Uniqueness` | Standard Lasry–Lions uniqueness for first-order weak solutions |
| High-order cross-term deviation assumptions (`onH.high-order-p.has-no-m`, `onH.remedy-bound`, etc.), space-time $\gamma$-Laplacian regularization, maximal value function $u$ via PDE constraint maximization | `Papers/GomesUcer2026` | Specific to the non-separable existence and optimal selection proof of Gomes–Üçer (2026) |
| Non-homogeneous Neumann inflow $m H_p \cdot \nu = j \ge 0$ on $\partial\Omega \subset \mathbb{R}^N$, boundary work integral $\iint_{\partial\Omega} u j$, boundary collar reflection/extension compactification | `Papers/GomesRicciardi2026` | Specific to the bounded-domain Neumann inflow setting of Gomes–Ricciardi (2026) |

---

## 5. Neutral Notes on Source Imprecisions and Formalization Resolutions

1. **Extended-real integrals vs. explicit integrability in variational inequalities (`GomesUcer2026`, Definition `def.weak.sol`, lines 328–346)**:
   - *Source text*: In `GomesUcer2026`, Eq. `weak-sol` (lines 331–336) writes the monotone variational inequality for $(m, u) \in L^\beta(Q) \times L^\alpha(0, T; W^{1,\alpha}(\mathbb{T}^d))$ without assuming $m H(t, x, Du, m)$ or $m D_p H(t, x, Du, m) \cdot Du$ is in $L^1(Q)$; Remark lines 341–346 notes that the integral can be $-\infty$ because its positive part is integrable by `onH.powergrowth`.
   - *Formalization resolution*: In Lean 4, Bochner `∫` returns `0` for non-integrable functions (which would make an inequalityvacuously true or false). Therefore, in `MFG/Weak` and `Papers/GomesUcer2026`, the extended-real formulation must either use `lintegral` on positive/negative parts (`∫⁻ z, ENNReal.ofReal (...)`) or include the explicit integrability hypothesis proven in `GomesUcer2026` Lemma `lem:est1` (`m H(·, Du, m) ∈ L¹(Q)` and `m D_p H(·, Du, m) · Du ∈ L¹(Q)`), which holds for every constructed VI solution.

2. **Vacuum convention in the Benamou–Brenier perspective integrand (`GomesRicciardi2026`, Eq. `def:M`, lines 497–505)**:
   - *Source text*: `GomesRicciardi2026` writes $m L(x, -w/m)$ inside $\iint_{Q_T} \bigl(m L(x, -w/m) + F(t, x, m)\bigr)\,dx\,dt$ and specifies in prose (lines 501–505) that when $m = 0$, the integrand is $0$ if $w = 0$ and $+\infty$ if $w \ne 0$.
   - *Formalization resolution*: In Lean 4, real division `w / 0` evaluates to `0`, which would silently assign `0 * L(0) = 0` even when $w \ne 0$ and $m = 0$ (losing coercivity of $w$ on $\{m = 0\}$). Using `perspLagrangian` valued in `EReal` (or pairing `(m, w)` with the explicit condition `∀ᵐ z, m z = 0 → w z = 0` alongside the real integrand `if 0 < m z then m z * L (-(m z)⁻¹ • w z) else 0`) prevents vacuous division by zero at vacuum points.

3. **Typo in line-by-line integration by parts of the duality inequality (`GomesRicciardi2026`, Corollary `cor:dual`, lines 1824–1831)**:
   - *Source text*: In the proof of Corollary `cor:dual` (`final_version.tex` line 1825), the intermediate display writes $\le \iint_{Q_T} m\,du_t + \iint_{Q_T} m H_p(x, \nabla u)\,dx\,dt$ (missing $\cdot \nabla u$ or replacing $\nabla u \cdot w$) before substituting $m L(x, -w/m) \ge -w \cdot \nabla u - m H(x, \nabla u)$ in the next line (line 1830).
   - *Formalization resolution*: The statement of Corollary `cor:dual` (line 1802) is completely unaffected; the formal proof combines the cylinder Green/integration-by-parts identity (`sobolev_time_green` / `bv_cylinder_green_time`) directly with `pointwise_cardaliaguet_duality_ineq`.

4. **Measure pairing of density $m \in L^q$ with singular time derivative $u_t^{\text{s}}$ (`GomesUcer2026` lines 275–305; `GomesRicciardi2026` lines 2080–2158)**:
   - *Source text*: Both papers explain heuristically that $\iint_Q m\,du_t^{\text{s}} = 0$ on $\{m > 0\}$, even though $m \in L^q(Q)$ is only defined up to Lebesgue null sets whereas $u_t^{\text{s}}$ is concentrated on a Lebesgue null set. Both papers therefore avoid writing $\iint_Q m\,du_t^{\text{s}}$ in their rigorous definitions (`GomesUcer2026` Eq. `def:singular-and-terminal`, line 275; `GomesRicciardi2026` Eq. `dual_eq`, line 811), using instead only the Lebesgue-integrable absolutely continuous density $u_t^{\text{ac}}$ together with the boundary traces $u(0, \cdot)$ and $u_T$.
   - *Formalization resolution*: `IsCardaliaguetWeakSolution` follows the rigorous formulation in both papers (`def:singular-and-terminal` / `dual_eq`), referencing only the Radon–Nikodym derivative `dt_u_ac` with respect to cylinder Lebesgue measure and the initial/terminal trace functions `u_init`, `u_term`, without requiring a pointwise pairing between $m \in L^q$ and the singular measure $u_t^{\text{s}}$.
