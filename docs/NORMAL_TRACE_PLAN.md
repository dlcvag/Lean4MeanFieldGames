# Normal Traces of Divergence-Measure Fields and Continuity-Equation Slices Plan

**Task:** `NORMAL-TRACE-PLAN`  
**Branch:** `work/NORMAL-TRACE-PLAN`  
**Base commit:** `83710f8a74fe4f6e7ef6dac89f5402b6563b528f`

This document plans the formalization of:

1. **Divergence-measure fields $\mathcal{DM}^\theta(\Omega)$** ($1 \le \theta \le \infty$) on open sets and bounded Lipschitz/box domains in $\mathbb{R}^d$, their extension-independent boundary normal-trace functionals, the $L^\infty(\partial\Omega; \mathcal{H}^{d-1})$ normal-trace theorem for $\mathcal{DM}^\infty(\Omega)$, and the Gauss–Green formula with normal traces (`AnalysisBase/Domains`, following Chen & Frid, `ChenFrid2001`, §§1–3, and Ambrosio–Fusco–Pallara, `AFP2000`, Ch. 3);
2. **Space-time cylinder normal-trace decomposition** on $(0, T) \times \Omega$ into horizontal time-slice traces and lateral boundary normal traces (`AnalysisBase/Domains`);
3. **Continuity-equation corollaries** (`PDEBase/FokkerPlanck`, following Ambrosio–Gigli–Savaré, `Ambrosiogiglisav`, §8.1, and Gomes–Ricciardi, `GomesRicciardi2026`, §3): existence and uniqueness of a narrowly continuous curve of nonnegative finite Borel measures $t \mapsto \mu_t$ on $[0, T]$, mass conservation / inflow mass balance, subcylinder Gauss–Green formulas on $[s, t] \times \mathbb{T}^d$ and $[s, t] \times \Omega$, and $L^q$-slice identification at Lebesgue times, both on the periodic cylinder (`Spec/Sobolev/Cylinder.lean`, `docs/CYLINDER_SOBOLEV.md`) and on bounded Lipschitz/box cylinders (`docs/LIPSCHITZ_DOMAIN_PLAN.md`, `docs/GR_DOMAIN_PLAN.md`).

Every proposed Lean 4 definition (with complete non-`sorry` bodies) and theorem signature (with `by sorry`) in Section 3 has been elaborated and compiled with `set_option autoImplicit false` against the pinned Mathlib (`v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`) and project `Spec` modules (`AnalysisBase.Spec.BoundedVariation.Basic`, `AnalysisBase.Spec.Sobolev.Cylinder`) in an external scratch file outside the repository.

---

## 1. What the Papers Need

### 1.1 Gomes–Ricciardi (`GomesRicciardi2026`)

Source: `literature/papers/GomesRicciardi2026/final_version.tex` (2,443 lines, SHA-256 `5d1479733b76680bd2354ad31c2a21e0c0503564368cdde5d8942eb0ce7fdba3`) and `paper_registry/analysis/GomesRicciardi2026-graph.md`.

Gomes and Ricciardi study first-order potential Mean-Field Games with inflow boundary conditions on a space-time cylinder $Q_T = (0, T) \times \Omega \subset \mathbb{R}^{N+1}$ ($\Omega \subset \mathbb{R}^N$ bounded open, specialized to $(0, 1)^N$ in A9 at line 708 or bounded Lipschitz/smooth domain in general), with parabolic boundary $\partial_p Q_T = (\{0\} \times \Omega) \cup \Sigma_T$ where $\Sigma_T = (0, T) \times \partial\Omega$, initial density $m_0 \ge 0$, and inward boundary flux $j \ge 0$ on $\Sigma_T$:

1. **Weak inflow continuity equation (`eq:fp`, lines 481–486; `either`, lines 490–492; `solitem3`, lines 801–809):**
   For $(m, w) \in L^1(Q_T) \times L^1(Q_T; \mathbb{R}^N)$ with $m \ge 0$, the system $m_t + \operatorname{div}_x w = 0$ in $Q_T$, $m(0, x) = m_0(x)$ in $\Omega$, and $-w \cdot \nu = j$ on $\Sigma_T$ ($\nu$ the outward unit normal to $\Omega$, line 488) is defined weakly by requiring, for every $\xi \in W^{1,\infty}(Q_T)$ with $\xi(T, \cdot) = 0$,
   $$\int_0^T\!\!\int_\Omega (m\,\xi_t + w \cdot \nabla\xi)\,dx\,dt + \int_\Omega \xi(0, x)\,m_0(x)\,dx + \int_0^T\!\!\int_{\partial\Omega} j\,\xi\,d\mathcal{H}^{N-1}\,dt = 0.$$
   Notice that the initial trace $m_0$ and lateral normal trace $-w \cdot \nu = j$ are **built directly into the weak formulation** via testing against terminal-zero functions that do not vanish on $\{0\} \times \Omega$ or $\Sigma_T$.
2. **Inflow mass balance (`stimamL1`, lines 906–910; `u:mass-balance`):**
   Testing `either` with $\xi(t, x) = T - t$ yields
   $$\|m\|_{L^1(Q_T)} = \iint_{Q_T} m\,dx\,dt = \int_\Omega T m_0\,dx + \int_0^T\!\!\int_{\partial\Omega} (T - t) j\,d\mathcal{H}^{N-1}\,dt \le T\bigl(\|m_0\|_{L^1(\Omega)} + \|j\|_{L^1(\Sigma_T)}\bigr).$$
3. **Space-time $L^\theta$ integrability of finite-action pairs (`prop_regM`, lines 913–971):**
   If $(m, w)$ has finite dual action $\mathcal{M}(m, w) < +\infty$, coercivity of $F^*$ and superlinearity of $L(x, v) = H^*(x, -v)$ imply $m \in L^q(Q_T)$ ($q > 1$) and $w \in L^\beta(Q_T; \mathbb{R}^N)$ with $\beta = \frac{qr}{qr - q + 1} \in (1, q)$, so the space-time field $\boldsymbol{\rho} := (m, w)$ lies in $L^\theta(Q_T; \mathbb{R}^{N+1})$ with $\theta = \beta = \min(q, \beta) > 1$ (lines 968–971, 1092) and satisfies $\mathbf{div}_{(t,x)}\,\boldsymbol{\rho} = m_t + \operatorname{div}_x w = 0$ in $\mathcal{D}'(Q_T)$.
4. **Canonical time-slice trace at every $t \in (0, T]$ (`pro33`, lines 974–996; `defmt`, lines 993–995; `gap:normal-trace`):**
   Proposition 3.3 (`pro33`) asserts that any divergence-free $\boldsymbol{\rho} = (m, w) \in L^\theta(Q_T; \mathbb{R}^{N+1})$ ($\theta > 1$) solving `either` induces a well-defined spatial distribution $m(t)$ at **every** $t \in (0, T]$ (in particular at the terminal time $t = T$). In lines 980–995, the authors invoke Sohr (`Sohr`, Lemma II.1.2.2) to obtain a normal trace $\operatorname{tr}(\boldsymbol{\rho}) \in (W^{1/\theta, \theta'}(\partial_p Q_t))'$ on $Q_t = (0, t) \times \Omega$ and define $\langle m(t), \phi \rangle$ via Gauss–Green on $Q_t$ against time-independent $\tilde\phi(s, x) = \phi(x)$.
   - **Key mathematical simplification for Lean (see §§2.4 and 5.1):** One does **not** need fractional Sobolev trace spaces $W^{1/\theta, \theta'}(\partial_p Q_t)$ on piecewise-Lipschitz cylinder boundaries to construct $m(t)$ or prove `generalformula`. As GR's own cutoff calculation in lines 1010–1044 (`eq:RHS`, lines 1036–1043) shows, testing `either` against $\eta_\varepsilon(s)\psi(x)$ directly yields the explicit functional
     $$\mathcal{R}_t(\psi) := \int_\Omega \psi(x) m_0(x)\,dx + \int_0^t\!\!\int_\Omega w(s, x) \cdot \nabla\psi(x)\,dx\,ds + \int_0^t\!\!\int_{\partial\Omega} j(s, x)\psi(x)\,d\mathcal{H}^{N-1}\,ds,$$
     which is continuous in $t \in [0, T]$ even for $\theta = 1$, $(1 - 1/\theta)$-Hölder continuous when $w \in L^\theta$ and $j \in L^\theta_t L^1_x$, agrees with $\int_\Omega \psi(x) m(t, x)\,dx$ at a.e. $t \in (0, T)$, and—because $m \ge 0$ a.e. on a dense conull set of times—extends by uniform density of $C^1(\overline\Omega)$ in $C(\overline\Omega)$ and Riesz–Markov–Kakutani to a **unique narrowly continuous curve of finite nonnegative Borel measures** $\mu_t \in \mathcal{M}_+(\overline\Omega)$ on $[0, T]$.
5. **Subcylinder Gauss–Green formula (`generalformula`, Corollary at lines 1000–1065; `gap:slice-tests`):**
   For every $t \in (0, T]$ and every $\xi \in W^{1,\infty}(Q_T)$ (not vanishing at $t$),
   $$\int_\Omega \xi(t, x)\,m(t, dx) - \int_\Omega \xi(0, x) m_0(x)\,dx = \int_0^t\!\!\int_\Omega (m\,\xi_s + w \cdot \nabla\xi)\,dx\,ds + \int_0^t\!\!\int_{\partial\Omega} j\,\xi\,d\mathcal{H}^{N-1}\,ds,$$
   and by subtracting $[0, s]$ from $[0, t]$, the corresponding formula on $[s, t] \times \Omega$ (used on $[t, T] \times \Omega$ in Lemma 8.1, line 2266).
6. **Terminal pairing, weak sequential continuity, and $L^q$-slice identification (`remark35`, lines 1071–1093; `dualityA`, lines 1214–1254; `cor:dual`, lines 1799–1837; `teo:ex_mfg`, lines 2061–2101; `reverse`, lines 2185–2217; `lem81`, lines 2232–2273; `gap:slice-product`):**
   - `remark35` (`eq:seconda`, line 1073), `dualityA` (line 1226), `cor:dual` (line 1817), `teo:ex_mfg` (line 2069), and `reverse` (line 2195) evaluate the terminal cost $\int_{\overline\Omega} u_T\,d\mu_T$ for $u_T \in C^1(\overline\Omega)$ (or $W^{1,\infty}(\Omega)$) and pass to weak limits in $(m_k, w_k) \rightharpoonup (m, w)$.
   - Lemma 8.1 (`lem81`, `gen_dual_eq`, lines 2232–2273) fixes a Lebesgue time $t \in (0, T)$ where the bulk representative satisfies $m(t, \cdot) \in L^q(\Omega)$ and $v^n(t, \cdot) \to u(t, \cdot)$ in $L^{q'}(\Omega)$ (lines 2254–2260), requiring that the trace measure $\mu_t$ agrees at a.e. $t \in (0, T)$ with the absolutely continuous measure $m(t, \cdot)\,\mathcal{L}^N\llcorner\Omega$ so that $\int_{\overline\Omega} v^n(t, x)\,d\mu_t(x) \to \int_\Omega u(t, x) m(t, x)\,dx$.

### 1.2 Gomes–Üçer (`GomesUcer2026`)

Sources: `literature/papers/GomesUcer2026/main.tex` (3,879 lines, SHA-256 `892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`), `literature/papers/GomesUcer2026/appendices.tex` (SHA-256 `f844ad999eb98f46a5182cb286c1f251b7dc6c96306f040736884880222f4b17`), and `paper_registry/analysis/GomesUcer2026-graph.md`.

Gomes and Üçer work on the periodic space-time cylinder $Q = (0, T) \times \mathbb{T}^d$ (no lateral boundary):

1. **Weak periodic transport equation (`def:transport-strong`, `main.tex:268–271`; `basic-integrability`, `main.tex:249`; `integrability.further.m`, `main.tex:357`):**
   With $m \in L^1(Q; \mathbb{R}_0^+)$ (upgraded to $L^\beta(Q)$ in Theorem 1.6, line 357) and flux $w := -m D_p H(t, x, Du, m) \in L^1(Q; \mathbb{R}^d)$ (upgraded to $L^\theta(Q; \mathbb{R}^d)$ with $\theta = \frac{\alpha\beta}{\alpha\beta - \alpha + 1} > 1$ via Hölder from $m \in L^\beta$ and $m|Du|^\alpha \in L^1$), $\partial_t m + \operatorname{div}_x w = 0$ with $m(0, \cdot) = m_0$ is formulated against all $\varphi \in C^1(\bar Q)$ with $\varphi(T, \cdot) = 0$ as
   $$-\int_Q m\,\partial_t\varphi\,dx\,dt + \int_Q m D_p H(t, x, Du, m) \cdot D\varphi\,dx\,dt - \int_{\mathbb{T}^d} \varphi(0, x) m_0(x)\,dx = 0.$$
2. **Terminal-trace interpretation and mass conservation (`main.tex:275–305`, `1565`, `1610`, `1745–1760`, `2743–2810`, `3731–3795`):**
   - Remark at `main.tex:284–305` motivates the complementarity condition `def:singular-and-terminal` (lines 275–280) via the terminal trace $m(T, \cdot)$ paired with $u_T - u(T, \cdot)$.
   - Regularized solutions satisfy `transport-strong-epsi` (line 1565) and slice mass conservation $\int_{\mathbb{T}^d} m^\varepsilon(t, x)\,dx = \int_{\mathbb{T}^d} m_0(x)\,dx$ (lines 1610, 1745–1760).
   - Stage 5 (`lem:transport-tested-upsilon.minus.u`, lines 2743–2810) and Appendix (`lem:upsilontest-wo-mintegr`, lines 3731–3795) test the periodic continuity equation against time-mollified BV differences $v - u$.
3. **Relaxed optimal control and weak duality (`appendices.tex:310–355`, `eq:relaxed-continuity` lines 321–323, `eq:relaxed-cost` lines 325–327, `prop:weak-duality` lines 329–350):**
   Admissible relaxed controls $(\rho, v)$ satisfy $\partial_t \rho + \operatorname{div}_x(\rho v) = 0$ on $(0, T) \times \mathbb{T}^d$ with $\rho \in L^\infty(0, T; \mathcal{P}(\mathbb{T}^d))$ and finite action $\int_0^T\!\!\int_{\mathbb{T}^d} \rho|v|^{\alpha'}\,dx\,dt < \infty$ (hence flux $w = \rho v \in L^1((0, T) \times \mathbb{T}^d; \mathbb{R}^d)$ by Hölder), and `eq:relaxed-cost` / `prop:weak-duality` evaluate both the terminal trace pairing $\int_{\mathbb{T}^d} u_T(x)\,d\rho(T, x)$ and the initial trace pairing $\int_{\mathbb{T}^d} w(0, x)\,d\rho_0(x)$ via subcylinder integration by parts.

### 1.3 Other Registered Papers

- **`FerreiraGomesUcer2025`** and **`FerreiraGomesTada2021`**: Stationary periodic problems on $\mathbb{T}^d$ ($\operatorname{div}(m D_p H) = 0$ with no time slices and no spatial boundary).
- **`GomesPimentelSanchezMorgado2015`** and **`GomesPimentelSanchezMorgado2016`**: Smooth classical second-order solutions on $[0, T] \times \mathbb{T}^d$, where classical integration by parts (`CylinderGreen.green_c1`) already suffices.

---

## 2. What Mathlib, `lean/`, and Read-Only Siblings Already Have

All declarations below were verified by searching `.lake/packages/mathlib`, `lean/` (both on this branch and on `main`), `.lake/packages/TauCeti` on `main`, and the sibling repositories (`stationary MFG`, `WeakStrongUniqueness`, `EllipticPDE`, `DeGiorgi`).

### 2.1 Pinned Mathlib (`v4.35.0`, commit `56a005855ea1`)

- **Classical box divergence theorem (`Mathlib/Analysis/BoxIntegral/DivergenceTheorem.lean`, `Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean`):**
  - `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` and `integral_divergence_of_hasFDerivAt_off_countable'` (Gauss–Green on `Icc a b ⊆ Fin (n + 1) → ℝ` for continuous vector fields differentiable off a countable set with integrable divergence).
  - `MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le` (2D rectangle divergence theorem).
  - **Gap:** Mathlib has **no** divergence-measure space $\mathcal{DM}^\theta(\Omega)$, **no** normal-trace operator or boundary functional, **no** Lipschitz-domain Gauss–Green theorem, and **no** continuity-equation slice representative theorem.
- **Signed/vector measures, Riesz–Markov–Kakutani, and narrow convergence (`Mathlib/MeasureTheory/`):**
  - `MeasureTheory.VectorMeasure`, `MeasureTheory.SignedMeasure`, `VectorMeasure.variation`, `SignedMeasure.totalVariation`, `SignedMeasure.toJordanDecomposition`, `Measure.withDensityᵥ`, `VectorMeasure.mapRange` (`Mathlib/MeasureTheory/VectorMeasure/`).
  - `RealRMK.rieszMeasure`, `RealRMK.integral_rieszMeasure` (`Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean`: represents any positive linear functional `C_c(X, ℝ) →ₚ[ℝ] ℝ` on a locally compact Hausdorff space as a regular Borel measure; for compact `X`, `C_c(X, ℝ)` coincides with `C(X, ℝ)`).
  - `MeasureTheory.FiniteMeasure` and `MeasureTheory.ProbabilityMeasure` (`Mathlib/MeasureTheory/Measure/FiniteMeasure.lean`, `ProbabilityMeasure.lean`): equip finite/probability Borel measures with the topology of narrow (weak) convergence (`FiniteMeasure.tendsto_iff_forall_integral_tendsto`, Hausdorff via `FiniteMeasure.t2Space` on metric spaces).
- **Metric distance and Lipschitz tools (`Mathlib/Topology/MetricSpace/`):**
  - `Metric.infDist`, `Metric.lipschitzWith_infDist_pt` ($x \mapsto \operatorname{dist}(x, s)$ is $1$-Lipschitz, directly giving boundary-layer distance cutoffs on any open set $\Omega$).

### 2.2 Project Modules in `lean/` (Clone and `main`)

- **In this branch (`work/NORMAL-TRACE-PLAN`) and on `main`:**
  - `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`: `E d := EuclideanSpace ℝ (Fin d)`, `coordDeriv`, `div`, `ScalarTest d Ω` ($C^1_c(\Omega)$ tests), `UnitField d Ω`, `variation`, `MemBV`, `HasBVGradient Ω u D`.
  - `lean/AnalysisBase/Spec/Domains/Torus.lean` & `Domains/TorusSmoothing.lean`: `torusMeasure d`, `torusQuotient d`, `torusSection d`, `IsPeriodic`, and smooth periodic mollification (giving uniform density of smooth periodic tests in `C(UnitAddTorus (Fin d), ℝ)`).
  - `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`: `cylinderMeasure d T`, `CylinderLp d T p`, `C1PeriodicTest d` (`toCylinder`, `timeDeriv`, `spaceDeriv`, `VanishesAt`, `InteriorTime`), `HasWeakTimeDeriv`, `HasWeakSpaceDeriv`, `SobolevGraph d T p`.
  - `lean/AnalysisBase/Sobolev/CylinderGreen.lean`, `CylinderTrace.lean`, `CylinderRepresentative.lean`, `CylinderTraceTheorem.lean`: temporal integration by parts (`green`, `green_c1`, `green_c1_zero_terminal`), `SpatialLp d p`, `IsTimeRepresentative`, and `sliceTrace` / `initialTrace` / `terminalTrace` on `SobolevGraph d T p` (where $\partial_t u \in L^p$ gives strong continuity $t \mapsto u(t) \in L^p(\mathbb{T}^d)$).
- **Additional modules already proved on `main` (not yet merged into this branch's base `83710f8`):**
  - `lean/AnalysisBase/Domains/BoxGreen.lean` & `BoxIntegrationByParts.lean`: classical Green's identities (`box_green_laplacian_flux`, `box_green_first_identity`) and coordinate integration by parts on `Icc a b`.
  - `lean/AnalysisBase/Sobolev/BoxTrace.lean` & `BoxReflection.lean`: $C^1$ face trace bounds and reflection across `[0, 1]^d`.
  - `lean/AnalysisBase/FunctionalAnalysis/SignedRiesz.lean`: signed Riesz representation on compact metric spaces (`signed_riesz_norm`, `signed_measure_eq_of_integral_eq`, representing `StrongDual ℝ C(K, ℝ)` by `SignedMeasure K`).
  - `lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean`: coordinate decomposition `HasBVGradient.coord_decomposition` of `VectorMeasure (E d) (E d)`.

### 2.3 Pinned Dependencies (`TauCeti`, `EllipticPDE`) and Sibling Repositories

- **`TauCeti` (pinned on `main`; imported only via `Interface/` per `plan.md` §14):**
  - `TauCeti/MeasureTheory/OptimalTransport/ContinuityEquation/Basic.lean` defines `TauCeti.IsContinuityEquation μ v a b` on the whole space `(a, b) × E` for a family of Borel measures `μ : ℝ → Measure E` and velocity field `v : ℝ → E → E` tested against `C^\infty_c((a, b) × E)`, and proves restriction (`mono`), velocity a.e.-congruence (`congr`), integrability of test pairings, and Lagrangian pushforward / barycentric superposition along curves (`isContinuityEquation_map`, `exists_isContinuityEquation_map`). **What it lacks:** it has **no** narrowly continuous time-representative theorem (`Ambrosiogiglisav` Lemma 8.1.2), **no** boundary or initial-value formulation, **no** periodic torus or bounded-domain version, **no** subcylinder Gauss–Green formula with slice traces, and **no** divergence-measure normal-trace theory.
  - `TauCeti/Analysis/Sobolev/WeakDeriv/Divergence.lean` proves `HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace` ($\operatorname{div} g = \operatorname{tr}(Dg)$ when the **full** weak Jacobian $Dg$ exists, which fails for divergence-measure fields).
  - `TauCeti/Analysis/Sobolev/Trace/{HalfSpace,Epigraph/Basic,IntegrationByParts,Extension}.lean` provides $W^{1,p}$ traces (`halfSpaceTrace`, `halfSpaceTraceOne`, `normalEpigraphTrace`) and Gauss–Green for $W^{1,p}$ functions on half-spaces and Lipschitz epigraphs. These will supply the $W^{1,\theta'}$ trace/extension input for Group G3 on Lipschitz domains via `AnalysisBase/Interface/`, without re-proving boundary flattening.
- **`EllipticPDE`, `stationary MFG`, `WeakStrongUniqueness`, `DeGiorgi`:** Zero declarations on divergence-measure fields, normal traces, or time-dependent continuity equations.

### 2.4 Relationship to Sobolev Traces and BV Traces (`docs/BV_PLAN.md`, `docs/BV_CYLINDER_SPEC_PLAN.md`)

A central architectural point required by `TASK.md` is how divergence-measure normal traces relate to both Sobolev traces (`docs/CYLINDER_SOBOLEV.md`, `docs/LIPSCHITZ_DOMAIN_PLAN.md`) and BV traces (`docs/BV_PLAN.md`, `docs/BV_CYLINDER_SPEC_PLAN.md`):

| Feature | Sobolev Space $W^{1,p}(U)$ ($1 \le p \le \infty$) | Bounded Variation $BV(U)$ / `HasAnisotropicBV` | Divergence-Measure $\mathcal{DM}^\theta(U)$ ($1 \le \theta \le \infty$) |
|---|---|---|---|
| **Bulk derivative hypothesis** | Full gradient $Du \in L^p(U; \mathbb{R}^M)$ | Full gradient $Du \in \mathcal{M}(U; \mathbb{R}^M)$ (or $D_x u \in L^1$, $\partial_t u \in \mathcal{M}$) | **Only scalar trace** $\operatorname{div} F = \sigma \in \mathcal{M}(U)$ with $F \in L^\theta(U; \mathbb{R}^M)$; tangential derivatives uncontrolled |
| **What has a boundary trace on $\partial U$?** | Full scalar value $Tu$ on every Lipschitz hypersurface | Full scalar inner/outer trace $Tu \in L^1(\partial U; \mathcal{H}^{M-1})$ in **every** direction (`evansgariepy` §5.3 Thm. 1) | **Only the normal component** $(F \cdot \nu)|_{\partial U}$; tangential components of $F$ have no trace |
| **Regularity of trace on Lipschitz $\partial U$** | $Tu \in L^p(\partial U)$ ($W^{1-1/p,p}(\partial U)$ for $p > 1$; surjective onto $L^1(\partial U)$ for $p = 1$) | $Tu \in L^1(\partial U; \mathcal{H}^{M-1})$ (`L^\infty` if $u \in BV \cap L^\infty$) | For $\theta = \infty$: $f_\nu \in L^\infty(\partial U; \mathcal{H}^{M-1})$ (`ChenFrid2001` Thm. 1.2). For $1 \le \theta < \infty$: **not** a Radon measure or $L^1$ function in general (`ChenFrid2001` §2); lives in $\operatorname{Lip}(\partial U)^*$ and $(W^{1,\theta'}(U) \cap C(\overline U) / W^{1,\theta'}_0(U))^*$ |
| **Time slices on cylinders $(0, T) \times \Omega$** | Strong continuity $t \mapsto u(t) \in L^p(\Omega)$ (`CylinderTraceTheorem.sobolevTimeRep`); **no jumps** | $\partial_t u = \mu$ can charge $\{t_0\} \times \Omega$, so $t \mapsto u(t)$ **can jump** ($u(t^-) \ne u(t^+)$ in $L^1$); requires one-sided averaged traces `HasTimeTraces` | For continuity equation $\partial_t m + \operatorname{div}_x w = 0$: $\partial_t m = -\operatorname{div}_x w \in L^\theta_t (W^{1,\theta'})^*$ has **no time atoms**, so $t \mapsto m_t$ has **no jumps** and is continuous in $(C^1(\overline\Omega))^*$ (and narrowly continuous in $\mathcal{M}_+(\overline\Omega)$ when $m \ge 0$!) |
| **Exact mathematical bridge** | $W^{1,1}(U) \subset BV(U)$ with $Du = (\nabla u)\,\mathcal{L}^M\llcorner U$ | $u \in BV(U) \iff \forall i,\, u e_i \in \mathcal{DM}^1(U)$ (`G1.2`), and $\operatorname{tr}_\nu(u e_i) = (Tu)\nu_i\,\mathcal{H}^{M-1}\llcorner\partial U$ (`G3.4`) | When $F \in \mathcal{DM}^\infty(U)$ and $\Phi \in BV(U) \cap L^\infty(U)$ (with $\sigma \ll \mathcal{L}^M$), $(F, D\Phi)$ forms the Anzellotti pairing (`ChenFrid2001` Thm. 3.2, `AFP2000`) |

**Consequence for library design:**
1. BV traces (`AnalysisBase/BoundedVariation`, `docs/BV_PLAN.md` Batches B3 & B5) and divergence-measure normal traces (`AnalysisBase/Domains` & `PDEBase/FokkerPlanck`) are **neither redundant nor interchangeable**: GU's value function $u$ lies in `HasAnisotropicBV` and genuinely jumps in time, whereas the density-flux pair $(m, w)$ solves $\partial_t m + \operatorname{div}_x w = 0$ and has **continuous** (distributional/measure) time slices $t \mapsto \mu_t$ but **no** spatial $BV$ regularity.
2. However, they share the same Euclidean test infrastructure (`AnalysisBase.BoundedVariation.E`, `coordDeriv`, `ScalarTest` in `Spec/BoundedVariation/Basic.lean`), and Theorem `G1.2` (`hasBVGradient_iff_forall_coord_distributionalDivergence`) plus Theorem `G3.4` (`bv_trace_mul_normal_eq_dm_normalTrace`) link them directly without duplicating definitions.

---

## 3. Proposed Exact Lean 4 Statements for the First Useful Groups

### 3.1 Choice of Setting (`plan.md` §14), Chapter Ownership, and `Spec/` Review Surface

- **Chapter ownership (`book/structure.toml` & `book.md`):**
  - **`AnalysisBase/Domains`** (Part IA, *"Domains and the torus: Subsets of $\mathbb{R}^d$, periodic functions, Gauss–Green, Fourier series"*): owns Euclidean divergence-measure fields $\mathcal{DM}^\theta(\Omega)$, their product rule, the bulk Gauss–Green boundary functional, extension-independence on $\partial\Omega$, the $\mathcal{DM}^\infty$ $L^\infty(\partial\Omega; \mathcal{H}^{d-1})$ normal-trace theorem on Lipschitz/box domains, and the geometric cylinder boundary decomposition into horizontal slices and lateral boundary (Groups **G1**, **G3**, **G4**). Placing these in `Domains` matches `BoxGreen.lean`, `docs/LIPSCHITZ_DOMAIN_PLAN.md`, and `docs/GR_DOMAIN_PLAN.md`, since no PDE is involved.
  - **`PDEBase/FokkerPlanck`** (Part IB, *"Transport and Fokker–Planck equations: Continuity equation, weak solutions, duality, positivity, Benamou–Brenier"*): owns the weak periodic and inflow continuity equations, their canonical narrowly continuous measure-valued time representatives, mass conservation / inflow mass balance, subcylinder Gauss–Green formulas, and a.e. $L^q$-slice identifications (Groups **G2**, **G5**).
- **Why both G1 and G2 have zero external blockers and are compiled below:**
  - **Group G1 (`AnalysisBase/Domains`, 5 results)** is the smallest foundational divergence-measure unit: it requires **only** `AnalysisBase.Spec.BoundedVariation.Basic` (`E`, `coordDeriv`, `ScalarTest`, `HasBVGradient`) and Mathlib, and already proves uniqueness of $\operatorname{div} F$, the exact equivalence with `HasBVGradient`, the $C^1$ product rule, the $L^\theta$–$L^{\theta'}$ continuity bound, and **extension-independence on $\partial\Omega$ on any bounded open set $\Omega \subseteq \mathbb{R}^d$** (via Lipschitz distance-to-complement cutoffs, needing neither boundary charts nor Rademacher).
  - **Group G2 (`PDEBase/FokkerPlanck`, 5 results)** is the smallest continuity-equation consumer unit: it requires **only** `AnalysisBase.Spec.Sobolev.Cylinder` and Mathlib's `FiniteMeasure` + `RealRMK`, immediately delivering narrow continuity in time, mass conservation, subcylinder Gauss–Green, and $L^q$-slice agreement on $(0, T) \times \mathbb{T}^d$ for `GomesUcer2026`.
- **Proposed `Spec/` additions requiring owner review before challenge creation:**
  1. `lean/AnalysisBase/Spec/Domains/DivergenceMeasure.lean`: `HasDistributionalDivergence`, `MemDM`, `scaleSigned`, `coordSignedMeasure`, `gaussGreenPairing` (note: `scaleSigned` and `coordSignedMeasure` are identical to those proposed in `docs/BV_CYLINDER_SPEC_PLAN.md` §3.2 and should live in one shared `Spec/` module so BV and DM reuse the same symbol).
  2. `lean/PDEBase/Spec/FokkerPlanck/PeriodicContinuity.lean`: `SpatialC1PeriodicTest`, `IsWeakPeriodicContinuity`, `periodicSliceFunctional`.

### 3.2 Compiled Lean 4 Signatures (Groups G1 and G2)

The complete file below was compiled outside the repository at `scratch/NormalTracePlanScratch.lean` via `lake env lean` against `AnalysisBase.Spec.BoundedVariation.Basic`, `AnalysisBase.Spec.Sobolev.Cylinder`, and pinned Mathlib `56a005855ea1`, exiting with code `0` and only the 10 expected `declaration uses 'sorry'` warnings:

```lean
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Spec.Sobolev.Cylinder

set_option autoImplicit false

open MeasureTheory Set Filter
open AnalysisBase.Domains
open AnalysisBase.BoundedVariation
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace NormalTracePlan.Domains

noncomputable section

/-- Distributional divergence measure on an open set `Ω ⊆ ℝ^d`: `F` is integrable on `Ω`,
`σ` is a finite signed Borel measure with zero total variation outside `Ω`, and
`div F = σ` in `𝒟'(Ω)` tested against all `φ : ScalarTest d Ω`. -/
def HasDistributionalDivergence {d : ℕ} (Ω : Set (E d)) (F : E d → E d)
    (σ : SignedMeasure (E d)) : Prop :=
  IntegrableOn F Ω volume ∧ σ.variation Ωᶜ = 0 ∧
    ∀ φ : ScalarTest d Ω,
      σ.Integrable φ.val ∧
      IntegrableOn (fun x => ∑ i : Fin d, F x i * coordDeriv φ.val i x) Ω volume ∧
      (∫ x in Ω, ∑ i : Fin d, F x i * coordDeriv φ.val i x) + (∫ᵛ x, φ.val x ∂•σ) = 0

/-- Membership in the Chen–Frid divergence-measure space `DM^θ(Ω)` (`1 ≤ θ ≤ ∞`). -/
def MemDM {d : ℕ} (θ : ℝ≥0∞) (Ω : Set (E d)) (F : E d → E d) : Prop :=
  MemLp F θ (volume.restrict Ω) ∧
    ∃ σ : SignedMeasure (E d), HasDistributionalDivergence Ω F σ

/-- Scaling a signed measure `σ` by a Borel scalar function `ψ` via Jordan decomposition. -/
def scaleSigned {α : Type*} [MeasurableSpace α]
    (σ : SignedMeasure α) (ψ : α → ℝ) : SignedMeasure α :=
  σ.toJordanDecomposition.posPart.withDensityᵥ ψ -
    σ.toJordanDecomposition.negPart.withDensityᵥ ψ

/-- The `i`-th coordinate signed measure of a Euclidean vector measure `D`. -/
def coordSignedMeasure {d : ℕ} (D : VectorMeasure (E d) (E d)) (i : Fin d) :
    SignedMeasure (E d) :=
  D.mapRange (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous

/-- The bulk Gauss–Green boundary functional of `(F, σ)` on `Ω` evaluated at an ambient test
function `Φ : ℝ^d → ℝ`. For smooth `(F, Ω)`, this equals `∫_{∂Ω} Φ (F · ν_Ω) dℋ^{d-1}`. -/
def gaussGreenPairing {d : ℕ} (Ω : Set (E d)) (F : E d → E d)
    (σ : SignedMeasure (E d)) (Φ : E d → ℝ) : ℝ :=
  (∫ x in Ω, ∑ i : Fin d, F x i * coordDeriv Φ i x) + ∫ᵛ x, Φ x ∂•σ

/-- **G1.1 (Uniqueness of distributional divergence measure).** On an open set `Ω ⊆ ℝ^d`,
the distributional divergence measure `σ` of `F` is unique. -/
theorem distributionalDivergence_unique {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {F : E d → E d} {σ₁ σ₂ : SignedMeasure (E d)}
    (h₁ : HasDistributionalDivergence Ω F σ₁)
    (h₂ : HasDistributionalDivergence Ω F σ₂) :
    σ₁ = σ₂ := by
  sorry

/-- **G1.2 (Bridge between `BV` gradients and coordinate `DM¹` fields).** A function `u`
admits distributional BV gradient `D` on `Ω` if and only if `u` is integrable on `Ω`,
`D` has finite total variation concentrated on `Ω`, and each coordinate vector field
`u • e_i` has distributional divergence `coordSignedMeasure D i`. -/
theorem hasBVGradient_iff_forall_coord_distributionalDivergence
    {d : ℕ} {Ω : Set (E d)} {u : E d → ℝ} {D : VectorMeasure (E d) (E d)} :
    HasBVGradient Ω u D ↔
      Integrable u (volume.restrict Ω) ∧ D.variation univ < ⊤ ∧ D.variation Ωᶜ = 0 ∧
        ∀ i : Fin d,
          HasDistributionalDivergence Ω (fun x => u x • EuclideanSpace.single i (1 : ℝ))
            (coordSignedMeasure D i) := by
  sorry

/-- **G1.3 (Product rule for divergence-measure fields, `ChenFrid2001` Prop. 1.1).** On a
bounded open set `Ω ⊆ ℝ^d`, multiplying `(F, σ)` by `ψ ∈ C¹(ℝ^d)` yields a divergence-measure
field with divergence `ψ σ + (F · ∇ψ) ℒ^d|_Ω`. -/
theorem hasDistributionalDivergence_smul_c1 {d : ℕ} {Ω : Set (E d)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {F : E d → E d} {σ : SignedMeasure (E d)}
    (hF : HasDistributionalDivergence Ω F σ)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    HasDistributionalDivergence Ω (fun x => ψ x • F x)
      (scaleSigned σ ψ +
        (volume.restrict Ω).withDensityᵥ (fun x => ∑ i : Fin d, F x i * coordDeriv ψ i x)) := by
  sorry

/-- **G1.4 (`L^θ`–`L^{θ'}` and total-variation continuity bound for `gaussGreenPairing`,
`ChenFrid2001` Thm. 2.1).** -/
theorem abs_gaussGreenPairing_le {d : ℕ} {Ω : Set (E d)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {θ θ' : ℝ≥0∞} [ENNReal.HolderTriple θ θ' 1]
    {F : E d → E d} {σ : SignedMeasure (E d)}
    (hF_lp : MemLp F θ (volume.restrict Ω))
    (hF_div : HasDistributionalDivergence Ω F σ)
    {Φ : E d → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hΦ_le : ∀ x ∈ closure Ω, |Φ x| ≤ M) :
    |gaussGreenPairing Ω F σ Φ| ≤
      (∑ i : Fin d,
        eLpNorm (fun x => F x i) θ (volume.restrict Ω) *
          eLpNorm (fun x => coordDeriv Φ i x) θ' (volume.restrict Ω)).toReal +
        M * σ.totalVariation.real univ := by
  sorry

/-- **G1.5 (Extension-independence of the normal-trace functional, `ChenFrid2001` Thm. 2.2).**
On a bounded open set `Ω ⊆ ℝ^d`, `gaussGreenPairing Ω F σ Φ` depends only on the boundary
values of `Φ` on `∂Ω = frontier Ω`. -/
theorem gaussGreenPairing_eq_of_eqOn_frontier {d : ℕ} {Ω : Set (E d)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {F : E d → E d} {σ : SignedMeasure (E d)}
    (hF_div : HasDistributionalDivergence Ω F σ)
    {Φ₁ Φ₂ : E d → ℝ} (hΦ₁ : ContDiff ℝ 1 Φ₁) (hΦ₂ : ContDiff ℝ 1 Φ₂)
    (heq : EqOn Φ₁ Φ₂ (frontier Ω)) :
    gaussGreenPairing Ω F σ Φ₁ = gaussGreenPairing Ω F σ Φ₂ := by
  sorry

end

end NormalTracePlan.Domains

namespace NormalTracePlan.FokkerPlanck

noncomputable section

/-- Spatial `C¹` periodic test function on `𝕋^d`, descending to `UnitAddTorus (Fin d)`. -/
structure SpatialC1PeriodicTest (d : ℕ) where
  toFun : EuclideanSpace ℝ (Fin d) → ℝ
  contDiff : ContDiff ℝ 1 toFun
  periodic : IsPeriodic toFun

instance (d : ℕ) : CoeFun (SpatialC1PeriodicTest d)
    (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨SpatialC1PeriodicTest.toFun⟩

/-- Evaluate a spatial periodic test on `UnitAddTorus (Fin d)`. -/
def SpatialC1PeriodicTest.toTorus {d : ℕ} (ψ : SpatialC1PeriodicTest d) :
    UnitAddTorus (Fin d) → ℝ :=
  ψ ∘ torusSection d

/-- The `i`-th spatial partial derivative of `ψ` on `UnitAddTorus (Fin d)`. -/
def SpatialC1PeriodicTest.spaceDeriv {d : ℕ} (ψ : SpatialC1PeriodicTest d) (i : Fin d) :
    UnitAddTorus (Fin d) → ℝ :=
  fun x => fderiv ℝ ψ (torusSection d x) (EuclideanSpace.single i 1)

/-- Weak terminal-zero formulation of the periodic continuity equation `∂_t m + div_x w = 0`
on `(0, T) × 𝕋^d` with initial density `m₀ ∈ L¹(𝕋^d)` (`GomesUcer2026`, `main.tex:268–271`). -/
def IsWeakPeriodicContinuity {d : ℕ} (T : ℝ)
    (m : ℝ × UnitAddTorus (Fin d) → ℝ)
    (w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (m₀ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  0 < T ∧ Integrable m (cylinderMeasure d T) ∧ Integrable w (cylinderMeasure d T) ∧
    Integrable m₀ (torusMeasure d) ∧
    ∀ φ : C1PeriodicTest d, φ.VanishesAt T →
      (∫ z, (m z * φ.timeDeriv z + ∑ i : Fin d, w z i * φ.spaceDeriv i z)
          ∂cylinderMeasure d T) +
        (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) = 0

/-- Canonical horizontal slice normal-trace functional at time `t ∈ [0, T]` evaluated on a
spatial periodic `C¹` test `ψ`. -/
def periodicSliceFunctional {d : ℕ}
    (w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (m₀ : UnitAddTorus (Fin d) → ℝ) (t : ℝ) (ψ : SpatialC1PeriodicTest d) : ℝ :=
  (∫ x, m₀ x * ψ.toTorus x ∂torusMeasure d) +
    ∫ z in Ioo 0 t ×ˢ (univ : Set (UnitAddTorus (Fin d))),
      (∑ i : Fin d, w z i * ψ.spaceDeriv i z.2) ∂(volume.prod (torusMeasure d))

/-- **G2.1 (Agreement with a.e. spatial slices and Hölder/AC time regularity).** For any weak
solution `(m, w)` of the periodic continuity equation with `w ∈ L^θ` (`1 ≤ θ ≤ ∞`),
`periodicSliceFunctional w m₀ t ψ` agrees for a.e. `t ∈ (0, T)` with `∫ m(t, x) ψ(x) dx`
and satisfies a `(1 - 1/θ)`-Hölder bound on `[0, T]`. -/
theorem periodicContinuity_sliceFunctional_ae_and_holder {d : ℕ} {T : ℝ}
    {θ θ' : ℝ≥0∞} [Fact (1 ≤ θ)] [ENNReal.HolderTriple θ θ' 1]
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m₀ : UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakPeriodicContinuity T m w m₀)
    (hw : MemLp w θ (cylinderMeasure d T))
    (ψ : SpatialC1PeriodicTest d) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      periodicSliceFunctional w m₀ t ψ =
        ∫ x, m (t, x) * ψ.toTorus x ∂torusMeasure d) ∧
    ∀ ⦃s t : ℝ⦄, s ∈ Icc 0 T → t ∈ Icc 0 T →
      |periodicSliceFunctional w m₀ t ψ - periodicSliceFunctional w m₀ s ψ| ≤
        |t - s| ^ (1 - θ.toReal⁻¹) *
          (∑ i : Fin d,
            eLpNorm (fun z => w z i) θ (cylinderMeasure d T) *
              eLpNorm (ψ.spaceDeriv i) θ' (torusMeasure d)).toReal := by
  sorry

/-- **G2.2 (Existence and uniqueness of narrowly continuous measure representative).** When
`m ≥ 0` a.e. and `m₀ ≥ 0` a.e., `(m, w)` admits a unique narrowly continuous curve
`μ : ℝ → FiniteMeasure (UnitAddTorus (Fin d))` on `[0, T]` with initial measure `m₀ dx`
and a.e. slice agreement `μ t = m(t, ·) dx`. -/
theorem periodicContinuity_exists_unique_narrowContinuous_rep {d : ℕ} {T : ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m₀ : UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakPeriodicContinuity T m w m₀)
    (hm_nn : 0 ≤ᵐ[cylinderMeasure d T] m)
    (hm₀_nn : 0 ≤ᵐ[torusMeasure d] m₀) :
    ∃ μ : ℝ → FiniteMeasure (UnitAddTorus (Fin d)),
      ContinuousOn μ (Icc 0 T) ∧
      (μ 0 : Measure (UnitAddTorus (Fin d))) =
        (torusMeasure d).withDensity (fun x => ENNReal.ofReal (m₀ x)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (μ t : Measure (UnitAddTorus (Fin d))) =
          (torusMeasure d).withDensity (fun x => ENNReal.ofReal (m (t, x)))) ∧
      (∀ t ∈ Icc 0 T, ∀ ψ : SpatialC1PeriodicTest d,
        (∫ x, ψ.toTorus x ∂(μ t : Measure (UnitAddTorus (Fin d)))) =
          periodicSliceFunctional w m₀ t ψ) ∧
      ∀ ν : ℝ → FiniteMeasure (UnitAddTorus (Fin d)),
        ContinuousOn ν (Icc 0 T) →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          (ν t : Measure (UnitAddTorus (Fin d))) =
            (torusMeasure d).withDensity (fun x => ENNReal.ofReal (m (t, x)))) →
        EqOn ν μ (Icc 0 T) := by
  sorry

/-- **G2.3 (Mass conservation on every time slice and on the cylinder).** -/
theorem periodicContinuity_mass_conservation {d : ℕ} {T : ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m₀ : UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakPeriodicContinuity T m w m₀)
    (hm_nn : 0 ≤ᵐ[cylinderMeasure d T] m)
    (hm₀_nn : 0 ≤ᵐ[torusMeasure d] m₀)
    {μ : ℝ → FiniteMeasure (UnitAddTorus (Fin d))}
    (hμ_cont : ContinuousOn μ (Icc 0 T))
    (hμ_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (μ t : Measure (UnitAddTorus (Fin d))) =
        (torusMeasure d).withDensity (fun x => ENNReal.ofReal (m (t, x)))) :
    (∀ t ∈ Icc 0 T,
      (μ t : Measure (UnitAddTorus (Fin d))).real univ = ∫ x, m₀ x ∂torusMeasure d) ∧
    (∫ z, m z ∂cylinderMeasure d T) = T * ∫ x, m₀ x ∂torusMeasure d := by
  sorry

/-- **G2.4 (Subcylinder Gauss–Green formula with time-slice traces).** -/
theorem periodicContinuity_subcylinder_green {d : ℕ} {T : ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m₀ : UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakPeriodicContinuity T m w m₀)
    (hm_nn : 0 ≤ᵐ[cylinderMeasure d T] m)
    (hm₀_nn : 0 ≤ᵐ[torusMeasure d] m₀)
    {μ : ℝ → FiniteMeasure (UnitAddTorus (Fin d))}
    (hμ_cont : ContinuousOn μ (Icc 0 T))
    (hμ_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (μ t : Measure (UnitAddTorus (Fin d))) =
        (torusMeasure d).withDensity (fun x => ENNReal.ofReal (m (t, x))))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (φ : C1PeriodicTest d) :
    (∫ x, φ.toCylinder (t, x) ∂(μ t : Measure (UnitAddTorus (Fin d)))) -
        (∫ x, φ.toCylinder (s, x) ∂(μ s : Measure (UnitAddTorus (Fin d)))) =
      ∫ z in Ioo s t ×ˢ (univ : Set (UnitAddTorus (Fin d))),
        (m z * φ.timeDeriv z + ∑ i : Fin d, w z i * φ.spaceDeriv i z)
          ∂(cylinderMeasure d T) := by
  sorry

/-- **G2.5 (`L^q`–`L^{q'}` slice pairing identification for localized energy arguments).** -/
theorem periodicContinuity_slice_pairing_lp_ae {d : ℕ} {T : ℝ}
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderTriple q q' 1]
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m₀ : UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakPeriodicContinuity T m w m₀)
    (hm_nn : 0 ≤ᵐ[cylinderMeasure d T] m)
    (hm₀_nn : 0 ≤ᵐ[torusMeasure d] m₀)
    (hm_lp : MemLp m q (cylinderMeasure d T))
    {μ : ℝ → FiniteMeasure (UnitAddTorus (Fin d))}
    (hμ_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (μ t : Measure (UnitAddTorus (Fin d))) =
        (torusMeasure d).withDensity (fun x => ENNReal.ofReal (m (t, x)))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x => m (t, x)) q (torusMeasure d) ∧
      ∀ v : UnitAddTorus (Fin d) → ℝ, MemLp v q' (torusMeasure d) →
        Integrable v (μ t : Measure (UnitAddTorus (Fin d))) ∧
        (∫ x, v x ∂(μ t : Measure (UnitAddTorus (Fin d)))) =
          ∫ x, v x * m (t, x) ∂torusMeasure d := by
  sorry

end

end NormalTracePlan.FokkerPlanck
```

---

## 4. Deliverable Groups and Dependency Order

Each group contains 4–5 results and is assigned to its authoritative chapter in `book/structure.toml`:

| Group | Chapter (`book/structure.toml`) | Count | Results & Mathematical Scope | Prerequisites |
|---|---|---:|---|---|
| **G1** | `AnalysisBase/Domains` | 5 | **Euclidean $\mathcal{DM}^\theta(\Omega)$ and boundary normal-trace functional** (`ChenFrid2001` §§1–2): `distributionalDivergence_unique` (`G1.1`), `hasBVGradient_iff_forall_coord_distributionalDivergence` (`G1.2`), `hasDistributionalDivergence_smul_c1` (`G1.3`), `abs_gaussGreenPairing_le` (`G1.4`), `gaussGreenPairing_eq_of_eqOn_frontier` (`G1.5`, proved via `Metric.infDist` cutoff + Euclidean mollification on any bounded open $\Omega$). | **None** (uses `Spec/BoundedVariation/Basic.lean` + Mathlib; ready immediately after owner approves `Spec/Domains/DivergenceMeasure.lean`). |
| **G2** | `PDEBase/FokkerPlanck` | 5 | **Periodic cylinder continuity equation & narrowly continuous slice representative** (`GomesUcer2026` `main.tex:268–305`, `appendices.tex:310–355`; `Ambrosiogiglisav` Lemma 8.1.2): `periodicContinuity_sliceFunctional_ae_and_holder` (`G2.1`), `periodicContinuity_exists_unique_narrowContinuous_rep` (`G2.2`), `periodicContinuity_mass_conservation` (`G2.3`), `periodicContinuity_subcylinder_green` (`G2.4`), `periodicContinuity_slice_pairing_lp_ae` (`G2.5`). | **None** (parallel to G1; uses `Spec/Sobolev/Cylinder.lean`, `TorusSmoothing.lean`, and Mathlib `FiniteMeasure` + `RealRMK`; ready immediately after owner approves `Spec/FokkerPlanck/PeriodicContinuity.lean`). |
| **G3** | `AnalysisBase/Domains` | 4 | **Normal traces on bounded Lipschitz & box domains** (`ChenFrid2001` Thms. 1.2, 2.1, 3.1; `AFP2000`): (1) `gaussGreenPairing_eq_zero_of_mem_w1p0_lipschitz` ($1 < \theta \le \infty$, extending $\operatorname{tr}_\nu F$ to boundary traces of $W^{1,\theta'}(\Omega) \cap C(\overline\Omega)$ via `TauCeti` Sobolev trace/kernel interface); (2) `normalTrace_classical_eq_inner_outwardNormal` (consistency with $\langle F, \nu_\Omega \rangle\,\mathcal{H}^{d-1}\llcorner\partial\Omega$ for $F \in C^1(\overline\Omega)$ and on boxes via `BoxGreen.lean`); (3) `exists_unique_normalTrace_dm_top` ($\mathcal{DM}^\infty(\Omega)$ normal trace $f_\nu \in L^\infty(\partial\Omega; \mathcal{H}^{d-1})$ with $\|f_\nu\|_{L^\infty} \le \|F\|_{L^\infty}$ and Gauss–Green against $W^{1,1}(\Omega) \cap C(\overline\Omega)$); (4) `bv_trace_mul_normal_eq_dm_normalTrace` (bridge identifying $\operatorname{tr}_\nu(u e_i)$ with $(Tu)\nu_{\Omega, i}$ for $u \in BV(\Omega)$). | G1 + `LipschitzDomain` / `boundaryMeasure` / `outwardNormal` from `LIPSCHITZ-DOMAIN-PLAN` / `GR-DOMAIN-PLAN` (and `TauCeti` $W^{1,p}$ trace interface). |
| **G4** | `AnalysisBase/Domains` | 4 | **Space-time cylinder normal-trace decomposition on $(0, T) \times \Omega$** (`ChenFrid2001` §3; `GomesRicciardi2026` `pro33` lines 974–996): (1) `cylinderDM_slice_functional_exists_unique` (for $\boldsymbol{\rho} = (m, w) \in \mathcal{DM}^\theta((0, T) \times \Omega)$ whose divergence measure charges no horizontal slice $\{t\} \times \Omega$, existence/uniqueness of horizontal slice functionals $M_t \in \operatorname{Lip}(\overline\Omega)^*$ agreeing a.e. with $m(t, \cdot)\,\mathcal{L}^N\llcorner\Omega$); (2) `cylinderDM_lateral_trace_decomposition` (splitting $\mathcal{G}_{(s,t)\times\Omega, \boldsymbol{\rho}, \sigma}(\xi)$ into $M_t(\xi(t,\cdot)) - M_s(\xi(s,\cdot)) + \operatorname{tr}_{\mathrm{lat}}(w)(\xi|_{[s,t]\times\partial\Omega})$); (3) `cylinderDM_lateral_trace_iff_weak_inflow` (equivalence between prescribed lateral normal trace $\operatorname{tr}_{\mathrm{lat}}(w) = -j\,(\mathcal{L}^1 \otimes \mathcal{H}^{N-1}\llcorner\partial\Omega)$ with $M_0 = m_0\,\mathcal{L}^N\llcorner\Omega$ and GR's terminal-zero weak equation `either`, line 490); (4) `cylinderDM_slice_holder` ($(1 - 1/\theta)$-Hölder continuity of $t \mapsto M_t(\psi)$ on $[0, T]$ in $(W^{1,\theta'}(\Omega) \cap C(\overline\Omega))^*$ when $\boldsymbol{\rho} \in L^\theta$, $\theta > 1$). | G1 + boundary surface measure $\mathcal{H}^{N-1}\llcorner\partial\Omega$ from `GR-DOMAIN-PLAN` (Group G3 only needed for the $W^{1,\theta'}$ lateral extension). |
| **G5** | `PDEBase/FokkerPlanck` | 5 | **Inflow continuity equation on $(0, T) \times \Omega$ (`GomesRicciardi2026` §§3, 6, 7, 8):** (1) `inflowContinuity_mass_balance` (`stimamL1`, line 908, closing `u:mass-balance`); (2) `inflowContinuity_exists_unique_narrowContinuous_rep` (narrowly continuous curve $\mu : \mathbb{R} \to \text{FiniteMeasure }\overline\Omega$ on $[0, T]$ for all $L^1$ nonnegative weak solutions $(m, w)$ of `either`, closing `gap:normal-trace` and rescuing `cor:dual` at $\theta = 1$); (3) `inflowContinuity_subcylinder_green_lipschitz` (`generalformula`, line 1004, on $[s, t] \times \Omega$ for all $\xi \in \operatorname{Lip}(\overline{Q_T})$, closing `gap:slice-tests`); (4) `inflowContinuity_slice_pairing_lp_ae` (at a.e. $t \in (0, T)$, $\mu_t(\partial\Omega) = 0$ and $\int_{\overline\Omega} v_n\,d\mu_t \to \int_\Omega u(t, x) m(t, x)\,dx$ along $L^{q'}(\Omega)$-convergent sequences when $m \in L^q(Q_T)$, closing `gap:slice-product` in `lem81`, lines 2254–2260); (5) `inflowContinuity_terminal_pairing_weak_tendsto` (bound and weak-$L^\theta$ continuity of $(m, w) \mapsto \int_{\overline\Omega} u_T\,d\mu_T$ for $u_T \in C^1(\overline\Omega)$, supporting `remark35`, `dualityA`, and `teo:ex_mfg`). | `GR-DOMAIN-PLAN` (`boundaryMeasure` on $\partial\Omega$ to state the boundary integral $\iint_{\Sigma_T} j\xi$) + `RealRMK` / `SignedRiesz.lean` on `main`. Note: items (1)–(5) can even run in parallel with G3/G4 because `either` already supplies the lateral flux term! |

---

## 5. Imprecisions and Convention Differences in the Sources

The following mathematical subtleties and minor imprecisions in the source texts are recorded neutrally so the owner can review statement conventions before challenges are frozen:

1. **Over-strong boundary trace space and corner regularity in `GomesRicciardi2026` Proposition 3.3 (`final_version.tex`, lines 974–996):**
   - **What the paper writes:** Lines 980–991 apply Sohr (`Sohr`, Lemma II.1.2.2) on $Q_t = (0, t) \times \Omega$ to get $\operatorname{tr}(\boldsymbol{\rho}) \in (W^{1/\theta, \theta'}(\partial_p Q_t))'$ (requiring $\theta > 1$ and Lipschitz boundary), and claim that for $\phi \in \mathcal{C}^1(\Omega)$, the constant-in-time boundary function $\tilde\phi(s, x) := \phi(x)$ on $\partial_p Q_t$ satisfies $\tilde\phi \in \mathcal{C}^1(\partial_p Q_t) \subseteq W^{1,\infty}(\partial_p Q_t) \subseteq W^{1/\theta, \theta'}(\partial_p Q_t)$.
   - **Two technical issues:** First, $\mathcal{C}^1(\Omega)$ on open $\Omega$ allows functions and gradients that blow up at $\partial\Omega$ (line 977 writes $(\mathcal{C}^1(\Omega))'$ and line 984 writes $m_0 \in \mathcal{C}(\Omega)$; $\mathcal{C}^1(\overline\Omega)$ and $\mathcal{C}(\overline\Omega)$ are meant, consistent with `GR-DATA-CLOSURE`). Second, $\partial_p Q_t = (\{0\} \times \Omega) \cup ((0, t) \times \partial\Omega)$ has a $90^\circ$ corner at $\{0\} \times \partial\Omega$, so it is not a $C^1$ manifold; what actually makes $\tilde\phi$ admissible is that $\Phi(s, x) := \phi(x)$ is already a globally $C^1(\overline{Q_t})$ bulk extension, bypassing intrinsic fractional Sobolev spaces on $\partial_p Q_t$ altogether.
   - **Recommended Lean convention:** Construct the slice trace via the explicit cutoff/flux functional (`G4.1` for signed $L^\theta$ fields, `G5.2` for nonnegative $L^1$ solutions), which avoids fractional Sobolev spaces on $\partial_p Q_t$ while yielding a strictly stronger conclusion.
2. **Test-space jump and fixed-$t$ representative in `GomesRicciardi2026` Corollary (`generalformula`, lines 1000–1065; `gap:slice-tests`):**
   - **What the paper writes:** Proposition 3.3 defines $m(t)$ only on $\mathcal{C}^1$, yet line 1002 immediately writes $\int_\Omega \xi(t, x)\,m(t, dx)$ for an arbitrary $\xi \in W^{1,\infty}(Q_T)$. Moreover, an arbitrary $L^\infty$ equivalence class representative of $\xi \in W^{1,\infty}(Q_T)$ can be altered on the measure-zero slice $\{t\} \times \Omega$, and its slice $\xi(t, \cdot)$ is only Lipschitz ($W^{1,\infty}(\Omega)$), not $C^1(\overline\Omega)$.
   - **Recommended Lean convention:** State `generalformula` (`G5.3`) for continuous/Lipschitz representatives $\xi : \mathbb{R} \times E N \to \mathbb{R}$ (`LipschitzOnWith K ξ (closure Q_T)` or `ContDiff ℝ 1 ξ`), which agrees uniquely on bounded convex/Lipschitz cylinders $Q_T$ with continuous representatives of $W^{1,\infty}(Q_T)$, and represent $m(t, dx)$ as a genuine nonnegative finite Borel measure $\mu_t \in \text{FiniteMeasure }\overline\Omega$ (`G5.2`) so that $\int_{\overline\Omega} \xi(t, x)\,d\mu_t(x)$ is unambiguously defined for every continuous function on $\overline\Omega$.
3. **Unstated nonnegativity and boundary-mass exclusion for $m(t, dx)$ (`final_version.tex`, lines 998 and 2254–2260; `gap:slice-product`):**
   - **What the paper writes:** Line 998 introduces $\int_\Omega \phi(x)\,m(t, dx)$ purely as formal notation for $\langle m(t), \phi \rangle$. Later, Lemma 8.1 (lines 2256–2260) passes to the limit in $\int_\Omega v^n(t, x)\,m(t, dx) \to \int_\Omega u(t, x) m(t, x)\,dx$ using only $v^n(t, \cdot) \to u(t, \cdot)$ in $L^{q'}(\Omega)$ for a.e. $t \in (0, T)$, implicitly assuming that at Lebesgue times $t$ the distribution $m(t)$ carries no singular mass on $\partial\Omega$ and coincides with $m(t, \cdot)\,\mathcal{L}^N\llcorner\Omega$.
   - **Resolution in our plan:** Theorem `G5.2` proves $\mu_t = m(t, \cdot)\,\mathcal{L}^N\llcorner\Omega$ (with $\mu_t(\partial\Omega) = 0$) for Lebesgue-a.e. $t \in (0, T)$, and Theorem `G5.4` explicitly bridges $\int_{\overline\Omega} v_n\,d\mu_t$ to $\int_\Omega v_n(x) m(t, x)\,dx$ at those times. (At $t = T$, by contrast, a weak limit $\mu_T$ can in general charge $\partial\Omega$, which is why `FiniteMeasure (closure Ω)` rather than `FiniteMeasure Ω` is the mathematically faithful state space for all $t \in [0, T]$.)
4. **Scope of $\int_\Omega m(T) u_T\,dx$ in `GomesRicciardi2026` Corollary 6.2 (`cor:dual`, lines 1799–1817; `GR-DUAL-SCOPE`):**
   - **What the paper writes:** Corollary 6.2 assumes only $(m, w) \in \mathscr{M}$ ($L^1$ admissibility, without assuming finite $\int F^*(m)$ or $\theta > 1$), yet line 1817 cites Proposition 3.3 ($\theta > 1$) to justify $\int_\Omega m(T) u_T\,dx$.
   - **Resolution in our plan:** Because Theorem `G5.2` constructs $\mu_t \in \text{FiniteMeasure }\overline\Omega$ for **all** nonnegative $(m, w) \in L^1(Q_T) \times L^1(Q_T; \mathbb{R}^N)$ solving `either` (including $\theta = 1$), $\int_{\overline\Omega} u_T\,d\mu_T$ is well-defined on all of $\mathscr{M}$ without adding any extra hypothesis to `cor:dual`.
5. **Endpoint typo on $[t, T]$ in `GomesRicciardi2026` Lemma 8.1 (`final_version.tex`, line 2266; `GR-LOCAL-ENDPOINT`):**
   - Line 2266 prints $\int_\Omega u_T m(t, x)\,dx - \int_\Omega u(t, x) m(t, x)\,dx$; the first integral comes from the upper face $s = T$ of $[t, T] \times \Omega$ and must be $\int_{\overline\Omega} u_T(x)\,d\mu_T(x)$, as proved by `G5.3` applied on $[t, T]$.
6. **Normal-flux sign conventions across the sources:**
   - **Chen & Frid (`ChenFrid2001`, Thm. 1.2 & Thm. 2.2):** use the **interior** unit normal $\nu_{\mathrm{in}} = -\nu_{\mathrm{out}}$, writing $\int_\Omega F \cdot \nabla\phi\,dx + \int_\Omega \phi\,d(\operatorname{div} F) = -\langle F \cdot \nu_{\mathrm{in}}, \phi \rangle_{\partial\Omega}$.
   - **Mathlib (`BoxGreen.lean`), Evans (§C.2), and `LIPSCHITZ_DOMAIN_PLAN.md`:** use the **outward** unit normal $\nu_{\mathrm{out}}$, so $\int_\Omega F \cdot \nabla\Phi\,dx + \int_\Omega \Phi\,d(\operatorname{div} F) = +\int_{\partial\Omega} \Phi\,(F \cdot \nu_{\mathrm{out}})\,d\mathcal{H}^{d-1}$.
   - **Gomes–Ricciardi (`eq:fp`, line 484 & `either`, line 490):** denote the **outward** normal by $\nu$ (line 488) and prescribe the **inward** flux $j = -w \cdot \nu \ge 0$, so $(w \cdot \nu_{\mathrm{out}})|_{\Sigma_T} = -j$, which moves $+ \iint_{\Sigma_T} j\xi$ to the left-hand side of `either` and to the right-hand side of `generalformula` (`G5.3`). Our `gaussGreenPairing` (`G1`) adopts the outward-normal sign convention throughout so that `G1`, `BoxGreen.lean`, `LIPSCHITZ_DOMAIN_PLAN.md`, and `G5.3` agree without sign flips.
