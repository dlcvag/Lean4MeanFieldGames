# Euclidean-Domain Sobolev Spaces (`AnalysisBase/Sobolev`): Brezis Chapter 9 & Evans Chapter 5 Port and Formalization Plan

This document plans the formalization of first-order and higher-order Sobolev spaces $W^{1,p}(\Omega)$, $W_0^{1,p}(\Omega)$, and $W^{k,p}(\Omega)$ on open Euclidean domains $\Omega \subseteq \mathbb{R}^d$, covering:
- **Brezis**, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2011`), Chapter 9 (`Sobolev` rows 165–184 of `paper_registry/inventory/Brezis2011-classified.csv`, pp. 263–312) and its connection to Chapter 8 (`1D` rows 143–156, pp. 202–233);
- **Evans**, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), Chapter 5 (§§5.2–5.9, pp. 254–305);
- Port-versus-reproof comparisons against the read-only sibling `<sibling folders>/DeGiorgi` (named in the `sibling` rows of `Brezis2011-classified.csv`) and the archived external siblings `~/WorkLocal/lean4mfg/external/EllipticPDE-0ccb4cf` and `~/WorkLocal/lean4mfg/external/TauCeti-e8758b7`;
- Integration with the adopted torus spaces (`lean/AnalysisBase/Sobolev/Torus*.lean`, `docs/TORUS_SOBOLEV.md`), cylinder spaces (`lean/AnalysisBase/Sobolev/Cylinder*.lean`, `docs/CYLINDER_SOBOLEV.md`), the Gomes–Ricciardi domain plan (`docs/GR_DOMAIN_PLAN.md`), and the Lipschitz/$C^1$ domain plan (`docs/LIPSCHITZ_DOMAIN_PLAN.md`).

---

## 1. What the Target Papers Need (with Line Citations) and How Domain Geometries Relate

### 1.1 Paper-by-Paper Requirements

Although five of the six registered MFG papers are set globally on the flat torus $\mathbb{T}^d$ or space-time cylinder $(0, T) \times \mathbb{T}^d$ (for which `AnalysisBase.Sobolev.Torus` and `AnalysisBase.Sobolev.Cylinder` are already proved on `main`), every paper in the registry relies on Euclidean-domain Sobolev theory either **directly** (when the spatial domain is a bounded Euclidean set $\Omega \subset \mathbb{R}^d$) or **via local cutoffs / periodic lifts** (to transfer Euclidean Gagliardo–Nirenberg–Sobolev, Morrey, Rellich–Kondrachov, and slicing theorems to $\mathbb{T}^d$ and $(0,T) \times \mathbb{T}^d$).

#### 1. `GomesRicciardi2026` (`literature/papers/GomesRicciardi2026/final_version.tex`; mapped in `paper_registry/analysis/GomesRicciardi2026-graph.md` & `docs/GR_DOMAIN_PLAN.md`)
Set on a **bounded Euclidean domain $\Omega \subset \mathbb{R}^N$** (`standing:domain`, lines 376–379)—either a smooth bounded convex domain (`thm:main`, line 420) or an open rectangle/box $\Omega = \prod_{i=1}^N (a_i, b_i)$ (`thm:mainalt`, lines 2410–2425)—and the nonperiodic space-time cylinder $Q_T = (0,T) \times \Omega$:
- **$W^{1,r}(Q_T)$ and $L^r(0,T; W^{1,r}(\Omega))$ completeness, reflexivity, and weak compactness (`standing:structure` lines 385–415, `defmfg` lines 780–818, `pro_1promfg` lines 866–888, `pro:ex_relax` lines 1915–1995):** Minimizing sequences $(m_n, u_n)$ have $u_n \in W^{1,r}(Q_T)$ (`u:W1r-bound`, line 1945) or spatial gradient $D_x u_n$ bounded in $L^r(Q_T)$ (`u:Dxu-weak`, line 1966). Passing to a weak limit requires closedness of the Euclidean weak-gradient graph and reflexivity of $W^{1,r}(\Omega)$ / $L^r(0,T; W^{1,r}(\Omega))$ for $1 < r < \infty$ (Brezis Proposition 9.1; Evans §5.2.3 Theorem 2).
- **Local and global smooth approximation and boundary reflection (`lem:regularization` lines 1352–1414, `lem:regularization2` lines 2368–2405, `gap:BV-reflection`):** Smoothing $m$ near $\partial\Omega$ in tubular normal coordinates (`lem:regularization`) or by even reflection across box hyperplanes (`lem:regularization2`) and mollifying to approximate weak derivatives in $L^p$ (Brezis Theorem 9.2, Proposition 9.6, Theorem 9.7; Evans §5.3 Theorems 1–3, §5.4 Theorem 1).
- **Product rule with smooth cutoffs (`cor:strong_grad` lines 2028–2060, `lem81` lines 2170–2210, `uniq_var3` lines 2245–2310):** Multiplying $u \in W^{1,r}(\Omega)$ by an interior cutoff $\xi \in C_c^\infty(\Omega)$ so that $\xi u \in W_0^{1,r}(\Omega)$ with $\nabla(\xi u) = u \nabla\xi + \xi \nabla u$ (Brezis Proposition 9.4; Evans §5.2.2 Theorem 1(iv)).
- **Stampacchia truncation, lattice operations $(u - c)_+$ and $\max(u_1, u_2)$, and $\nabla u = 0$ a.e. on level sets (`cor:strong_grad` lines 2028–2060, `lem81` lines 2170–2210, `uniq_var3` lines 2245–2310, `gap:max-sobolev`):** Testing variational inequalities against $\tilde{u} = \max(u_1, u_2 - \varepsilon) \in W^{1,r}(Q_T)$ and using $D\tilde{u} = Du_1 \mathbf{1}_{\{u_1 > u_2 - \varepsilon\}} + Du_2 \mathbf{1}_{\{u_1 \le u_2 - \varepsilon\}}$ a.e. (Brezis Proposition 9.5; Evans §5.10 Problems 17–18).
- **Boundary trace $T : W^{1,r}(\Omega) \to L^r(\partial\Omega; \mathcal{H}^{N-1})$ and integration by parts (`eq:convJ` lines 1776–1783, `boundary` lines 1880–1900, `u:lateral-weak` lines 1979–1993, `gap:sobolev-trace`):** Pairing the lateral trace of $u$ against the prescribed normal flux $j \in L^\infty((0,T)\times\partial\Omega)$ (Brezis Theorem 9.17 & Proposition 9.18; Evans §5.5 Theorems 1–2; coordinated with `docs/LIPSCHITZ_DOMAIN_PLAN.md` Group 3 and `docs/GR_DOMAIN_PLAN.md` Group 4).
- **Rellich–Kondrachov compact embedding $W^{1,r}(\Omega) \Subset L^{q'}(\Omega)$ (`u:localized-compactness` lines 2250–2260, `gap:Simon`):** Used with Aubin–Lions–Simon to extract strong $L^{q'}(\Omega_1)$ convergence of $\xi u_n$ on $\Omega_1 \Subset \Omega$ (Brezis Theorem 9.16; Evans §5.7 Theorem 1).

#### 2. `FerreiraGomesUcer2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`; mapped in `paper_registry/analysis/FerreiraGomesUcer2025.md` & `FerreiraGomesUcer2025-port-plan.md`)
Set on $\mathbb{T}^d$, with `used_by` entries on Brezis rows 165, 166, 168, 169, 171, 172, 183:
- **$W^{1,\bar\gamma}(\mathbb{T}^d)$ Banach, reflexivity, separability, and weak-limit closure (`sec:preliminaries` lines 495–545, `lem:weak.is.strong` lines 1066–1255):** Proved on `main` in `lean/AnalysisBase/Sobolev/Torus.lean` (`weakGradientGraph_closed`, `reflexive`, `separableSpace`).
- **Smooth density and Friedrichs mollification (`lem:weak.is.strong` line 1158):** Proved on `main` in `lean/AnalysisBase/Sobolev/TorusDensity.lean` (`dense_range_ofSmooth`).
- **Product rule, chain rule, and positive/negative-part truncation (`lem:ADFGU` lines 690–760, `lem:positivity` lines 1130–1205):** Proved on `main` in `lean/AnalysisBase/Sobolev/TorusLattice.lean` (`posPart`, `negPart`, `abs`, `gradient_eq_zero_ae_on_const`).
- **Poincaré–Wirtinger inequality (`lem:weak.is.strong` line 1244):** Proved on `main` in `lean/AnalysisBase/Sobolev/TorusPoincare.lean` (`poincare_mean_zero_lp`).

#### 3. `GomesUcer2026` (`literature/papers/GomesUcer2026/main.tex`; mapped in `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`)
Set on the cylinder $\Omega_T = (0,T) \times \mathbb{T}^d$, with `used_by` entries on Brezis rows 143, 165, 166, 168, 169, 171, 172, 181, 182:
- **Space-time Sobolev space $W^{1,\gamma}(\Omega_T)$ and terminal-trace subspace $W^{1,\gamma}_T(\Omega_T)$ (`sec:proof-weak-exists` lines 815–920):** Proved on `main` in `lean/AnalysisBase/Sobolev/Cylinder.lean` and `CylinderTraceTheorem.lean`.
- **Negative-part Stampacchia truncation $(u_\varepsilon)^- \in W^{1,\gamma}(\Omega_T)$ with $\nabla(u_\varepsilon)^- = -\mathbf{1}_{\{u_\varepsilon < 0\}}\nabla u_\varepsilon$ (`prop:uepsi-lower-bound-A` lines 1015–1085):** Requires the Euclidean/cylinder open-domain chain rule and level-set derivative vanishing on $(0,T) \times \mathbb{T}^d$ (Brezis Proposition 9.5; Deliverable Group 3 below).
- **Zero extension in time and shifted space-time mollification (`eq:upsilon-mollified` & `lem:trace-approx` lines 1420–1560):** Extends $v \in W^{1,\gamma}_T(\Omega_T)$ by $0$ on $[T, T+1] \times \mathbb{T}^d$ and convolves with a one-sided kernel supported in $[0,1] \times B(0,1)$ (Brezis Theorem 9.2 & Theorem 9.17; Evans §5.3.1 Theorem 1 & §5.5 Theorem 2).
- **Absolute continuity along lines (`lem:bv-chain` lines 2110–2160):** Proved on `work/SOBOLEV-LINES` in `lean/AnalysisBase/Sobolev/SobolevLines.lean` (`sobolev_one_variable_absolutelyContinuous`, `sobolev_restricted_to_lines`).

#### 4. `GomesPimentelSanchezMorgado2015` (`literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`) & `GomesPimentelSanchezMorgado2016` (`literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`; mapped in `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md`)
Set on $\mathbb{T}^d$ and $[0,T] \times \mathbb{T}^d$, with `used_by` entries on Brezis rows 165, 168, 169, 173, 174, 175, 176, 177, 178, 179, 180, 183:
- **Gagliardo–Nirenberg–Sobolev embedding $W^{1,p}(\mathbb{T}^d) \hookrightarrow L^{p^*}(\mathbb{T}^d)$ for $1 \le p < d$, and specifically $H^1(\mathbb{T}^d) \hookrightarrow L^{2d/(d-2)}(\mathbb{T}^d)$ (`cpde_final.tex` Proposition 5.2 `elsoe1` / Lemma 5.3 `ctpt` lines 890–940, Theorem 6.1 `em` / Corollary 6.2 `ppp2` lines 1025–1140; `super-April2015.tex` Proposition 3.3 `emsupere` lines 605–695, Lemma 6.2 `uReg1` lines 1120–1185):** In the sibling `WeakStrongMFG/Quadratic/SobolevEmbedding.lean` (lines 401–490), this is proved by lifting $u \in W^{1,p}(\mathbb{T}^d)$ to a $\mathbb{Z}^d$-periodic function on $\mathbb{R}^d$, multiplying by a cutoff $\eta \in C_c^\infty(B(0, R))$ with $\eta \equiv 1$ on $[0,1]^d$ so that $\eta \tilde{u} \in W_0^{1,p}(B(0, R))$, and applying the **Euclidean Gagliardo–Nirenberg–Sobolev inequality on $W_0^{1,p}(\Omega)$** (Brezis Theorem 9.9 & Corollary 9.11; Evans §5.6.1 Theorems 1 & 3; Deliverable Group 2 below).
- **Morrey's embedding $W^{1,p}(\Omega) \hookrightarrow C^{0, 1 - d/p}(\bar\Omega)$ for $p > d$ (`cpde_final.tex` Lemma 12.1 `mholder` lines 2310–2335, Lemma 13.3 `lemma01sec17` lines 2595–2640):** Deduces Hölder continuity from high-$L^p$ gradient bounds via Euclidean Morrey's inequality (Brezis Theorem 9.12 & Corollary 9.14; Evans §5.6.2 Theorem 4; Deliverable Group 4 below).
- **Rellich–Kondrachov compactness (`cpde_final.tex` Section 11 lines 2150–2260; `super-April2015.tex` Section 9 lines 1550–1635):** Compact embedding $W^{1,p} \Subset L^q$ for $q < p^*$ (Brezis Theorem 9.16; Evans §5.7 Theorem 1; Deliverable Group 5 below).

#### 5. `FerreiraGomesTada2021` (`literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`; mapped in `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`)
Set on $\Omega_T = (0,T) \times \mathbb{T}^d$, with `used_by` entries on Brezis rows 165, 176, 179, 180, 181, 183:
- **Higher-order Sobolev spaces $H^m(\Omega_T)$ and $W^{k,p}(\Omega)$ (`DOPWS1` lines 420–465, `DMPWS1` lines 625–665):** Uses $H^{2k}(\Omega_T)$ with $2k > d/2 + 7$ (Brezis §9.6 Remarks 21–24, p. 292; Evans §5.2.2 Definition, p. 258).
- **Higher-order Morrey embedding $H^{2k-3}(\Omega_T) \hookrightarrow C^{4,l}(\bar\Omega_T)$ (`eq:MorreyET` lines 785–815) and Gagliardo–Nirenberg interpolation (`eqvp-4` lines 1190–1220):** Iterates first-order Sobolev and Morrey embeddings across multi-index derivatives (Brezis Corollary 9.15; Evans §5.6.3 Theorem 6).
- **Rellich–Kondrachov compactness $H^{2k}(\Omega_T) \Subset H^{2k-2}(\Omega_T) \times H^{2k-1}(\Omega_T)$ (`ACC` lines 1430–1603):** Compact embedding between consecutive Sobolev orders (Brezis Theorem 9.16; Evans §5.7 Theorem 1).

---

### 1.2 Architectural Relationship Between Euclidean Domains, the Torus, the Cylinder, and the Domain Plans

To avoid duplicate proof obligations and keep a single canonical functional-analytic pattern across `AnalysisBase/Sobolev/`, the Euclidean-domain spaces relate to the existing modules and plans as follows:

1. **Identical Closed-Graph Architecture (`Torus.W1p`, `Cylinder.SobolevGraph`, `Euclidean.W1p`):**
   - On the torus (`lean/AnalysisBase/Sobolev/Torus.lean`, `docs/TORUS_SOBOLEV.md`), `AnalysisBase.Sobolev.Torus.W1p d p` is the closed submodule `weakGradientGraph d p` of `Lp ℝ p (torusMeasure d) × (Fin d → Lp ℝ p (torusMeasure d))`, cut out as the intersection of the kernels of continuous test-pairing functionals `weakTest i φ` for `1 ≤ p ≤ ∞`.
   - On the periodic cylinder (`lean/AnalysisBase/Sobolev/Cylinder.lean`, `docs/CYLINDER_SOBOLEV.md`), `AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p` is the closed submodule of `Option (Option (Fin d)) → Lp ℝ p (cylinderMeasure d T)` cut out by space-time test pairings.
   - On an open Euclidean domain $\Omega \subseteq \mathbb{R}^d$, `AnalysisBase.Sobolev.Euclidean.W1p d p Ω` uses the **exact same closed-graph design**: it is a closed submodule of
     $$\mathrm{Ambient}\;d\;p\;\Omega := L^p(\Omega) \times (\mathrm{Fin}\;d \to L^p(\Omega))$$
     (where $L^p(\Omega) = \mathrm{Lp}\;\mathbb{R}\;p\;(\mathrm{volume.restrict}\;\Omega)$), cut out by the kernels of `weakTest i hφ` for smooth compactly supported test functions $\varphi \in C_c^\infty(\Omega)$. By Hölder's inequality (`ContinuousLinearMap.lpPairing`), every `weakTest i hφ` is continuous for **all** $1 \le p \le \infty$ (`[Fact (1 ≤ p)]`), so completeness (`CompleteSpace`), reflexivity for $1 < p < \infty$ (`AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed` + `AnalysisBase.Lp.reflexive_lp`), and separability for $1 \le p < \infty$ (`separableSpace_dual_lp`) carry over verbatim from `Torus.lean`!
2. **Zero-Trace Subspace $W_0^{1,p}(\Omega)$ in the Same Ambient Product:**
   - Following `EllipticPdes.Sobolev.W0kp` (`EllipticPdes/Sobolev/Wkp0.lean:126`), `W1p0 d p Ω` is defined as `(Submodule.span ℝ (testGraphs d p Ω)).topologicalClosure` inside `Ambient d p Ω`, with the inclusion `w1p0_le_w1p : W1p0 d p Ω ≤ W1p d p Ω` proved in 5 lines from `weakGradientGraph_closed` and integration by parts on smooth test functions.
   - Defining `W1p0 d p Ω` as a closed submodule of `Ambient d p Ω` (rather than a submodule of the subtype `W1p d p Ω`) makes both `W1p0 d p Ω` and `W1p d p Ω` submodules of the same normed space `Ambient d p Ω`:
     - Zero extension `extendByZero` from `Ambient d p Ω` to `Ambient d p univ` is a linear isometry that maps each test-function graph in $\Omega$ to the same test-function graph in $\mathbb{R}^d$, so Brezis Theorem 9.17 (zero extension $W_0^{1,p}(\Omega) \hookrightarrow W^{1,p}(\mathbb{R}^d)$) follows by continuity on topological closures!
     - Any theorem proved on smooth compactly supported test functions in `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` (`poincare_bounded_support_c1`, `gagliardo_nirenberg_sobolev_c1`, `sobolev_bounded_support_c1`, `sobolev_interpolated_c1`) transfers to `W1p0 d p Ω` directly by density of `Submodule.span ℝ (testGraphs d p Ω)` in `W1p0 d p Ω`.
3. **Transfer Bridge Between `Euclidean.W1p` / `W1p0` and `Torus.W1p`:**
   - Every $u \in \mathrm{Torus.W1p}\;d\;p$ lifts via `torusQuotient d : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)` to a locally $L^p$ periodic function on $\mathbb{R}^d$ whose restriction to any bounded open set $\Omega \subset \mathbb{R}^d$ (in particular the open unit cube $(0,1)^d$ or ball $B(0, 2)$) belongs to `Euclidean.W1p d p Ω`.
   - Multiplying that periodic lift by a fixed smooth cutoff $\eta \in C_c^\infty(B(0, 2))$ with $\eta \equiv 1$ on $[0, 1]^d$ produces a bounded linear map $\mathrm{Torus.W1p}\;d\;p \to \mathrm{Euclidean.W1p0}\;d\;p\;(B(0, 2))$. Composing this map with `gagliardo_nirenberg_sobolev_w1p0`, `morrey_w1p0`, and `rellich_kondrachov_w1p0` yields Gagliardo–Nirenberg–Sobolev, Morrey, and Rellich–Kondrachov on $\mathbb{T}^d$ in ~60 lines without duplicating the Euclidean embedding proofs.
4. **Relationship to `docs/GR_DOMAIN_PLAN.md` and `docs/LIPSCHITZ_DOMAIN_PLAN.md`:**
   - **Open boxes (`docs/GR_DOMAIN_PLAN.md`):** `HasBoxWeakDeriv I u v i` in `GR_DOMAIN_PLAN.md` (Section 3.1) is definitionally `HasWeakPartialDeriv (boxOpen I) i u v` once the test-function quantification is unified (see Section 3.1 below). Thus `W^{1,p}(\mathrm{boxOpen}\;I)` is simply `Euclidean.W1p d p (boxOpen I)`, and the reflection extension in `GR_DOMAIN_PLAN.md` Group 5 (`BOX-REFLECTION`) maps `Euclidean.W1p d p (boxOpen I)` into `Euclidean.W1p d p (boxOpen J)`.
   - **Lipschitz and $C^1$ domains (`docs/LIPSCHITZ_DOMAIN_PLAN.md`):** `LIPSCHITZ_DOMAIN_PLAN.md` Group 2 (`SOBOLEV-EXTENSION-AND-RELLICH`) and Group 3 (`SOBOLEV-TRACE-AND-ZERO-TRACE`) consume `Euclidean.W1p d p Ω` and `Euclidean.W1p0 d p Ω` to state:
     - the extension operator $E : W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ (`exists_sobolev_extension_subset`, Brezis Theorem 9.7 / Evans §5.4 Theorem 1);
     - global density of $C_c^\infty(\mathbb{R}^d)|_\Omega$ in $W^{1,p}(\Omega)$ (`dense_contDiffOn_closure_w1p`, Brezis Corollary 9.8 / Evans §5.3.3 Theorem 3);
     - the boundary trace $T : W^{1,p}(\Omega) \to L^p(\partial\Omega; \mathcal{H}^{d-1})$ and kernel characterization $u \in W_0^{1,p}(\Omega) \iff Tu = 0$ (`exists_sobolev_trace_clm`, `mem_w1p0_iff_trace_eq_zero`, Brezis Theorem 9.17 / Evans §5.5 Theorems 1–2).
   - **Division of labor:** `SOBOLEV-PORT-PLAN` owns all domain-independent and interior/whole-space/$W_0^{1,p}(\Omega)$ results of Brezis Chapter 9 & Evans Chapter 5 (Banach/reflexivity/separability, Friedrichs local mollification, Meyers–Serrin interior $C^\infty(\Omega) \cap W^{1,p}(\Omega)$ density, difference quotients, product rule, chain rule & Stampacchia truncation, change of variables, zero extension on $W_0^{1,p}(\Omega)$, Poincaré on $W_0^{1,p}(\Omega)$, $W^{-1,p'}(\Omega)$ duality, Gagliardo–Nirenberg–Sobolev, Morrey, and Rellich–Kondrachov on $W_0^{1,p}(\Omega)$ and $\mathbb{R}^d$, plus their immediate corollaries on extension domains and $\mathbb{T}^d$). Boundary chart flattening, Lipschitz/$C^1$ extension operators, and $\partial\Omega$ surface traces remain in `LIPSCHITZ-DOMAIN-PLAN` Groups 1–3 and `GR-DOMAIN-PLAN` Groups 4–5.

---

## 2. Inventory of Existing Declarations and Port-vs.-Reproof Judgment

### 2.1 What Mathlib (`v4.28.0`) Already Has

Confirmed by searching `.lake/packages/mathlib/Mathlib/`:
- **Variational lemma on open sets:** `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (`Mathlib/Analysis/Calculus/BumpFunction/Convolution.lean:456`): if $f$ is locally integrable on an open set $U \subseteq E$ and $\int_U \varphi(x) f(x)\,dx = 0$ for all $\varphi \in C_c^\infty(U)$, then $f = 0$ a.e. on $U$. (Directly gives uniqueness of weak derivatives `HasWeakPartialDeriv.unique`!)
- **Smooth bump functions and mollifier approximation:** `ContDiffBump` (`Mathlib/Analysis/Calculus/BumpFunction/Basic.lean`), `ContDiffBump.normed` (`Mathlib/Analysis/Calculus/BumpFunction/Normed.lean`), `HasCompactSupport.convolution_tendsto_right` (`Mathlib/Analysis/Calculus/BumpFunction/Convolution.lean:345`), and `exists_contDiff_tsupport_subset` (`Mathlib/Analysis/Calculus/BumpFunction/InnerProduct.lean:436`).
- **Differentiation under convolution:** `HasCompactSupport.hasFDerivAt_convolution_right` and `HasCompactSupport.contDiff_convolution_right` (`Mathlib/Analysis/Calculus/Convolution.lean`).
- **Smooth partitions of unity:** `SmoothPartitionOfUnity` and ` SmoothPartitionOfUnity.exists_isSubordinate` (`Mathlib/Geometry/Manifold/PartitionOfUnity.lean`).
- **$C^1$ change of variables (Jacobian formula):** `integral_image_eq_integral_abs_det_fderiv_smul` (`Mathlib/MeasureTheory/Function/Jacobian.lean:1213`).
- **1D absolute continuity and integration by parts:** `AbsolutelyContinuousOnInterval` and `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` (`Mathlib/Analysis/BoundedVariation.lean` / `IntervalIntegral.lean`).

### 2.2 What This Project (`lean/`) Already Has (on `main` and Completed Task Branches)

Confirmed by inspecting `lean/` and completed task branches:
- **Functional Analysis & $L^p$ Foundations (`main`):**
  - `AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed` (`lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean`): closed subspace of a reflexive Banach space is reflexive (Eberlein–Šmulian / Pettis).
  - `AnalysisBase.Lp.reflexive_lp` (`lean/AnalysisBase/Lp/Reflexive.lean`): reflexivity of $L^p(\mu)$ for $1 < p < \infty$.
  - `AnalysisBase.Lp.Duality` (`lean/AnalysisBase/Lp/Duality.lean`): Riesz representation $(L^p(\mu))^* \cong L^{p'}(\mu)$ for $1 \le p < \infty$.
  - `AnalysisBase.Lp.Lyapunov` (`lean/AnalysisBase/Lp/Lyapunov.lean`): `eLpNorm_lyapunov` ($L^p$–$L^q$ interpolation).
  - `AnalysisBase.Lp.KolmogorovRiesz` (`lean/AnalysisBase/Lp/KolmogorovRiesz.lean`): `totallyBounded_of_unifTight_of_uniformTranslationEquicontinuous` and compact-subset restriction on $\mathbb{R}^d$.
- **Torus and Cylinder Sobolev Spaces (`main`):**
  - `AnalysisBase.Sobolev.Torus` (`lean/AnalysisBase/Sobolev/Torus.lean`, 431 lines): `Ambient`, `testPairing`, `weakTest`, `weakGradientGraph`, `W1p`, `value`, `gradient`, `reflexive`, `separableSpace_dual_lp`, `separableSpace`.
  - `AnalysisBase.Sobolev.TorusDensity` (`lean/AnalysisBase/Sobolev/TorusDensity.lean`): `dense_range_ofSmooth`.
  - `AnalysisBase.Sobolev.TorusLattice` (`lean/AnalysisBase/Sobolev/TorusLattice.lean`, 545 lines): `tendsto_bounded_mul`, `smoothPosPartApprox`, `composition_c1_lipschitz`, `posPart`, `negPart`, `abs`, `gradient_eq_zero_ae_on_const`.
  - `AnalysisBase.Sobolev.TorusPoincare` (`lean/AnalysisBase/Sobolev/TorusPoincare.lean`): `poincare_mean_zero_lp`.
  - `AnalysisBase.Sobolev.Cylinder` & `CylinderTraceTheorem` (`lean/AnalysisBase/Sobolev/Cylinder*.lean`): space-time cylinder $W^{1,p}((0,T)\times\mathbb{T}^d)$ and time-slice traces at $t = 0, T$.
- **$C_c^1(\mathbb{R}^d)$ Sobolev and Poincaré Inequalities (`work/C1-SOBOLEV-INEQUALITIES`):**
  - `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1` (`lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean:243`): $\|u\|_{L^{p^*}(\mathbb{R}^d)} \le C \sum_{i=1}^d \|\partial_i u\|_{L^p(\mathbb{R}^d)}$ for $u \in C_c^1(\mathbb{R}^d)$, $1 \le p < d$.
  - `AnalysisBase.Sobolev.sobolev_bounded_support_c1` (`SobolevInequalitiesC1.lean:328`): $\|u\|_{L^q(\Omega)} \le C \|\nabla u\|_{L^p(\Omega)}$ for $u \in C_c^1(\mathbb{R}^d)$ with $\operatorname{tsupport} u \subseteq \Omega$, $1 \le q \le p^*$.
  - `AnalysisBase.Sobolev.sobolev_interpolated_c1` (`SobolevInequalitiesC1.lean:362`): $\|u\|_{L^q(\mathbb{R}^d)} \le \|u\|_{L^p(\mathbb{R}^d)}^\alpha (C \sum_i \|\partial_i u\|_{L^p(\mathbb{R}^d)})^{1-\alpha}$.
  - `AnalysisBase.Sobolev.poincare_bounded_support_c1` (`SobolevInequalitiesC1.lean:389`): $\|u\|_{L^p(\Omega)} \le (2\,\operatorname{diam}(\Omega) + 1) \|\partial_i u\|_{L^p(\Omega)}$ for $u \in C_c^1(\mathbb{R}^d)$ with $\operatorname{tsupport} u \subseteq \Omega$, for all $d \ge 1$ and $1 \le p < \infty$.
- **ACL / Absolute Continuity on Lines (`work/SOBOLEV-LINES`):**
  - `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous` (`lean/AnalysisBase/Sobolev/SobolevLines.lean:458`): 1D weak derivative on $\mathbb{R} \iff$ a.e. equal to an absolutely continuous function on every compact interval $[a, b]$ with classical derivative $g$ a.e. (Brezis Theorem 8.2 on $\mathbb{R}$).
  - `AnalysisBase.Sobolev.sobolev_restricted_to_lines` (`SobolevLines.lean:809`): $d$-dimensional ACL characterization of weak partial derivatives on $\mathbb{R}^d$ (Evans §5.10 Problem 12 / Evans–Gariepy §4.9.2 Theorem 2).

### 2.3 Row-by-Row Analysis of Brezis Chapter 9 (`Sobolev`, rows 165–184), Chapter 8 Relation (`1D`, rows 143–156), and Evans Chapter 5: Port vs. Reproof

First, regarding **Brezis Chapter 8 (`1D`, rows 143–156)**:
- Rows 143, 145–155 (1D completeness/reflexivity/separability, approximation, difference quotients, product/chain rules, extension, $W_0^{1,p}(I)$, and $W^{-1,p'}(I)$) are the $d = 1$ special case of Chapter 9 (rows 165–184) with $\Omega = I \subseteq \mathbb{R}^1 \simeq \text{EuclideanSpace }\mathbb{R}\;(\text{Fin }1)$.
- Row 144 (**Brezis Theorem 8.2**, p. 204, `used_by = GomesUcer2026`): 1D characterization of $W^{1,p}(I)$ via absolute continuity and fundamental theorem of calculus. The whole-line and $d$-dimensional line-slicing versions are **already proved** on `work/SOBOLEV-LINES` (`sobolev_one_variable_absolutelyContinuous`, `sobolev_restricted_to_lines`). Extending `sobolev_one_variable_absolutelyContinuous` from $\mathbb{R}$ to an open interval $I = (a, b) \subseteq \mathbb{R}$ takes ~80 lines using the same primitive `t ↦ ∫ s in t₀..t, g s` with basepoint $t_0 \in (a, b)$, and gives the 1D Morrey/Ascoli embedding $W^{1,p}(a, b) \hookrightarrow C([a, b])$ unconditionally.

The table below evaluates every row of Brezis Chapter 9 (`Brezis2011-classified.csv` rows 165–184) alongside its Evans Chapter 5 counterpart and the read-only siblings `DeGiorgi` (`<sibling folders>/DeGiorgi/DeGiorgi/`), `EllipticPDE-0ccb4cf` (`~/WorkLocal/lean4mfg/external/EllipticPDE-0ccb4cf/lean/EllipticPdes/`), and `TauCeti-e8758b7` (`~/WorkLocal/lean4mfg/external/TauCeti-e8758b7/TauCeti/`):

| CSV Row | Brezis Ch. 9 Result | Evans Ch. 5 Reference | `used_by` in CSV (+ `GR2026`) | Sibling Declaration(s) | Port vs. Reproof Judgment |
|---|---|---|---|---|---|
| 165 | **Prop 9.1** (p. 265): $W^{1,p}(\Omega)$ is Banach for $1 \le p \le \infty$, reflexive for $1 < p < \infty$, separable for $1 \le p < \infty$ | §5.2.3 Thm 2 (p. 262) | `FGU2025`, `GU2026`, `GPSM2015`, `GPSM2016`, `FGT2021`, `GR2026` | `DeGiorgi/SobolevSpace/Witnesses.lean` (`MemW1p`, `MemW1pWitness` — predicates only, no Banach space type); `EllipticPdes/Sobolev/Wkp.lean` (`Wkp`, `isClosed_Wkp`, `Wkp.completeSpace`, 193 lines) | **Adapt/Reprove (~160 lines):** Use the closed-graph `Submodule ℝ (Ambient d p Ω)` design already proved in `lean/AnalysisBase/Sobolev/Torus.lean` (`weakGradientGraph_closed`, `reflexive`, `separableSpace`). Do not port `DeGiorgi`'s unbundled predicate as the primary space. |
| 166 | **Thm 9.2 (Friedrichs)** (p. 266): For $u \in W^{1,p}(\Omega)$ ($1 \le p < \infty$), $\exists u_n \in C_c^\infty(\mathbb{R}^d)$ with $u_n|_\Omega \to u$ in $L^p(\Omega)$ and $\nabla u_n|_\omega \to \nabla u|_\omega$ in $L^p(\omega)$ for all $\omega \Subset \Omega$ | §5.3.1 Thm 1 (p. 264) & §5.3.2 Thm 2 (Meyers–Serrin, p. 264) | `FGU2025`, `GU2026`, `GR2026` | `DeGiorgi/SobolevSpace/Approximation.lean` (`exists_smooth_compactSupport_W1p_approx_univ`, lines 714–754, restricted to $1 < p < \infty$); `EllipticPdes/Embedding/Convolution.lean` + `Analysis/Mollifier.lean` (`hasWeakGradOn_mollify`, all $1 \le p < \infty$) | **Port & Refactor (~280 lines):** Port the mollifier-commutation and cutoff core from `DeGiorgi/SobolevSpace/Approximation.lean` + `EllipticPdes/Embedding/Convolution.lean`, replacing `DeGiorgi`'s $1 < p$ `LpSpaces` dependency with Mathlib's `HasCompactSupport.convolution_tendsto_right` so $1 \le p < \infty$ is covered, and include Meyers–Serrin interior density ($C^\infty(\Omega) \cap W^{1,p}(\Omega)$ dense in $W^{1,p}(\Omega)$). |
| 167 | **Prop 9.3** (p. 267): Characterization of $W^{1,p}(\Omega)$ ($1 < p \le \infty$) via dual bound $\left|\int_\Omega u \partial_i\varphi\right| \le C\|\varphi\|_{L^{p'}}$ and difference quotients $\|\tau_h u - u\|_{L^p(\omega)} \le C|h|$ (plus forward bound for $p = 1$) | §5.8.2 Thm 3 (p. 292) | `GR2026` (via translation compactness) | Not in `DeGiorgi`; `EllipticPdes/Regularity/DifferenceQuotient.lean` & `Analysis/LqDerivative.lean`; `TauCeti/Analysis/Sobolev/W1p/DifferenceQuotient.lean` (`eLpNorm_translate_sub_le`, `hasWeakGrad_of_bdd_diffQuotient`) | **Port/Adapt (~180 lines):** Forward difference-quotient bound for all $1 \le p < \infty$ follows from FTC on lines (`SobolevLines.lean`) or `Friedrichs` approximation; converse for $1 < p \le \infty$ follows in ~80 lines from `AnalysisBase.Lp.Duality` and `AnalysisBase.Lp.Reflexive` (already on `main`). |
| 168 | **Prop 9.4** (p. 269): $W^{1,p}(\Omega) \cap L^\infty(\Omega)$ is an algebra, with $\partial_i(uv) = v \partial_i u + u \partial_i v$ | §5.2.2 Thm 1(iv) (p. 261) | `FGU2025`, `GU2026`, `GPSM2015`, `GR2026` | `DeGiorgi/SobolevSpace/WeakDerivatives.lean` (`HasWeakPartialDeriv.mul_smooth`, lines 201–268, 68 lines); `TauCeti/Analysis/Sobolev/W1p/Multiplication.lean` (`hasWeakDeriv_mul_of_memLp_top`) | **Port + Extend (~140 lines):** Port `HasWeakPartialDeriv.mul_smooth` directly from `DeGiorgi` (68 lines) in Group 1; deduce the general $W^{1,p}(\Omega) \cap L^\infty(\Omega)$ product rule in Group 3 from Friedrichs local mollification (Thm 9.2) + `tendsto_bounded_mul` (`TorusLattice.lean:74`). |
| 169 | **Prop 9.5** (p. 270) & Remarks 8–9: Chain rule $G \circ u \in W^{1,p}(\Omega)$ for $G \in C^1(\mathbb{R})$ with $G(0)=0, G' \in L^\infty$; Stampacchia truncations $u^+, u^-, |u| \in W^{1,p}(\Omega)$; $\nabla u = 0$ a.e. on $\{u = c\}$ | §5.10 Problems 17–18 (p. 308); Gilbarg–Trudinger Lemmas 7.5–7.7 | `FGU2025`, `GU2026`, `GPSM2015`, `GR2026` | `DeGiorgi/SobolevChainRule.lean` (935 lines) & `PositivePart.lean` (923 lines) — $p = 2$ only, depends on ball extension; `EllipticPdes/Embedding/ChainRule.lean` (175 lines) & `lean/AnalysisBase/Sobolev/TorusLattice.lean` (545 lines) — all $1 \le p \le \infty$, local mollification | **Do NOT port `DeGiorgi/SobolevChainRule.lean`** (which is $p=2$-only and pulls in 5,500 lines of ball extension). **Adapt `TorusLattice.lean` & port `EllipticPdes/Embedding/ChainRule.lean` (~220 lines):** uses local mollification on balls $B \Subset \Omega$ and `smoothPosPartApprox`, working on any open $\Omega \subseteq \mathbb{R}^d$ for all $1 \le p \le \infty$. |
| 170 | **Prop 9.6** (p. 270): Change of variables under bi-Lipschitz / $C^1$ diffeomorphism $H : \Omega' \to \Omega$ | §5.2.3 Thm 3 (p. 263) | `GR2026` (`lem:regularization`, `lem:regularization2`) | `EllipticPdes/Extension/ShearWeakGrad.lean` & `Reflect.lean`; `TauCeti/Analysis/Sobolev/W1p/ChangeOfVariables.lean` | **Port/Adapt (~160 lines):** Port $C^1$-diffeomorphism change of variables using `Mathlib/MeasureTheory/Function/Jacobian.lean` (`integral_image_eq_integral_abs_det_fderiv_smul`) + local mollification; boundary shear/reflection specializations are in `LIPSCHITZ-DOMAIN-PLAN` Group 1 and `GR-DOMAIN-PLAN` Group 5. |
| 171 | **Thm 9.7** (p. 272): Bounded linear extension $P : W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ on $C^1$/Lipschitz domains ($1 \le p \le \infty$) | §5.4 Thm 1 (p. 268) | `FGU2025`, `GU2026`, `GR2026` | `DeGiorgi/BallExtension*.lean` (~5,500 lines, unit ball & $1 < p < \infty$ only); `EllipticPdes/Extension/Operator.lean` (`exists_extension_subset`, all $1 \le p \le \infty$, $C^1$ domains) | **Do NOT port `DeGiorgi/BallExtension*.lean`.** Already planned in `docs/LIPSCHITZ_DOMAIN_PLAN.md` Group 2 (`exists_sobolev_extension_subset`, porting `EllipticPdes/Extension/Operator.lean`) and `docs/GR_DOMAIN_PLAN.md` Group 5 (`BOX-REFLECTION`). |
| 172 | **Cor 9.8** (p. 276): Global density of $C_c^\infty(\mathbb{R}^d)|_\Omega$ in $W^{1,p}(\Omega)$ ($1 \le p < \infty$) on $\mathbb{R}^d$ and extension domains | §5.3.3 Thm 3 (p. 266) | `FGU2025`, `GU2026`, `GR2026` | `DeGiorgi/SobolevSpace/Approximation.lean` (`exists_smooth_compactSupport_W1p_approx_univ`, whole space); `EllipticPdes/Extension/GlobalApproximation.lean` (`exists_smooth_tendsto_of_hasWeakGradOn`) | **Split cleanly:** Prove whole-space density $W_0^{1,p}(\mathbb{R}^d) = W^{1,p}(\mathbb{R}^d)$ and abstract extension-domain density in Group 3 (~90 lines); bounded Lipschitz/$C^1$ domain density is in `LIPSCHITZ-DOMAIN-PLAN` Group 2 (`dense_contDiffOn_closure_w1p`). |
| 173 | **Thm 9.9** (p. 278): Gagliardo–Nirenberg–Sobolev $\|u\|_{L^{p^*}(\mathbb{R}^d)} \le C\|\nabla u\|_{L^p(\mathbb{R}^d)}$ for $u \in W^{1,p}(\mathbb{R}^d)$, $1 \le p < d$ | §5.6.1 Thm 1 (p. 277) | `GPSM2015`, `GPSM2016` | `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` (`gagliardo_nirenberg_sobolev_c1`, proved on `work/C1-SOBOLEV-INEQUALITIES`); `DeGiorgi/WholeSpaceSobolev.lean` (`sobolev_of_approx`, `wholeSpace_sobolev_inequality`, 462 lines) | **Port limit bridge (~120 lines):** Combine `gagliardo_nirenberg_sobolev_c1` (already proved!) with `sobolev_of_approx` (Fatou's lemma along an a.e.-convergent subsequence) from `DeGiorgi/WholeSpaceSobolev.lean` to get GNS on $W_0^{1,p}(\Omega)$ (Group 2) and $W^{1,p}(\mathbb{R}^d)$ (Group 3). |
| 174 | **Cor 9.10** (p. 281): $W^{1,p}(\mathbb{R}^d) \hookrightarrow L^q(\mathbb{R}^d)$ for $p \le q \le p^*$ ($1 \le p < d$) | — | `GPSM2015`, `GPSM2016` | `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` (`sobolev_interpolated_c1`) + `lean/AnalysisBase/Lp/Lyapunov.lean` (`eLpNorm_lyapunov`) | **Derive (~40 lines):** Immediate from Thm 9.9 + `AnalysisBase.Lp.eLpNorm_lyapunov` (already on `main`). |
| 175 | **Cor 9.11** (p. 281): $W^{1,d}(\mathbb{R}^d) \hookrightarrow L^q(\mathbb{R}^d)$ for all $d \le q < \infty$ | §5.6.1 Problem 9 / §5.6.3 | `GPSM2015`, `GPSM2016` | `EllipticPdes/Embedding/DomainSobolev.lean` | **Prove (~90 lines):** Apply Thm 9.9 to $|u|^s \in W^{1, r}(\mathbb{R}^d)$ (or interpolate via `sobolev_interpolated_c1` with $p < d$ on bounded supports / $W^{1,d}(\mathbb{R}^d)$). |
| 176 | **Thm 9.12 (Morrey)** (p. 282): For $p > d$ and $u \in W^{1,p}(\mathbb{R}^d)$, $u$ has a continuous representative with $|u(x) - u(y)| \le C |x - y|^{1 - d/p} \|\nabla u\|_{L^p}$ and $\|u\|_{L^\infty} \le C \|u\|_{W^{1,p}}$ | §5.6.2 Thm 4 (p. 280) | `GPSM2015`, `FGT2021` | `EllipticPdes/Embedding/RayIntegral.lean` + `Morrey.lean` (`morrey_holder_c1`, `exists_holderWith_ae_of_w1p`) | **Port (~320 lines):** Port the ray-integral / Riesz-potential proof of Morrey's inequality on $C_c^1(\mathbb{R}^d)$ and its density passage to $W_0^{1,p}(\Omega)$ and $W^{1,p}(\mathbb{R}^d)$ from `EllipticPdes/Embedding/RayIntegral.lean` + `Morrey.lean` (Group 4). |
| 177–179 | **Cors 9.13, 9.14, 9.15** (pp. 284–285): Sobolev, Morrey, and higher-order $W^{m,p}(\Omega)$ embeddings on extension domains $\Omega \subseteq \mathbb{R}^d$ | §5.6.3 Thms 5–6 (pp. 282–284) | `GPSM2015`, `GPSM2016`, `FGT2021` | `EllipticPdes/Embedding/DomainSobolev.lean` & `DomainHolder.lean` | **Compose (~120 lines):** Formulate conditionally on an extension operator $E : W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ (instantiated on boxes via `GR-DOMAIN-PLAN` Group 5, on Lipschitz/$C^1$ domains via `LIPSCHITZ-DOMAIN-PLAN` Group 2, and on $\mathbb{T}^d$ via cutoff lift). |
| 180 | **Thm 9.16 (Rellich–Kondrachov)** (p. 286): On bounded $\Omega$, $W_0^{1,p}(\Omega) \Subset L^q(\Omega)$ (any open bounded $\Omega$) and $W^{1,p}(\Omega) \Subset L^q(\Omega)$ ($C^1$/Lipschitz $\Omega$) for $1 \le q < p^*$ | §5.7 Thm 1 (p. 286) | `GPSM2015`, `GPSM2016`, `FGT2021`, `GR2026` | `lean/AnalysisBase/Lp/KolmogorovRiesz.lean` (on `main`); `EllipticPdes/Embedding/RellichLq.lean` (`rellichEmbL_isCompact_of_lt`) | **Adapt/Port (~180 lines):** Prove $W_0^{1,p}(\Omega) \Subset L^q(\Omega)$ on any bounded open $\Omega$ in Group 5 by combining zero extension (Thm 9.17), the difference-quotient translation bound (Prop 9.3), `AnalysisBase.Lp.KolmogorovRiesz`, and `AnalysisBase.Lp.Lyapunov` (`RellichLq.lean:144`). Deduce $W^{1,p}(\Omega) \Subset L^q(\Omega)$ for extension domains and $\mathbb{T}^d$. |
| 181 | **Thm 9.17** (p. 288): Zero extension $W_0^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ (any open $\Omega$), compact-support membership in $W_0^{1,p}(\Omega)$, and boundary trace characterization ($C^1$/Lipschitz $\Omega$) | §5.5 Thm 2 (p. 273) | `GU2026`, `FGT2021`, `GR2026` | `DeGiorgi/SobolevSpace/Approximation.lean` (`zeroExtend_memW1pWitness_p`, lines 96–269); `TauCeti/Analysis/Sobolev/W1p/VanishingBoundary.lean` | **Prove/Port (~100 lines):** On our closed-graph `W1p0 d p Ω`, zero extension to `W1p d p univ` is an isometric linear embedding on test-function graphs and extends by continuity to `W1p0 d p Ω` (Group 2); compact-support membership `mem_w1p0_of_hasCompactSupport` follows by mollification (Group 3); trace kernel characterization is in `LIPSCHITZ-DOMAIN-PLAN` Group 3. |
| 182 | **Prop 9.18** (p. 289): For $u \in W^{1,p}(\Omega)$ ($1 \le p < \infty$), $u \in W_0^{1,p}(\Omega) \iff \int_\Omega u \partial_i\varphi = -\int_\Omega (\partial_i u)\varphi$ for all $\varphi \in C_c^1(\mathbb{R}^d)$ | — | `GU2026`, `GR2026` | Forward direction in `DeGiorgi/SobolevSpace/Approximation.lean` (`zeroExtend_memW1pWitness_p`) | **Prove (~110 lines):** Forward direction is immediate from Thm 9.17 (`exists_extendByZero_isometry`); converse on $C^1$/Lipschitz domains follows from Thm 9.17 + boundary integration by parts (`LIPSCHITZ-DOMAIN-PLAN` Group 3). |
| 183 | **Cor 9.19 (Poincaré on $W_0^{1,p}(\Omega)$)** (p. 290): On bounded open $\Omega$, $\|u\|_{L^p(\Omega)} \le C \|\nabla u\|_{L^p(\Omega)}$ for all $u \in W_0^{1,p}(\Omega)$ ($1 \le p < \infty$) | §5.6.1 Thm 3 (p. 279) | `FGU2025`, `GPSM2015`, `GPSM2016`, `FGT2021` | `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` (`poincare_bounded_support_c1`, already proved on `work/C1-SOBOLEV-INEQUALITIES`!); `DeGiorgi/Poincare.lean` ($p=2, d \ge 2$ only) | **Derive directly (~30 lines) in Group 2:** Pass `poincare_bounded_support_c1` to the topological closure `W1p0 d p Ω` by continuity of coordinate projections! Covers all $d \ge 1$ and $1 \le p < \infty$ with explicit constant $2\,\operatorname{diam}(\Omega) + 1$. |
| 184 | **Prop 9.20** (p. 291): Canonical representation of $L \in W^{-1,p'}(\Omega) = (W_0^{1,p}(\Omega))^*$ ($1 \le p < \infty$) as $f_0 - \sum_{i=1}^d \partial_i f_i$ with $f_0, f_i \in L^{p'}(\Omega)$ | §5.9.1 Thm 1 (p. 299) | Elliptic & MFG weak formulations | `lean/AnalysisBase/Sobolev/Torus.lean` (`separableSpace_dual` Hahn–Banach pattern, line 312) + `lean/AnalysisBase/Lp/Duality.lean` | **Prove (~80 lines) in Group 2:** Extend $L : W_0^{1,p}(\Omega) \to \mathbb{R}$ to `Ambient d p Ω` by Hahn–Banach (`exists_extension_norm_eq`) and represent each coordinate functional on $L^p(\Omega)$ via `AnalysisBase.Lp.Duality`! |

### 2.4 Summary of What to Port vs. What NOT to Port from `DeGiorgi`

1. **Port from `DeGiorgi`:**
   - `HasWeakPartialDeriv.mul_smooth` (`DeGiorgi/SobolevSpace/WeakDerivatives.lean:201–268`, 68 lines): clean Leibniz rule for weak partial derivatives multiplied by a $C^1$ function.
   - Mollifier commutation and local approximation core (`DeGiorgi/SobolevSpace/Approximation.lean:270–754`), refactored to use Mathlib's `HasCompactSupport.convolution_tendsto_right` so that $p = 1$ is included alongside $1 < p < \infty$.
   - The norm bridge `norm_fderiv_eq_norm_partials` and subsequence Fatou limit passage `sobolev_of_approx` (`DeGiorgi/WholeSpaceSobolev.lean:95–315`, ~150 lines) that lift `SobolevInequalitiesC1` from $C_c^1(\mathbb{R}^d)$ to $W_0^{1,p}(\Omega)$ and $W^{1,p}(\mathbb{R}^d)$.
2. **Do NOT port from `DeGiorgi` (use `lean/AnalysisBase/Sobolev/` or `EllipticPDE-0ccb4cf` instead):**
   - Do **not** port `DeGiorgi/SobolevChainRule.lean` (935 lines) or `DeGiorgi/PositivePart.lean` (923 lines): they are restricted to $p = 2$ and $C^\infty$ compositions and depend on the unit-ball extension operator. Instead, adapt `lean/AnalysisBase/Sobolev/TorusLattice.lean` and `EllipticPdes/Embedding/ChainRule.lean`, which prove the $C^1$ chain rule, $u^+, u^-, |u|$, and level-set gradient vanishing on arbitrary open $\Omega \subseteq \mathbb{R}^d$ for **all** $1 \le p \le \infty$ in ~220 lines via local mollification on balls $B \Subset \Omega$.
   - Do **not** port `DeGiorgi/BallExtension*.lean` (~5,500 lines): it works only for the unit ball and $1 < p < \infty$. General Lipschitz/$C^1$ domain extension is already planned in `docs/LIPSCHITZ_DOMAIN_PLAN.md` Group 2 (porting `EllipticPdes/Extension/Operator.lean`), and box reflection is in `docs/GR_DOMAIN_PLAN.md` Group 5.
   - Do **not** port `DeGiorgi/Poincare.lean`: it requires $p = 2, d \ge 2$ and routes through GNS. Our `poincare_bounded_support_c1` on `work/C1-SOBOLEV-INEQUALITIES` already proves Poincaré for all $d \ge 1$ and $1 \le p < \infty$ by direct line integration, yielding `poincare_w1p0` in ~30 lines.

---

## 3. Proposed Definitions and Compiled Lean 4 Statements for the First Deliverable Groups

### 3.1 Proposed Definitions (Requiring Owner Approval)

Per Section 14 of `plan.md` and `pending_decisions.md`, Euclidean calculus and Sobolev spaces on domains use the concrete Euclidean type `E d := EuclideanSpace ℝ (Fin d)` and Lebesgue measure `volume.restrict Ω`. We propose the following definitions in `lean/AnalysisBase/Sobolev/Euclidean.lean` (namespace `AnalysisBase.Sobolev.Euclidean`), which mirror `AnalysisBase.Sobolev.Torus` line-for-line:

1. **`partialDeriv i φ x : ℝ`** — the $i$-th classical coordinate partial derivative `fderiv ℝ φ x (EuclideanSpace.single i 1)`.
2. **`IsTestFunctionOn Ω φ : Prop`** — `ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω` ($\varphi \in C_c^\infty(\Omega)$, matching Brezis Chapter 9 p. 263 and Evans §5.2.1 p. 257).
3. **`HasWeakPartialDeriv Ω i u g : Prop`** — `LocallyIntegrableOn u Ω volume`, `LocallyIntegrableOn g Ω volume`, and $\int_\Omega u(x)\,\partial_i\varphi(x)\,dx = -\int_\Omega g(x)\,\varphi(x)\,dx$ for all $\varphi$ satisfying `IsTestFunctionOn Ω φ`. Requiring `LocallyIntegrableOn` on both $u$ and $g$ guarantees that $u\,\partial_i\varphi$ and $g\,\varphi$ are integrable on $\Omega$ for every test function $\varphi$, preventing vacuous Bochner integrals (`AGENTS.md`).
4. **`Ambient d p Ω`**, **`weakGradientGraph d p Ω`**, **`W1p d p Ω`**, **`value`**, **`gradient i`** — the closed weak-gradient graph submodule of `Lp ℝ p (volume.restrict Ω) × (Fin d → Lp ℝ p (volume.restrict Ω))` and its continuous linear coordinate projections, valid for all $1 \le p \le \infty$ (`[Fact (1 ≤ p)]`).
5. **`testGraph hφ`** and **`W1p0 d p Ω`** — the graph of a test function $\varphi \in C_c^\infty(\Omega)$ in `Ambient d p Ω` and the topological closure of the span of all such graphs in `Ambient d p Ω` (Brezis §9.4 Definition, p. 287; Evans §5.2.2 Definition, p. 259).

### 3.2 Compiled Lean 4 Statements (Groups 1 and 2)

All definitions and the 11 theorem statements below were compiled with `sorry` against the pinned Mathlib in `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/SobolevPortPlanScratch.lean` using `lake env lean` with zero errors:

```lean
import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace AnalysisBase.Sobolev.Euclidean

noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The `i`-th classical coordinate partial derivative of `φ : E d → ℝ` at `x`. -/
def partialDeriv {d : ℕ} (i : Fin d) (φ : E d → ℝ) (x : E d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `φ : E d → ℝ` is a smooth test function compactly supported in `Ω` (`φ ∈ C_c^∞(Ω)`). -/
structure IsTestFunctionOn {d : ℕ} (Ω : Set (E d)) (φ : E d → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  hasCompactSupport : HasCompactSupport φ
  tsupport_subset : tsupport φ ⊆ Ω

/-- **Weak partial derivative on an open Euclidean domain `Ω ⊆ ℝ^d`**
(Brezis Chapter 9 Definition, p. 263; Evans §5.2.1 Definition, p. 257).
Both `u` and `g` are required to be locally integrable on `Ω` so that the pairings against
every `φ ∈ C_c^∞(Ω)` and `∂_i φ ∈ C_c^∞(Ω)` are genuinely integrable (avoiding vacuous Bochner
integrals). -/
structure HasWeakPartialDeriv {d : ℕ} (Ω : Set (E d)) (i : Fin d)
    (u g : E d → ℝ) : Prop where
  locallyIntegrableOn_u : LocallyIntegrableOn u Ω volume
  locallyIntegrableOn_g : LocallyIntegrableOn g Ω volume
  integral_eq : ∀ φ : E d → ℝ, IsTestFunctionOn Ω φ →
    (∫ x in Ω, u x * partialDeriv i φ x) = -∫ x in Ω, g x * φ x

/-- Ambient product space `L^p(Ω) × (Fin d → L^p(Ω))` for first-order Sobolev graphs on `Ω`,
matching `AnalysisBase.Sobolev.Torus.Ambient`. -/
abbrev Ambient (d : ℕ) (p : ℝ≥0∞) (Ω : Set (E d)) :=
  Lp ℝ p (volume.restrict Ω) × (Fin d → Lp ℝ p (volume.restrict Ω))

/-- Continuous linear pairing of `L^p(Ω)` (`1 ≤ p ≤ ∞`) against a continuous compactly supported
function `ψ` on `E d`. -/
def testPairing {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (E d)}
    {ψ : E d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Lp ℝ p (volume.restrict Ω) →L[ℝ] ℝ :=
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict Ω) p q).flip
    (((hψ.memLp_of_hasCompactSupport (μ := volume) hc).restrict Ω).toLp ψ)

lemma continuous_partialDeriv {d : ℕ} (i : Fin d) {φ : E d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (partialDeriv i φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma hasCompactSupport_partialDeriv {d : ℕ} (i : Fin d) {φ : E d → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (partialDeriv i φ) :=
  (hc.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).map_zero

/-- The weak-derivative constraint functional on `Ambient d p Ω` for coordinate `i` and a smooth
test function `φ` supported in `Ω`. -/
def weakTest {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (E d)} (i : Fin d)
    {φ : E d → ℝ} (hφ : IsTestFunctionOn Ω φ) : Ambient d p Ω →L[ℝ] ℝ :=
  (testPairing hφ.contDiff.continuous hφ.hasCompactSupport).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (testPairing (continuous_partialDeriv i hφ.contDiff)
      (hasCompactSupport_partialDeriv i hφ.hasCompactSupport)).comp
      (ContinuousLinearMap.fst ℝ _ _)

/-- The weak-gradient graph submodule in `Ambient d p Ω`, cut out as the intersection of the
kernels of all `weakTest i hφ`. -/
def weakGradientGraph (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (E d)) :
    Submodule ℝ (Ambient d p Ω) :=
  ⨅ (i : Fin d) (φ : E d → ℝ) (hφ : IsTestFunctionOn Ω φ), (weakTest (p := p) i hφ).ker

/-- **First-order Euclidean Sobolev space `W^{1,p}(Ω)`** (`1 ≤ p ≤ ∞`) as the closed weak-gradient
graph submodule of `L^p(Ω) × (Fin d → L^p(Ω))`, matching `AnalysisBase.Sobolev.Torus.W1p`
(Brezis Chapter 9 Definition, p. 263; Evans §5.2.2 Definition, p. 258). -/
abbrev W1p (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (E d)) :=
  weakGradientGraph d p Ω

/-- Forget the weak gradient to obtain the underlying `L^p(Ω)` function class. -/
def value {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (E d)} :
    W1p d p Ω →L[ℝ] Lp ℝ p (volume.restrict Ω) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (weakGradientGraph d p Ω).subtypeL

/-- Extract the `i`-th coordinate weak partial derivative in `L^p(Ω)`. -/
def gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (E d)} (i : Fin d) :
    W1p d p Ω →L[ℝ] Lp ℝ p (volume.restrict Ω) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (weakGradientGraph d p Ω).subtypeL)

/-- The `Ambient d p Ω` graph of a test function `φ ∈ C_c^∞(Ω)`. -/
def testGraph {d : ℕ} {p : ℝ≥0∞} {Ω : Set (E d)} {φ : E d → ℝ} (hφ : IsTestFunctionOn Ω φ) :
    Ambient d p Ω :=
  (((hφ.contDiff.continuous.memLp_of_hasCompactSupport
      (μ := volume) hφ.hasCompactSupport).restrict Ω).toLp φ,
   fun i => (((continuous_partialDeriv i hφ.contDiff).memLp_of_hasCompactSupport
      (μ := volume) (hasCompactSupport_partialDeriv i hφ.hasCompactSupport)).restrict Ω).toLp
      (partialDeriv i φ))

/-- **Zero-trace Sobolev space `W_0^{1,p}(Ω)`** as the topological closure in `Ambient d p Ω` of
the span of smooth compactly supported test-function graphs in `Ω`
(Brezis §9.4 Definition, p. 287; Evans §5.2.2 Definition, p. 259). -/
def W1p0 (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (E d)) :
    Submodule ℝ (Ambient d p Ω) :=
  (Submodule.span ℝ {u : Ambient d p Ω | ∃ (φ : E d → ℝ) (hφ : IsTestFunctionOn Ω φ),
    u = testGraph hφ}).topologicalClosure

/-! ### Group 1: `SOBOLEV-EUCLIDEAN-FOUNDATION` (6 results) -/

/-- **Uniqueness of weak partial derivatives on open Euclidean sets
(`Euclidean-Weak-Partial-Deriv-Unique`).**
On an open set `Ω ⊆ ℝ^d`, a locally integrable function has at most one weak partial derivative
in direction `i` up to `volume.restrict Ω`-a.e. equality (Evans §5.2.1 Lemma, p. 257). -/
theorem HasWeakPartialDeriv.unique {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {i : Fin d}
    {u g₁ g₂ : E d → ℝ}
    (h₁ : HasWeakPartialDeriv Ω i u g₁) (h₂ : HasWeakPartialDeriv Ω i u g₂) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  sorry

/-- **Equivalence of graph membership and coordinate weak partial derivatives
(`Mem-W1p-Iff-HasWeakPartialDeriv`).**
An element `u : Ambient d p Ω` belongs to `W1p d p Ω` (`1 ≤ p ≤ ∞`) if and only if each coordinate
`u.2 i` is the `i`-th weak partial derivative of `u.1` on `Ω` (Brezis Chapter 9 Definition, p. 263;
Evans §5.2.2 Definition, p. 258). -/
theorem mem_weakGradientGraph_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (E d)}
    (hΩ : IsOpen Ω) (u : Ambient d p Ω) :
    u ∈ weakGradientGraph d p Ω ↔ ∀ i : Fin d, HasWeakPartialDeriv Ω i u.1 (u.2 i) := by
  sorry

/-- **Closedness and completeness of `W^{1,p}(Ω)` (`W1p-CompleteSpace`).**
For every `1 ≤ p ≤ ∞` and every set `Ω ⊆ ℝ^d`, `weakGradientGraph d p Ω` is closed in
`Ambient d p Ω`, so `W1p d p Ω` is a Banach space (Brezis Proposition 9.1, p. 265;
Evans §5.2.3 Theorem 2, p. 262). -/
theorem weakGradientGraph_closed (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (E d)) :
    IsClosed (weakGradientGraph d p Ω : Set (Ambient d p Ω)) := by
  sorry

instance instCompleteSpaceW1p (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (E d)) :
    CompleteSpace (W1p d p Ω) :=
  (weakGradientGraph_closed d p Ω).completeSpace_coe

/-- **Reflexivity of `W^{1,p}(Ω)` for `1 < p < ∞` (`W1p-Reflexive`).**
For `1 < p < ∞`, `W1p d p Ω` is a reflexive Banach space: its canonical evaluation map into its
bidual `NormedSpace.inclusionInDoubleDual` is surjective (Brezis Proposition 9.1, p. 265). -/
theorem reflexive_w1p (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (Ω : Set (E d)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p d p Ω)) := by
  sorry

/-- **Separability of `W^{1,p}(Ω)` for `1 ≤ p < ∞` (`W1p-SeparableSpace`).**
For `1 ≤ p < ∞`, `W1p d p Ω` is a separable Banach space (Brezis Proposition 9.1, p. 265). -/
theorem separableSpace_w1p (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (Ω : Set (E d)) :
    TopologicalSpace.SeparableSpace (W1p d p Ω) := by
  sorry

/-- **Leibniz product rule for weak partial derivatives with a `C^1` multiplier
(`HasWeakPartialDeriv-Mul-Smooth`).**
If `u` has weak partial derivative `g` in direction `i` on an open set `Ω ⊆ ℝ^d` and `η : E d → ℝ`
is `C^1` on `ℝ^d`, then `η * u` has weak partial derivative `partialDeriv i η * u + η * g` on `Ω`
(Brezis Remark 4, p. 264; Evans §5.2.2 Theorem 1(iv), p. 261). -/
theorem HasWeakPartialDeriv.mul_smooth {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {i : Fin d}
    {u g η : E d → ℝ} (hu : HasWeakPartialDeriv Ω i u g) (hη : ContDiff ℝ 1 η) :
    HasWeakPartialDeriv Ω i (fun x => η x * u x)
      (fun x => partialDeriv i η x * u x + η x * g x) := by
  sorry

/-! ### Group 2: `SOBOLEV-W1P0-ZERO-EXTENSION-AND-POINCARE` (5 results) -/

/-- **Inclusion `W_0^{1,p}(Ω) ≤ W^{1,p}(Ω)` (`W1p0-Le-W1p`).**
On an open set `Ω ⊆ ℝ^d`, every test-function graph satisfies the integration-by-parts constraint,
so `W1p0 d p Ω ≤ W1p d p Ω` for all `1 ≤ p ≤ ∞` (Brezis §9.4, p. 287; Evans §5.2.2, p. 259). -/
theorem w1p0_le_w1p {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    W1p0 d p Ω ≤ W1p d p Ω := by
  sorry

/-- **Zero extension from `W_0^{1,p}(Ω)` to `W^{1,p}(ℝ^d)` (`W1p0-ExtendByZero`).**
For any open set `Ω ⊆ ℝ^d` and `1 ≤ p ≤ ∞`, extending both the function and its coordinate weak
derivatives by `0` outside `Ω` defines a continuous linear isometry from `W1p0 d p Ω` into
`W1p d p univ` (Brezis Theorem 9.17, p. 288). -/
theorem exists_extendByZero_isometry {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (E d)}
    (hΩ : IsOpen Ω) :
    ∃ E₀ : W1p0 d p Ω →ₗᵢ[ℝ] W1p d p univ,
      ∀ u : W1p0 d p Ω,
        (∀ᵐ x ∂(volume.restrict Ω), value (E₀ u) x = u.1.1 x) ∧
        (∀ᵐ x ∂(volume.restrict Ωᶜ), value (E₀ u) x = 0) ∧
        ∀ i : Fin d,
          (∀ᵐ x ∂(volume.restrict Ω), gradient i (E₀ u) x = u.1.2 i x) ∧
          (∀ᵐ x ∂(volume.restrict Ωᶜ), gradient i (E₀ u) x = 0) := by
  sorry

/-- **Poincaré's inequality on `W_0^{1,p}(Ω)` for bounded open `Ω` (`W1p0-Poincare`).**
If `Ω ⊆ ℝ^d` (`d ≥ 1`) is open and bounded and `1 ≤ p < ∞`, then for every `u : W1p0 d p Ω` and
every coordinate `i : Fin d`, `‖u.1.1‖ ≤ (2 * Metric.diam Ω + 1) * ‖u.1.2 i‖`
(Brezis Corollary 9.19, p. 290; Evans §5.6.1 Theorem 3, p. 279). -/
theorem poincare_w1p0 {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {Ω : Set (E d)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (i : Fin d) (u : W1p0 d p Ω) :
    ‖u.1.1‖ ≤ (2 * Metric.diam Ω + 1) * ‖u.1.2 i‖ := by
  sorry

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W_0^{1,p}(Ω)` (`W1p0-GNS`).**
For `1 ≤ p < d`, there exists a constant `C > 0` depending only on `d` and `p` such that for every
open set `Ω ⊆ ℝ^d` and every `u : W1p0 d (ENNReal.ofReal p) Ω`, `u.1.1` belongs to `L^{p^*}(Ω)`
with `p^* = d * p / (d - p)` and its `L^{p^*}(Ω)` seminorm is bounded by `C` times the sum of its
coordinate gradient `L^p(Ω)` norms (Brezis Theorem 9.9 & Corollary 9.11, pp. 278–281;
Evans §5.6.1 Theorem 1 & Theorem 3, pp. 277–279). -/
theorem gagliardo_nirenberg_sobolev_w1p0 {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp1 : 1 ≤ p) (hpd : p < d) [Fact (1 ≤ ENNReal.ofReal p)] :
    let pStar : ℝ := d * p / (d - p)
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (E d)), IsOpen Ω →
      ∀ u : W1p0 d (ENNReal.ofReal p) Ω,
        MemLp u.1.1 (ENNReal.ofReal pStar) (volume.restrict Ω) ∧
        (eLpNorm u.1.1 (ENNReal.ofReal pStar) (volume.restrict Ω)).toReal ≤
          C * ∑ i : Fin d, ‖u.1.2 i‖ := by
  sorry

/-- **Canonical structure of `W^{-1,p'}(Ω) = (W_0^{1,p}(Ω))^*` (`W1p0-Dual-Representation`).**
For `1 ≤ p < ∞` and any open set `Ω ⊆ ℝ^d`, every continuous linear functional
`L : W1p0 d p Ω →L[ℝ] ℝ` is represented by a family `f₀ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict Ω)`
and `f : Fin d → Lp ℝ (ENNReal.conjExponent p) (volume.restrict Ω)` via
`L u = ∫ x in Ω, u.1.1 x * f₀ x + ∑ i, ∫ x in Ω, u.1.2 i x * f i x`
(Brezis Proposition 9.20, p. 291; Evans §5.9.1 Theorem 1, p. 299). -/
theorem dual_representation_w1p0 {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {Ω : Set (E d)} (L : W1p0 d p Ω →L[ℝ] ℝ) :
    let q := ENNReal.conjExponent p
    ∃ (f₀ : Lp ℝ q (volume.restrict Ω)) (f : Fin d → Lp ℝ q (volume.restrict Ω)),
      ∀ u : W1p0 d p Ω,
        L u = (∫ x in Ω, u.1.1 x * f₀ x) + ∑ i : Fin d, ∫ x in Ω, u.1.2 i x * f i x := by
  sorry

end

end AnalysisBase.Sobolev.Euclidean
```

---

## 4. Deliverable Groups of Results (Smallest Useful First)

All six groups below belong to chapter `AnalysisBase/Sobolev` in `book/structure.toml` (`part = "AnalysisBase"`, `chapter = "Sobolev"`), with files placed in `lean/AnalysisBase/Sobolev/`, challenges in `Challenges/AnalysisBase/Sobolev/`, and vault notes in `vault/AnalysisBase/Sobolev/`.

### Group 1: `SOBOLEV-EUCLIDEAN-FOUNDATION` (6 results — compiled in Section 3.2)
- **Target file:** `lean/AnalysisBase/Sobolev/Euclidean.lean`
- **Chapter:** `AnalysisBase/Sobolev`
- **Dependencies:** `AnalysisBase.FunctionalAnalysis.Reflexive`, `AnalysisBase.Lp.Reflexive` (both on `main`), plus port of `HasWeakPartialDeriv.mul_smooth` from `DeGiorgi/SobolevSpace/WeakDerivatives.lean`.
- **Results:**
  1. `HasWeakPartialDeriv.unique` (Evans §5.2.1 Lemma, p. 257): Uniqueness of weak partial derivatives a.e. on open $\Omega \subseteq \mathbb{R}^d$.
  2. `mem_weakGradientGraph_iff` (Brezis Ch. 9 Def., p. 263; Evans §5.2.2 Def., p. 258): Equivalence between membership in `weakGradientGraph d p Ω` ($1 \le p \le \infty$) and coordinate `HasWeakPartialDeriv`.
  3. `weakGradientGraph_closed` / `instCompleteSpaceW1p` (Brezis Prop. 9.1, p. 265; Evans §5.2.3 Thm 2, p. 262): Closedness of the weak-gradient graph and completeness of `W1p d p Ω` for all $1 \le p \le \infty$.
  4. `reflexive_w1p` (Brezis Prop. 9.1, p. 265): Reflexivity of `W1p d p Ω` for $1 < p < \infty$.
  5. `separableSpace_w1p` (Brezis Prop. 9.1, p. 265): Separability of `W1p d p Ω` for $1 \le p < \infty$.
  6. `HasWeakPartialDeriv.mul_smooth` (Brezis Remark 4, p. 264; Evans §5.2.2 Thm 1(iv), p. 261): Leibniz product rule for weak partial derivatives multiplied by $\eta \in C^1(\mathbb{R}^d)$.

### Group 2: `SOBOLEV-W1P0-ZERO-EXTENSION-AND-POINCARE` (5 results — compiled in Section 3.2)
- **Target file:** `lean/AnalysisBase/Sobolev/EuclideanZeroTrace.lean`
- **Chapter:** `AnalysisBase/Sobolev`
- **Dependencies:** Group 1, `AnalysisBase.Sobolev.SobolevInequalitiesC1` (`work/C1-SOBOLEV-INEQUALITIES`), `AnalysisBase.Lp.Duality` (`main`), and port of `sobolev_of_approx` from `DeGiorgi/WholeSpaceSobolev.lean`.
- **Results:**
  1. `w1p0_le_w1p` (Brezis §9.4, p. 287; Evans §5.2.2, p. 259): Inclusion $W_0^{1,p}(\Omega) \le W^{1,p}(\Omega)$ on any open $\Omega \subseteq \mathbb{R}^d$ ($1 \le p \le \infty$).
  2. `exists_extendByZero_isometry` (Brezis Thm 9.17, p. 288): Isometric zero-extension operator $E_0 : W_0^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ on any open $\Omega \subseteq \mathbb{R}^d$ ($1 \le p \le \infty$), together with forward global integration by parts (Brezis Prop. 9.18 forward direction).
  3. `poincare_w1p0` (Brezis Cor. 9.19, p. 290; Evans §5.6.1 Thm 3, p. 279): Poincaré inequality $\|u\|_{L^p(\Omega)} \le (2\,\operatorname{diam}(\Omega) + 1)\|\partial_i u\|_{L^p(\Omega)}$ on $W_0^{1,p}(\Omega)$ for bounded open $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1, 1 \le p < \infty$).
  4. `gagliardo_nirenberg_sobolev_w1p0` (Brezis Thm 9.9 & Cor. 9.11, pp. 278–281; Evans §5.6.1 Thms 1 & 3, pp. 277–279): Gagliardo–Nirenberg–Sobolev inequality $\|u\|_{L^{p^*}(\Omega)} \le C \sum_{i=1}^d \|\partial_i u\|_{L^p(\Omega)}$ on $W_0^{1,p}(\Omega)$ ($1 \le p < d$), plus $L^q(\Omega)$ interpolation for $p \le q \le p^*$ (Brezis Cor. 9.10).
  5. `dual_representation_w1p0` (Brezis Prop. 9.20, p. 291; Evans §5.9.1 Thm 1, p. 299): Representation of every $L \in (W_0^{1,p}(\Omega))^*$ ($1 \le p < \infty$) by $(f_0, f_1, \dots, f_d) \in L^{p'}(\Omega)^{1+d}$.

### Group 3: `SOBOLEV-MOLLIFICATION-AND-CHAIN-RULE` (6 results)
- **Target files:** `lean/AnalysisBase/Sobolev/EuclideanDensity.lean` and `lean/AnalysisBase/Sobolev/EuclideanLattice.lean`
- **Chapter:** `AnalysisBase/Sobolev`
- **Dependencies:** Group 1, Group 2, adaptation of `lean/AnalysisBase/Sobolev/TorusLattice.lean`, and port of `DeGiorgi/SobolevSpace/Approximation.lean` + `EllipticPdes/Embedding/ChainRule.lean`.
- **Results:**
  1. `friedrichs_local_smooth_approx` (Brezis Thm 9.2, p. 266; Evans §5.3.1 Thm 1, p. 264): For $u \in W^{1,p}(\Omega)$ ($1 \le p < \infty$), mollification yields $u_n \in C_c^\infty(\mathbb{R}^d)$ with $u_n|_\Omega \to u$ in $L^p(\Omega)$ and $\nabla u_n|_\omega \to \nabla u|_\omega$ in $L^p(\omega)$ for every $\omega \Subset \Omega$.
  2. `meyers_serrin_interior_density` (Evans §5.3.2 Thm 2, p. 264): Density of $C^\infty(\Omega) \cap W^{1,p}(\Omega)$ in $W^{1,p}(\Omega)$ on any open set $\Omega \subseteq \mathbb{R}^d$ ($1 \le p < \infty$).
  3. `mem_w1p0_of_hasCompactSupport_and_w1p0_univ_eq_w1p` (Brezis Cor. 9.8 on $\mathbb{R}^d$ & Thm 9.17(i), pp. 276, 288): Every $u \in W^{1,p}(\Omega)$ ($1 \le p < \infty$) with compact support in $\Omega$ lies in $W_0^{1,p}(\Omega)$, and $W_0^{1,p}(\mathbb{R}^d) = W^{1,p}(\mathbb{R}^d)$ (establishing GNS `Thm 9.9` and interpolated embeddings `Cor 9.10` on all of $W^{1,p}(\mathbb{R}^d)$).
  4. `w1p_mul_memLp_top` (Brezis Prop. 9.4, p. 269): Product rule for $u, v \in W^{1,p}(\Omega) \cap L^\infty(\Omega)$ ($1 \le p \le \infty$): $uv \in W^{1,p}(\Omega) \cap L^\infty(\Omega)$ with $\partial_i(uv) = v\,\partial_i u + u\,\partial_i v$.
  5. `w1p_comp_c1_lipschitz` (Brezis Prop. 9.5, p. 270; Evans §5.10 Problem 17, p. 308): Chain rule $G \circ u \in W^{1,p}(\Omega)$ with $\partial_i(G \circ u) = (G' \circ u)\,\partial_i u$ for $G \in C^1(\mathbb{R})$ with $G' \in L^\infty(\mathbb{R})$ ($G(0) = 0$ if $\mu(\Omega) = \infty$), for all $1 \le p \le \infty$.
  6. `w1p_posPart_negPart_abs_and_level_set_zero` (Brezis Prop. 9.5 Remarks 8–9, p. 270; Evans §5.10 Problem 18, p. 308): Stampacchia truncations $u^+, u^-, |u|, \max(u_1, u_2), \min(u_1, u_2) \in W^{1,p}(\Omega)$ ($1 \le p \le \infty$) with $\partial_i(u^+) = \mathbf{1}_{\{u > 0\}}\,\partial_i u$ and $\partial_i u = 0$ a.e. on $\{x \in \Omega : u(x) = c\}$ (discharging `gap:max-sobolev` for `GomesRicciardi2026` and negative-part truncation on $(0,T)\times\mathbb{T}^d$ for `GomesUcer2026`).

### Group 4: `SOBOLEV-DIFFERENCE-QUOTIENTS-AND-CHANGE-OF-VARIABLES` (4 results)
- **Target file:** `lean/AnalysisBase/Sobolev/DifferenceQuotient.lean`
- **Chapter:** `AnalysisBase/Sobolev`
- **Dependencies:** Group 1, Group 3, `AnalysisBase.Sobolev.SobolevLines` (`work/SOBOLEV-LINES`), `AnalysisBase.Lp.Reflexive` & `AnalysisBase.Lp.Duality` (`main`).
- **Results:**
  1. `difference_quotient_bound_of_w1p` (Brezis Prop. 9.3 forward direction, p. 267; Evans §5.8.2 Thm 3(i), p. 292): For all $1 \le p \le \infty$, $u \in W^{1,p}(\Omega)$, and $\omega \Subset \Omega$ with $\|h\| < \operatorname{dist}(\omega, \Omega^c)$, $\|\tau_h u - u\|_{L^p(\omega)} \le \|h\| \|\nabla u\|_{L^p(\Omega)}$.
  2. `w1p_iff_dual_bound_and_difference_quotient` (Brezis Prop. 9.3, p. 267; Evans §5.8.2 Thm 3(ii), p. 292): For $1 < p \le \infty$, $u \in L^p(\Omega)$ belongs to $W^{1,p}(\Omega)$ iff $\sup_{\varphi \in C_c^\infty(\Omega), \|\varphi\|_{L^{p'}} \le 1} \left|\int_\Omega u\,\partial_i\varphi\right| < \infty$ for each $i$, iff $\sup_{\omega \Subset \Omega, 0 < \|h\| < \operatorname{dist}(\omega, \Omega^c)} \|\tau_h u - u\|_{L^p(\omega)} / \|h\| < \infty$.
  3. `sobolev_1d_interval_ac_characterization` (Brezis Thm 8.2, p. 204): Specialization and restriction of `sobolev_one_variable_absolutelyContinuous` (`SobolevLines.lean`) to any bounded or unbounded open interval $I = (a, b) \subseteq \mathbb{R}$.
  4. `w1p_comp_c1_diffeomorphism` (Brezis Prop. 9.6, p. 270; Evans §5.2.3 Thm 3, p. 263): Bi-Lipschitz $C^1$-diffeomorphism pullback $u \circ H \in W^{1,p}(\Omega')$ with chain-rule formula $\partial_j(u \circ H) = \sum_{i=1}^d ((\partial_i u) \circ H)\,\partial_j H_i$.

### Group 5: `SOBOLEV-MORREY-AND-CRITICAL-EMBEDDINGS` (5 results)
- **Target file:** `lean/AnalysisBase/Sobolev/Morrey.lean`
- **Chapter:** `AnalysisBase/Sobolev`
- **Dependencies:** Group 2, Group 3, and port of `EllipticPdes/Embedding/RayIntegral.lean` + `Morrey.lean`.
- **Results:**
  1. `morrey_c1_compactSupport` (Evans §5.6.2 Thm 4 Step 1–2, p. 280): Ray-integral bound and Morrey's inequality $\|u\|_{L^\infty(\mathbb{R}^d)} + [u]_{C^{0, 1-d/p}(\mathbb{R}^d)} \le C\|u\|_{W^{1,p}(\mathbb{R}^d)}$ for $u \in C_c^1(\mathbb{R}^d)$, $p > d$.
  2. `morrey_embedding_w1p_univ_and_w1p0` (Brezis Thm 9.12, p. 282; Evans §5.6.2 Thm 4, p. 280): For $p > d$, every $u \in W^{1,p}(\mathbb{R}^d)$ (and every $u \in W_0^{1,p}(\Omega)$) has a continuous representative $\bar{u} \in C^{0, 1-d/p}(\mathbb{R}^d)$ satisfying $\|\bar{u}\|_{L^\infty} + [\bar{u}]_{C^{0, 1-d/p}} \le C\|u\|_{W^{1,p}}$.
  3. `sobolev_critical_embedding_p_eq_d` (Brezis Cor. 9.11, p. 281): For $p = d \ge 1$, $W^{1,d}(\mathbb{R}^d) \hookrightarrow L^q(\mathbb{R}^d)$ and $W_0^{1,d}(\Omega) \hookrightarrow L^q(\Omega)$ for every $d \le q < \infty$.
  4. `sobolev_and_morrey_of_extension_domain` (Brezis Cors. 9.13 & 9.14, p. 284; Evans §5.6.3 Thm 5, p. 282): Transfer of GNS ($1 \le p < d$), critical ($p = d$), and Morrey ($p > d$) embeddings to $W^{1,p}(\Omega)$ on any domain $\Omega$ admitting a bounded linear extension $E : W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$.
  5. `torus_sobolev_and_morrey_embeddings` (`GPSM2015` Prop. 5.2 / Thm 6.1 & Lemma 12.1; `GPSM2016` Prop. 3.3): Transfer of GNS ($1 \le p < d$), critical ($p = d$), and Morrey ($p > d$) embeddings to `AnalysisBase.Sobolev.Torus.W1p d p` via cutoff of the periodic lift on $B(0, 2)$.

### Group 6: `SOBOLEV-RELLICH-KONDRACHOV-AND-HIGHER-ORDER` (4 results)
- **Target files:** `lean/AnalysisBase/Sobolev/Rellich.lean` and `lean/AnalysisBase/Sobolev/HigherOrder.lean`
- **Chapter:** `AnalysisBase/Sobolev`
- **Dependencies:** Group 2, Group 4, Group 5, `AnalysisBase.Lp.KolmogorovRiesz` (`main`), `AnalysisBase.Lp.Lyapunov` (`main`), and port of `EllipticPdes/Sobolev/Wkp.lean` & `EllipticPdes/Embedding/RellichLq.lean`.
- **Results:**
  1. `rellich_kondrachov_w1p0` (Brezis Thm 9.16 for $W_0^{1,p}$, p. 286; Evans §5.7 Thm 1): On any bounded open $\Omega \subseteq \mathbb{R}^d$, the embedding $W_0^{1,p}(\Omega) \hookrightarrow L^q(\Omega)$ is compact for $1 \le q < p^*$ ($1 \le p < d$) and for all $1 \le q < \infty$ ($p \ge d$). (Directly discharges `u:localized-compactness` for interior cutoffs $\xi u_n \in W_0^{1,r}(\Omega)$ in `GomesRicciardi2026`!)
  2. `rellich_kondrachov_of_extension_domain_and_torus` (Brezis Thm 9.16, p. 286): Compact embedding $W^{1,p}(\Omega) \Subset L^q(\Omega)$ on any bounded extension domain $\Omega \subseteq \mathbb{R}^d$ and on `Torus.W1p d p`.
  3. `wkp_complete_reflexive_separable` (Brezis §9.6 Remarks 21–24, p. 292; Evans §5.2.3 Thm 2, p. 262): Higher-order Sobolev space $W^{k,p}(\Omega)$ (and periodic cylinder counterpart $H^m((0,T)\times\mathbb{T}^d)$ for `FerreiraGomesTada2021`) as a closed submodule of multi-index $L^p$ classes (ported from `EllipticPdes/Sobolev/Wkp.lean`, 193 lines).
  4. `higher_order_sobolev_morrey_and_rellich` (Brezis Cor. 9.15, p. 285; Evans §5.6.3 Thm 6, p. 284; `FerreiraGomesTada2021` `eq:MorreyET` & `ACC`): Iterated Sobolev/Morrey embeddings and Rellich–Kondrachov compactness for $W^{k,p}(\Omega)$ and $H^m((0,T)\times\mathbb{T}^d)$.

---

## 5. Source Imprecisions and Subtle Points (Stated Neutrally for the Owner)

1. **Test-Function Smoothness Class ($C_c^\infty(\Omega)$ vs. $C_c^1(\Omega)$) in the Definition of Weak Derivative:**
   - Brezis (Chapter 9 Definition, p. 263) and Evans (§5.2.1 Definition, p. 257) define weak partial derivatives by testing against $\varphi \in C_c^\infty(\Omega)$, whereas Brezis Chapter 8 (p. 202) and several proofs in Brezis Chapter 9 (e.g., Proposition 9.5, Proposition 9.6, Proposition 9.18) test against $\varphi \in C_c^1(\Omega)$.
   - By mollification, testing against $C_c^\infty(\Omega)$ and testing against $C_c^1(\Omega)$ are equivalent for locally integrable functions on open $\Omega$. In Section 3.2 we define `IsTestFunctionOn Ω φ` with `ContDiff ℝ (⊤ : ℕ∞) φ` (matching Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), and we include a helper lemma in Group 3 showing that `HasWeakPartialDeriv Ω i u g` holds for all $\varphi \in C_c^1(\Omega)$ whenever it holds for all $\varphi \in C_c^\infty(\Omega)$.
2. **Local Integrability Hypothesis in `HasWeakPartialDeriv` to Prevent Vacuous Integrals:**
   - Textbooks write $\int_\Omega u\,\partial_i\varphi = -\int_\Omega g\,\varphi$ after assuming $u, g \in L^p(\Omega)$ or $L^1_{\mathrm{loc}}(\Omega)$ in surrounding prose. In Lean 4, Bochner integrals of non-integrable functions evaluate to `0`. Building `LocallyIntegrableOn u Ω volume` and `LocallyIntegrableOn g Ω volume` into the `HasWeakPartialDeriv` structure ensures that every test integral is non-vacuous.
3. **Failure of the Difference-Quotient Converse (Brezis Proposition 9.3 / Evans §5.8.2 Theorem 3) at $p = 1$:**
   - Brezis Proposition 9.3 (p. 267) and Remark 6 (p. 268) correctly restrict the equivalence between $u \in W^{1,p}(\Omega)$ and bounded difference quotients $\|\tau_h u - u\|_{L^p(\omega)} \le C|h|$ to $1 < p \le \infty$; at $p = 1$, bounded difference quotients characterize $BV(\Omega)$ (`docs/BV_PLAN.md`), not $W^{1,1}(\Omega)$ (the Heaviside step function satisfies $\|\tau_h H - H\|_{L^1} = |h|$). However, the **forward** inequality $\|\tau_h u - u\|_{L^p(\omega)} \le |h|\|\nabla u\|_{L^p(\Omega)}$ holds for all $1 \le p \le \infty$, and Group 4 states the forward bound for $1 \le p \le \infty$ so that $W_0^{1,1}(\Omega) \Subset L^q(\Omega)$ Rellich–Kondrachov compactness works at $p = 1$ as well.
4. **Condition $G(0) = 0$ in the Chain Rule (Brezis Proposition 9.5, p. 270) when $\mu(\Omega) = \infty$ vs. $\mu(\Omega) < \infty$:**
   - Brezis Proposition 9.5 assumes $G(0) = 0$ so that $|G(u)| \le \|G'\|_{L^\infty}|u| \in L^p(\Omega)$ even when $\Omega$ has infinite measure. When $\mu(\Omega) < \infty$ (as on bounded domains in `GomesRicciardi2026` or on $\mathbb{T}^d$ and $(0,T)\times\mathbb{T}^d$), $G(0) = 0$ is unnecessary because constants lie in $L^p(\Omega)$. Group 3 provides both the general $\Omega$ version with $G(0) = 0$ and the finite-measure version `[IsFiniteMeasure (volume.restrict Ω)]` without $G(0) = 0$ (matching `TorusLattice.composition_c1_lipschitz`).
5. **Domain Hypotheses in Rellich–Kondrachov (Brezis Theorem 9.16, p. 286) and $GomesRicciardi2026$:**
   - Brezis Theorem 9.16 states $W_0^{1,p}(\Omega) \Subset L^q(\Omega)$ for any bounded open $\Omega$, and $W^{1,p}(\Omega) \Subset L^q(\Omega)$ for bounded $C^1$ domains $\Omega$. In `GomesRicciardi2026` (`thm:mainalt`, line 2410), the alternative domain $\Omega = \prod_{i=1}^N (a_i, b_i)$ is an open box (Lipschitz, piecewise-$C^1$ with corners, not globally $C^1$). Note that `GomesRicciardi2026` (`uniq_var3`, lines 2245–2260) applies Rellich–Kondrachov/Aubin–Lions after multiplying by an interior cutoff $\xi \in C_c^\infty(\Omega)$ (so $\xi u_n \in W_0^{1,r}(\Omega)$, which needs no boundary regularity at all!), and for full-domain $W^{1,p}(\Omega)$ compactness on boxes/Lipschitz domains, formulating Theorem 9.16 for any bounded extension domain covers smooth domains, Lipschitz domains, and open boxes uniformly.
