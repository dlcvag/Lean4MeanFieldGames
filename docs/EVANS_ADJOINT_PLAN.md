# Evans (2010) nonlinear adjoint method: inventory and statement plan

Prepared 5 November 2026 for delegated task `EVANS-ADJOINT-PLAN`. **Planning only:** nothing below
is a proved project result, an approved definition, or an approved challenge. All proposed Lean 4
statements in Section 3 were compiled with `sorry` against the pinned Mathlib (`v4.35.0`) in a
scratch file outside the repository.

## Scope and verified inputs

| Input | Path / Version / SHA-256 |
|---|---|
| Clone base | Git `b4dc279` on branch `work/EVANS-ADJOINT-PLAN` |
| Lean / Mathlib | `leanprover/lean4:v4.35.0` / `.lake/packages/mathlib` (`56a005855ea17e0b0958f73ec801ae140b0a1679`) |
| Evans (2010) (`E3`) | `literature/papers/Evans2010Adjoint/Evans2010Adjoint.pdf`, SHA-256 `bc2f4f67bf5b661ffeab372f3ec3224aec393fce3fd25e95d639b9871fc7e6c8` |
| Reading note | `vault/_literature/papers/Evans-Nonlinear-Adjoint-2010.md` |
| GPS superquadratic (2016) | `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`, SHA-256 `dd8246bc29be705a4fa86c6d921902267ef0983b18a3971b688baed6fd9f8384` |
| GPS subquadratic (2015) | `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`, SHA-256 `e81704d8b5b67ff48e5ca5f73ca010fa90f0a06fa63b3668e6dc25b142fa7593` |
| Companion inventory | [`paper_registry/inventory/Evans2010Adjoint.csv`](../paper_registry/inventory/Evans2010Adjoint.csv) (23 numbered results) |

The companion CSV lists all 23 numbered results (22 theorems and 1 lemma) of L. C. Evans,
*Adjoint and Compensated Compactness Methods for Hamilton–Jacobi PDE*, Arch. Rational Mech. Anal.
197 (2010), 1053–1088, with columns `label,section,kind,book_page,name,status,where,reusable,chapter,used_by,confidence`.
Of the 23 numbered results, **2 are `reusable = yes`** (measure disintegrations in `Transport`,
already partly in Mathlib), **7 are `reusable = adapt`** (parabolic/Hamilton–Jacobi/Fokker–Planck
adjoint identities and weighted derivative estimates that adapt to the periodic, spatially
dependent, forced setting), and **14 are `reusable = no`** (whole-space vanishing-viscosity
kinetic phase-space and shock-discontinuity results specific to Evans's paper).

---

## 1. Summary of Evans's chain and what the GPS superquadratic paper uses

### 1.1 Internal dependency chain of Evans (2010)

Evans studies the forward-in-time viscous Hamilton–Jacobi initial-value problem on
$\mathbb{R}^n \times (0, \infty)$ with constant viscosity $\varepsilon > 0$, smooth spatially
homogeneous unforced Hamiltonian $H : \mathbb{R}^n \to \mathbb{R}$, and smooth compactly supported
initial data $g : \mathbb{R}^n \to \mathbb{R}$:
$$
\begin{cases}
u^\varepsilon_t + H(Du^\varepsilon) = \varepsilon \Delta u^\varepsilon & \text{in } \mathbb{R}^n \times (0, \infty), \\
u^\varepsilon = g & \text{on } \mathbb{R}^n \times \{t = 0\}.
\end{cases} \tag{1.1}
$$
To analyze $u^\varepsilon$ at a target time $t_1 > 0$, Evans introduces the backward-in-time
terminal-value adjoint Fokker–Planck equation on $\mathbb{R}^n \times [0, t_1)$ for a terminal
Radon probability measure $\alpha$ on $\mathbb{R}^n$:
$$
\begin{cases}
-\sigma^\varepsilon_t - \operatorname{div}\bigl(\sigma^\varepsilon DH(Du^\varepsilon)\bigr) = \varepsilon \Delta \sigma^\varepsilon & \text{in } \mathbb{R}^n \times [0, t_1), \\
\sigma^\varepsilon = \alpha & \text{on } \mathbb{R}^n \times \{t = t_1\}.
\end{cases} \tag{1.2}
$$

The paper's chain proceeds in six stages:

1. **Elementary bounds, positivity, and mass conservation (Section 1.2, eq. (1.3), p. 1054):**
   Uniform bounds $\sup_{\mathbb{R}^n \times [0, t_1]} (|u^\varepsilon| + |Du^\varepsilon| + |u^\varepsilon_t|) \le C$
   and, for the adjoint solution $\sigma^\varepsilon$, nonnegativity $\sigma^\varepsilon \ge 0$
   (the paper's sole appeal to the maximum principle) and conservation of unit mass
   $\int_{\mathbb{R}^n} \sigma^\varepsilon(x, t) \, dx = 1$ for $0 \le t < t_1$.
2. **Adjoint-weighted second-derivative estimate and $O(\sqrt{\varepsilon})$ convergence rate (Section 2, pp. 1055–1056):**
   - **Theorem 2.1:** Applying the linearized operator $\partial_t + DH(Du^\varepsilon) \cdot D - \varepsilon \Delta$
     to $w^\varepsilon = \frac{1}{2}(|Du^\varepsilon|^2 + |u^\varepsilon_t|^2)$ gives Bochner's identity
     $w^\varepsilon_t + DH(Du^\varepsilon) \cdot Dw^\varepsilon - \varepsilon \Delta w^\varepsilon = -\varepsilon (|D^2 u^\varepsilon|^2 + |Du^\varepsilon_t|^2)$.
     Multiplying by $\sigma^\varepsilon$, integrating by parts against (1.2), and using (1.3) yields
     $\varepsilon \int_0^{t_1} \int_{\mathbb{R}^n} (|D^2 u^\varepsilon|^2 + |Du^\varepsilon_t|^2) \sigma^\varepsilon \, dx \, dt \le C$.
   - **Theorem 2.2:** Differentiating (1.1) with respect to $\varepsilon$ gives
     $u^\varepsilon_{\varepsilon t} + DH(Du^\varepsilon) \cdot Du^\varepsilon_\varepsilon - \varepsilon \Delta u^\varepsilon_\varepsilon = \Delta u^\varepsilon$
     with $u^\varepsilon_\varepsilon(\cdot, 0) = 0$. Pairing with $\sigma^\varepsilon$ for
     $\alpha = \delta_{x_1}$ represents $u^\varepsilon_\varepsilon(x_1, t_1) = \int_0^{t_1} \int_{\mathbb{R}^n} \Delta u^\varepsilon \sigma^\varepsilon \, dx \, dt$;
     Cauchy–Schwarz with Theorem 2.1 and (1.3) gives $|\partial u^\varepsilon / \partial \varepsilon| \le C (t_1/\varepsilon)^{1/2}$
     and hence $\sup |u^\varepsilon - u| \le C (t_1 \varepsilon)^{1/2}$.
3. **Phase-space kinetic measures, disintegrations, and gradient representation (Section 3, pp. 1056–1066):**
   - **Theorem 3.1:** Approximating $\delta_{(x_1, t_1)}$ by space-time cylinder averages $\sigma^\varepsilon_r$,
     weak-* compactness extracts phase-space Radon measures $\mu_{r_j}$ and $\mu = \mu_{x_1}$ on
     $\mathbb{R}^n \times [0, t_1] \times \mathbb{R}^{n+1}$ encoding subsequential limits of
     $(x, t, \nabla u^\varepsilon)$ weighted by $\sigma^\varepsilon_r$.
   - **Lemma 3.2 & Theorem 3.3:** The physical-space projection $\sigma = \operatorname{proj}_{x,t} \mu$
     disintegrates in time as $d\sigma = d\gamma_t \, dt$ (**Lemma 3.2**), and uniform $(C^2)^*$
     time-Lipschitz bounds (3.12) on $\sigma^\varepsilon_r$ imply weak continuity of $t \mapsto \gamma_t$
     and pointwise-in-time weak convergence $\sigma^\varepsilon_r(\cdot, t) \rightharpoonup \gamma_{r,t} \rightharpoonup \gamma_t$ (**Theorem 3.3**).
   - **Theorem 3.4 & Theorem 3.5:** Disintegrating $\mu$ over $\sigma$ yields Young probability
     measures $\nu_{x,t}$ on $\mathbb{R}^{n+1}$ (**Theorem 3.4**) supported on the characteristic
     hypersurface $\Sigma = \{p_{n+1} + H(p) = 0\}$, with $\operatorname{spt} \sigma$ contained in
     the backward cone $|x - x_1| \le M(t_1 - t)$ and $\gamma_t \rightharpoonup \delta_{x_1}$ as
     $t \to t_1^-$ (**Theorem 3.5**).
   - **Theorem 3.6 & Theorem 3.7:** Applying the chain rule and Theorem 2.1 to $\Phi(x, t, \nabla u^\varepsilon)$
     against $\sigma^\varepsilon_r$ produces the kinetic transport equation
     $\mu_t + DH(p) \cdot D_x \mu = -(m^{kl})_{p_k p_l}$ with nonnegative symmetric dissipation
     matrix $M = ((m^{kl}))$ (**Theorem 3.6**) and the projected continuity equation
     $\sigma_t + \operatorname{div}(\sigma \overline{DH}) = 0$ (**Theorem 3.7**).
   - **Theorem 3.8 & Theorem 3.9:** Monotonicity of convex test functionals along $\mu$ yields a
     terminal limit measure $\nu^- = \nu^-_{x_1,t_1}$ as $t \to t_1^-$ (**Theorem 3.8**).
     Differentiating (1.1) in $x_k$ and $t$ and pairing with $\sigma^\varepsilon_{s,r}$ gives the
     viscous gradient representation identities (3.30)–(3.31), which pass to the limit at a
     differentiability/Lebesgue point of $\nabla u$ to represent $\nabla u(x_1, t_1) = \int q \, d\nu^-$ (**Theorem 3.9**).
4. **Special cases: shock-free, uniformly convex $H$, and 1-homogeneous $H$ (Section 4, pp. 1066–1070):**
   - **Theorem 4.1:** If $\gamma_0 = \delta_{x_0}$, then $M \equiv 0$ and $\sigma$ is supported on
     the straight characteristic line segment $x_0 + t DH(Dg(x_0))$.
   - **Theorem 4.2:** If $D^2 H \ge \theta I$, differentiating (1.1) twice in direction $\xi$ and
     testing against $t^2 \sigma^\varepsilon$ (or $\sigma^\varepsilon$ for $C^2$ initial data)
     yields the semiconcavity bounds $u^\varepsilon_{\xi\xi} \le C/t$ (4.5) and $u^\varepsilon_{\xi\xi} \le C$ (4.6).
   - **Theorem 4.3:** If $D^2 H \ge \theta I$ and $\alpha$ has a smooth density, testing the equation
     for $\Delta u^\varepsilon$ (and $u^\varepsilon_{tt}$) against $\sigma^\varepsilon$ extracts the
     **$\varepsilon$-independent** weighted $H^2$ bound $\int_0^{t_1} \int_{\mathbb{R}^n} (|D^2 u^\varepsilon|^2 + |Du^\varepsilon_t|^2) \sigma^\varepsilon \, dx \, dt \le C$,
     implying $M \equiv 0$.
   - **Theorem 4.4:** If $H$ is 1-homogeneous ($DH(p) \cdot p = H(p)$), then $u^\varepsilon_t + DH(Du^\varepsilon) \cdot Du^\varepsilon = \varepsilon \Delta u^\varepsilon$,
     so $\Psi(u^\varepsilon)$ tested against $\sigma^\varepsilon_r$ shows $\operatorname{spt} \sigma \subseteq \{u = u(x_1, t_1)\}$.
5. **Compensated compactness and shock contact discontinuities (Sections 5–6, pp. 1070–1085):**
   - **Theorems 5.1–5.5** derive div-curl identities for $\Phi(\nabla u^\varepsilon) \sigma^\varepsilon_r$,
     tangent-plane constraints on $\operatorname{spt} \nu^-$ and $\operatorname{spt} \nu_{x,t}$, and
     almost-everywhere convergence $\nabla u^\varepsilon \to \nabla u$ when $\Lambda = \Sigma$.
   - **Theorems 6.1–6.2** compute the cubic-in-shock-strength dissipation rate across 1D and
     multidimensional contact discontinuities.
6. **Scalar conservation laws (Section 7, pp. 1086–1087):**
   - **Theorem 7.1** sketches the analogous weighted gradient bound $\varepsilon \iint |Du^\varepsilon|^2 \sigma^\varepsilon \le C$
     and kinetic equation $\mu_t + F'_i(z) \mu_{x_i} = -m_{zz}$ for $u^\varepsilon_t + (F_i(u^\varepsilon))_{x_i} = \varepsilon \Delta u^\varepsilon$.

### 1.2 What the GPS superquadratic paper (`super-April2015.tex`) uses, with line references

`GomesPimentelSanchezMorgado2016/super-April2015.tex` cites Evans (2010) as `\cite{E3}` in four
places: line 195 (abstract), line 258 (introduction), lines 474–475 (proof outline before Theorem
`uReg1c`), and lines 1019–1023 (opening of Section 11, `\section{Regularity by the adjoint method}\label{ram}`).
Note that in GPS, the time orientation is reversed relative to Evans (1.1)–(1.2), and the viscosity
is fixed at $1$ (the parameter $\varepsilon$ in GPS regularizes the nonlocal coupling
$g_\varepsilon(m^\varepsilon) = \eta_\varepsilon * g(\eta_\varepsilon * m^\varepsilon)$ on line 397,
not the diffusion coefficient):
- The Hamilton–Jacobi equation is a **backward** terminal-value problem on $\mathbb{T}^d \times [0, T]$:
  $-u_t + H(x, Du) = \Delta u + g_\varepsilon(m)$, $u(x, T) = u_T(x)$ (lines 218–230, 391–396).
- The adjoint equation (`ADJ2`, lines 1044–1050) is therefore a **forward** initial-value problem on
  $\mathbb{T}^d \times (\tau, T)$ starting at $t = \tau$:
  $$
  \rho_t - \Delta \rho - \operatorname{div}(D_p H(x, Du) \rho) = 0, \qquad \rho(\cdot, \tau) = \delta_{x_0}. \tag{ADJ2}
  $$

Rather than importing a black-box theorem statement from Evans (2010), Section 11 of
`super-April2015.tex` (lines 1019–1236) adapts **four specific mechanisms** from Evans (2010) and
combines them with the fractional-power adjoint estimate of Gomes–Sánchez-Morgado (`\cite{GM}`):

| GPS result / step (`super-April2015.tex`) | Lines | Corresponding item in Evans (2010) | How GPS uses / adapts it |
|---|---|---|---|
| Positivity $\rho \ge 0$ and unit mass $\int_{\mathbb{T}^d} \rho(x, t) \, dx = 1$ of the adjoint density | 1063–1085, 1109–1110, 1155, 1203 | Section 1.2, eq. (1.3) (p. 1054) | Used on $\mathbb{T}^d$ to bound $\int_{\mathbb{T}^d} \rho^\nu \le 1$ ($0 < \nu < 1$), $\lvert\int_{\mathbb{T}^d} u(x, T)\rho(x, T)\rvert \le \|u(\cdot, T)\|_{L^\infty}$, and $\|\rho(\cdot, t)\|_{L^1} = 1$ in the Step 4 interpolation. |
| **Step 1:** Representation formula `(7A2)` for $u(x_0, \tau)$ and **Corollaries `cram11`, `cram12`** bounding $\int_\tau^T \int_{\mathbb{T}^d} H(x, Du) \rho \, dx \, dt \le C + C \|u^\varepsilon\|_{L^\infty}$ | 1042–1085 | Proof of **Theorem 4.4**, eq. (4.12) (p. 1070), plus core bilinear adjoint duality | Pairs $u$ with $\rho$ solving `(ADJ2)` to obtain $u(x_0, \tau) = \int_\tau^T \int_{\mathbb{T}^d} (D_p H \cdot Du - H + g_\varepsilon(m)) \rho + \int_{\mathbb{T}^d} u(x, T) \rho(x, T)$, then applies Assumption A3 (`aele`, line 320: $D_p H \cdot p - H \ge c H - C$) and $g_\varepsilon(m) \ge 0$. (Compare also Proposition `plb`, lines 535–555, for general drift $b$.) |
| **Step 2: Proposition `pram1`** bounding $\int_\tau^T \int_{\mathbb{T}^d} \lvert D(\rho^{\nu/2})\rvert^2 \, dx \, dt \le C + C \|Du^\varepsilon\|_{L^\infty}^\mu (1 + \|u^\varepsilon\|_{L^\infty})$ for $0 < \nu < 1$ | 1087–1141 | Enriches Evans's adjoint framework via `\cite{GM}` (line 1089) | Multiplies `(ADJ2)` by $\nu \rho^{\nu-1}$ (line 1102, eq. `blabla1`), integrates by parts on $[\tau, T] \times \mathbb{T}^d$, absorbs $\int \lvert D(\rho^{\nu/2})\rvert^2$ via Young's inequality, and bounds $\iint \lvert D_p H\rvert^2 \rho^\nu$ using $\rho^\nu \le C_\delta + \delta \rho$, Assumption A8 (`adph`, line 354: $\lvert D_p H\rvert^2 \le C \lvert p\rvert^\mu H + C$), and Corollary `cram12`. |
| **Step 3:** Directional-derivative adjoint representation for $u_\xi(x_0, \tau)$ | 1143–1166 | Proof of **Theorem 3.9**, Step 1, eq. (3.30) (p. 1065) | Differentiates the HJ equation in a unit direction $\xi \in \mathbb{R}^d$ and pairs with $\rho$ solving `(ADJ2)` to obtain $u_\xi(x_0, \tau) = \int_\tau^T \int_{\mathbb{T}^d} (-D_\xi H + (g_\varepsilon(m))_\xi) \rho + \int_{\mathbb{T}^d} u_\xi(x, T) \rho(x, T)$ (lines 1149–1152); bounds $\iint \lvert D_\xi H\rvert \rho$ via Assumption A5 (`strong`, line 330: $\lvert D_x H\rvert \le C H + C$) and Corollary `cram12`. |
| **Step 4:** Integration by parts of $\iint (g_\varepsilon(m))_\xi \rho = -\iint g_\varepsilon(m) \rho_\xi$ and Sobolev–Hölder closure of **Theorem `uReg1`** and **Theorem `uReg1c`** | 1168–1236 (and 477–487) | New in `\cite{GM}` / GPS (replaces Evans's $W^{1,\infty}$ initial-data bound) | Rewrites $\rho_\xi = \frac{2}{\nu} \rho^{1-\nu/2} D_\xi(\rho^{\nu/2})$, applies 3-factor Hölder ($\frac{1}{a} + \frac{1}{b} + \frac{1}{2} = 1$), $L^1$–$L^{2^*} $ interpolation of $\rho^{b(1-\nu/2)}$, periodic Sobolev $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ on $\rho^{\nu/2}$, and Proposition `pram1` for $\frac{d-1}{d} < \nu < 1$ when $p > d$. |
| **Proposition `elsoe1`** (second-order MFG estimate) | 570–580 (proved in `cpde_final.tex` lines 791–845) | Proof of **Theorem 4.3**, Step 1 (p. 1068), and **Theorem 2.1** (p. 1055) | Applies $\Delta$ to the HJ equation and tests against $m^\varepsilon$ (which solves the forward Fokker–Planck adjoint equation $m_t - \operatorname{div}(D_p H \, m) = \Delta m$), extracting $\iint \operatorname{tr}(D^2_{pp} H (D^2 u^\varepsilon)^2) m^\varepsilon + \iint g'(\eta_\varepsilon * m^\varepsilon) \lvert D(\eta_\varepsilon * m^\varepsilon)\rvert^2 \le C$. |

*(In the subquadratic paper `GomesPimentelSanchezMorgado2015/cpde_final.tex`, the same adjoint
toolkit is also used in Section 13, lines 1941–2045, for the linear heat adjoint `ADJ1` to prove
Theorem `teo1sec13`, and in Section 15, lines 2402–2580, for the Hopf–Cole drift-diffusion adjoint
`ADJw` to prove Proposition 15.1, Corollary `c8p`, Proposition `p8p3`, and Theorem `mLip`.)*

---

## 2. Adaptation to the periodic, spatially dependent, forced setting and existing coverage

### 2.1 What must change for each reusable/adaptable result

1. **Domain and boundary conditions ($\mathbb{R}^n \to \mathbb{T}^d$):**
   Evans integrates by parts on $\mathbb{R}^n$ assuming compact support of $g$ and rapid decay of
   $\sigma^\varepsilon$. On the torus $\mathbb{T}^d$, spatial boundary terms vanish identically by
   1-periodicity across the unit cell (`AnalysisBase.Domains.periodic_cell_integration_by_parts`
   and `AnalysisBase.Sobolev.CylinderGreen.spatial_green_c1`).
2. **Time direction and viscosity normalization:**
   Evans sets the HJ equation forward on $[0, t_1]$ with viscosity $\varepsilon > 0$ and the adjoint
   equation backward from $t_1$. MFG sets the HJ equation backward on $[\tau, T] \subseteq [0, T]$
   with terminal data at $T$ and the adjoint equation forward from $\tau$ with initial data at $\tau$
   and viscosity $\varepsilon = 1$. Keeping $\varepsilon \in \mathbb{R}$ as a parameter in the core
   algebraic/integral identities covers both $\varepsilon = 1$ (GPS) and $\varepsilon > 0$ (vanishing
   viscosity) simultaneously, while stating identities on an arbitrary interval $[\tau, T]$ ($\tau \le T$)
   handles sub-cylinders directly.
3. **Spatial dependence $H(x, p)$ and forcing $f(t, x)$:**
   - In **Theorem 4.4 / GPS Step 1 (`cram11`, `cram12`)**, $DH(p) \cdot p - H(p)$ (which vanishes
     for 1-homogeneous $H$) becomes the Legendre action $\hat{L}(x, p) = D_p H(x, p) \cdot p - H(x, p)$
     plus the forcing $f(t, x) = g_\varepsilon(m^\varepsilon)(t, x)$. Under coercivity
     $D_p H(x, p) \cdot p - H(x, p) \ge c H(x, p) - C_0$, the identity bounds the weighted integral
     $\int_\tau^T \int_{\mathbb{T}^d} (c H(x, Du) + f) \rho \, dx \, dt$.
   - In **Theorem 3.9 Step 1 (eq. (3.30)) / GPS Step 3**, differentiating $-u_t + H(x, Du) = \varepsilon \Delta u + f$
     with respect to $x_k$ adds two source terms absent in Evans: the explicit spatial derivative
     $-(\partial_{x_k} H)(x, Du)$ and the differentiated forcing $\partial_{x_k} f$. After pairing
     with $\rho$, $\int (\partial_{x_k} H) \rho$ is controlled by $|D_x H| \le C H + C$ and the
     Step 1 bound, while $\int (\partial_{x_k} f) \rho = -\int f \, \partial_{x_k} \rho$ is integrated
     by parts in space onto $\rho$.
   - In **Theorem 2.1** and **Theorem 4.3**, differentiating the forced, spatially dependent HJ
     equation adds cross terms involving $D_x H$, $D^2_{xx} H$, $D^2_{px} H \, D^2 u$, and $D_x f$
     (controlled in GPS Proposition `elsoe1` by Assumption A5 `strong` and Cauchy–Schwarz against
     $\operatorname{tr}(D^2_{pp} H (D^2 u)^2) m$).
4. **Smooth initial density $\rho(\tau, \cdot) = \rho_0$ vs. Dirac mass $\delta_{x_0}$:**
   As noted in `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` (line 133), every
   a priori bound in GPS Section 11 depends on the initial data $\rho(\tau, \cdot) = \rho_0$ **only**
   through $\rho_0 \ge 0$ and $\int_{\mathbb{T}^d} \rho_0(x) \, dx = 1$. Stating the adjoint
   identities and weighted bounds for any smooth positive periodic solution $\rho$ with
   $\int_{\mathbb{T}^d} \rho(\tau, x) \, dx = 1$ avoids distributional $\delta_{x_0}$ initial data
   in the core PDE estimates; pointwise evaluation at $x_0$ then follows by testing against the
   project's existing smooth periodic approximate identity `torusSmoothKernel d n`
   (`lean/AnalysisBase/Sobolev/TorusDensity.lean:290`).

### 2.2 What Mathlib (`v4.35.0`) and `lean/` already have

All declaration names below were verified in `.lake/packages/mathlib` and `lean/`:

| Ingredient | Status | Verified declaration names |
|---|---|---|
| Torus measure, fundamental cell, periodic lift, coordinate derivatives | **In `lean/`** | `AnalysisBase.Domains.torusMeasure`, `AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`, `AnalysisBase.Domains.euclideanCell`, `AnalysisBase.Domains.integral_lift`, `AnalysisBase.Domains.IsPeriodic.partialDeriv` (`lean/AnalysisBase/Domains/TorusModel.lean`) |
| Periodic spatial integration by parts ($C^\infty$ and $C^1$) | **In `lean/`** | `AnalysisBase.Domains.periodic_cell_integration_by_parts`, `AnalysisBase.Domains.integral_partialDeriv_eq_zero` (`TorusModel.lean:521,540`); `AnalysisBase.Sobolev.CylinderGreen.periodic_cell_integration_by_parts_c1`, `AnalysisBase.Sobolev.CylinderGreen.spatial_green_c1` (`CylinderGreen.lean:372,422`) |
| Space-time cylinder measure, Fubini, and temporal Green formulas | **In `lean/`** | `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`, `AnalysisBase.Sobolev.Cylinder.cylinder_fubini`, `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest` (`Cylinder.lean:30,54,64`); `AnalysisBase.Sobolev.CylinderGreen.green_deriv`, `AnalysisBase.Sobolev.CylinderGreen.green`, `AnalysisBase.Sobolev.CylinderGreen.green_holder`, `AnalysisBase.Sobolev.CylinderGreen.green_c1` (`CylinderGreen.lean:34,67,94,115`); `AnalysisBase.Sobolev.CylinderTraceTheorem.sobolev_time_green` (`CylinderTraceTheorem.lean:501`) |
| Smooth periodic approximate identity (for approximating $\delta_{x_0}$) | **In `lean/`** | `AnalysisBase.Sobolev.Torus.torusSmoothKernel`, `AnalysisBase.Sobolev.Torus.torusSmoothKernel_properties`, `AnalysisBase.Sobolev.Torus.torusSmoothAverage_tendsto` (`lean/AnalysisBase/Sobolev/TorusDensity.lean:290,300,321`) |
| $L^p$ Hölder and Lyapunov interpolation inequalities | **In `lean/` & Mathlib** | `AnalysisBase.Lp.eLpNorm_smul_le_mul_eLpNorm_on` (`lean/AnalysisBase/Lp/Holder.lean:25`), `AnalysisBase.Lp.eLpNorm_lyapunov` (`lean/AnalysisBase/Lp/Lyapunov.lean:29`); `MeasureTheory.MemLp.integrable_mul`, `ENNReal.lintegral_mul_le_Lp_mul_Lq` (Mathlib) |
| Real power (`rpow`) chain rule for $\rho^\nu$ and $\rho^{\nu/2}$ | **In Mathlib** | `Real.hasDerivAt_rpow_const`, `HasFDerivAt.rpow_const`, `ContDiffAt.rpow_const_of_ne` (`Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean`) |
| 1D FTC and integration by parts on $[\tau, T]$ | **In Mathlib** | `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `intervalIntegral.integral_of_le` (`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`, `IntegrationByParts.lean`) |
| Measure disintegration (Evans Lemma 3.2 & Theorem 3.4) | **In Mathlib** | `MeasureTheory.Measure.IsCondKernel`, `MeasureTheory.Measure.disintegrate`, `MeasureTheory.Measure.condKernel`, `MeasureTheory.Measure.integral_condKernel`, `MeasureTheory.Measure.setIntegral_condKernel`, `MeasureTheory.Integrable.integral_condKernel` (`Mathlib/Probability/Kernel/Disintegration/Basic.lean`, `StandardBorel.lean`, `Integral.lean`) |
| Periodic Sobolev $2^*$ embedding (`H^1(𝕋^d) → L^{2^*}(𝕋^d)`) | **Sibling (not yet ported)** | `WeakStrongMFG/Quadratic/SobolevEmbedding.lean:722` `sobolev_embedding_per_two_star`; planned in `docs/SOBOLEV_PORT_PLAN.md` |
| Parabolic maximum principle & linear Fokker–Planck existence | **Missing** | Needed later for unconditional existence/positivity of $\rho$; the adjoint identities and weighted estimates themselves take a smooth positive solution $\rho$ as an explicit hypothesis |

---

## 3. Proposed exact Lean 4 statements for the first useful group

### 3.1 Candidate definitions vs. transparent abbreviations

Since new `Spec/` definitions require the owner's approval, the seven statements below use **no
new structures or opaque definitions**. They are written directly in terms of existing
`AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`, and
`AnalysisBase.Domains.euclideanCell`, together with three transparent `abbrev` shorthands for
readability:
- `spacePartial i u t x`: $\partial_{x_i} u(t, x)$,
- `spaceLaplacian u t x`: $\Delta_x u(t, x) = \sum_{i : \text{Fin } d} \partial_{x_i} \partial_{x_i} u(t, x)$,
- `spaceDriftDiv b ρ t x`: $\operatorname{div}_x(b(t, \cdot) \rho(t, \cdot))(x) = \sum_{i : \text{Fin } d} \partial_{x_i}(b_i(t, \cdot) \rho(t, \cdot))(x)$.

If the owner prefers to promote `spaceLaplacian` and `spaceDriftDiv` to named definitions in
`PDEBase/Spec/`, they can be placed there; otherwise `abbrev` requires no specification review.

### 3.2 Compiled Lean 4 code (`EvansAdjointPlanScratch.lean`)

The following file was compiled at `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/EvansAdjointPlanScratch.lean`
using `lake env lean` against the pinned Mathlib `v4.35.0` and `AnalysisBase.Domains.TorusModel` /
`AnalysisBase.Sobolev.CylinderGreen` (exit code 0, zero errors, 7 `sorry` warnings):

```lean
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal ContDiff BigOperators

namespace EvansAdjointPlan

noncomputable section

/-- Spatial partial derivative of a time-dependent Euclidean function at `(t, x)`. -/
abbrev spacePartial {d : ℕ} (i : Fin d) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialDeriv i (u t) x

/-- Spatial Laplacian of a time-dependent Euclidean function at `(t, x)`. -/
abbrev spaceLaplacian {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x

/-- Spatial divergence of a drift-density flux `x ↦ b(t, x)_i * ρ(t, x)` at `(t, x)`. -/
abbrev spaceDriftDiv {d : ℕ} (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (fun y => b t y i * ρ t y) x

/-- 1. Periodic bilinear adjoint Green-duality identity on `[τ, T] × 𝕋^d`.
Pairs the backward linearized operator `-∂_t u - ε Δ u + b · D_x u` with the forward
adjoint Fokker-Planck operator `∂_t ρ - ε Δ ρ - div(b ρ)`. -/
theorem adjoint_duality_identity {d : ℕ} {τ T ε : ℝ} (hτT : τ ≤ T)
    (u ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hb : ∀ i, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 p.2 i))
    (hu_per : ∀ t, IsPeriodic (u t))
    (hρ_per : ∀ t, IsPeriodic (ρ t))
    (hb_per : ∀ t i, IsPeriodic (fun x => b t x i)) :
    (∫ x in euclideanCell d, u τ x * ρ τ x) -
        (∫ x in euclideanCell d, u T x * ρ T x) =
      (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        (-deriv (fun s => u s x) t - ε * spaceLaplacian u t x +
          ∑ i : Fin d, b t x i * spacePartial i u t x) * ρ t x) -
      (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        u t x * (deriv (fun s => ρ s x) t - ε * spaceLaplacian ρ t x -
          spaceDriftDiv b ρ t x)) := by
  sorry

/-- 2. Mass conservation for smooth periodic solutions of the forward adjoint
Fokker-Planck equation `∂_t ρ - ε Δ ρ - div(b ρ) = 0` (Evans eq. (1.3)). -/
theorem adjoint_mass_conservation {d : ℕ} {τ t ε : ℝ} (hτt : τ ≤ t)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hb : ∀ i, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 p.2 i))
    (hρ_per : ∀ s, IsPeriodic (ρ s))
    (hb_per : ∀ s i, IsPeriodic (fun x => b s x i))
    (hadj : ∀ s ∈ Icc τ t, ∀ x,
      deriv (fun r => ρ r x) s - ε * spaceLaplacian ρ s x - spaceDriftDiv b ρ s x = 0) :
    (∫ x in euclideanCell d, ρ t x) = ∫ x in euclideanCell d, ρ τ x := by
  sorry

/-- 3. Periodic forced Hamilton-Jacobi adjoint representation formula and weighted
Legendre-action identity (GPS eq. (7A2), lines 1054-1057; adapting Evans's (4.12)). -/
theorem forced_hj_adjoint_representation {d : ℕ} {τ T ε : ℝ} (hτT : τ ≤ T)
    (u ρ f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hf : Continuous (Function.uncurry f))
    (hu_per : ∀ t, IsPeriodic (u t))
    (hρ_per : ∀ t, IsPeriodic (ρ t))
    (hf_per : ∀ t, IsPeriodic (f t))
    (hDpH : ∀ i, ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        DpH p.2 (fun j => spacePartial j u p.1 p.2) i))
    (hDpH_per : ∀ t i, IsPeriodic
      (fun x => DpH x (fun j => spacePartial j u t x) i))
    (hhj : ∀ t ∈ Icc τ T, ∀ x,
      -deriv (fun s => u s x) t + H x (fun j => spacePartial j u t x) =
        ε * spaceLaplacian u t x + f t x)
    (hadj : ∀ t ∈ Icc τ T, ∀ x,
      deriv (fun s => ρ s x) t - ε * spaceLaplacian ρ t x -
        spaceDriftDiv (fun s y i => DpH y (fun j => spacePartial j u s y) i) ρ t x = 0) :
    (∫ x in euclideanCell d, u τ x * ρ τ x) =
      (∫ x in euclideanCell d, u T x * ρ T x) +
      ∫ t in Ioc τ T, ∫ x in euclideanCell d,
        ((∑ i : Fin d, DpH x (fun j => spacePartial j u t x) i * spacePartial i u t x) -
          H x (fun j => spacePartial j u t x) + f t x) * ρ t x := by
  sorry

/-- 4. Weighted Hamiltonian integral bound under Legendre coercivity `DpH · p - H ≥ c H - C₀`
(GPS Corollaries `cram11` and `cram12`, lines 1058-1085). -/
theorem forced_hj_weighted_hamiltonian_le {d : ℕ} {τ T ε c C₀ : ℝ} (hτT : τ ≤ T)
    (u ρ f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hf : Continuous (Function.uncurry f))
    (hu_per : ∀ t, IsPeriodic (u t))
    (hρ_per : ∀ t, IsPeriodic (ρ t))
    (hf_per : ∀ t, IsPeriodic (f t))
    (hDpH : ∀ i, ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        DpH p.2 (fun j => spacePartial j u p.1 p.2) i))
    (hDpH_per : ∀ t i, IsPeriodic
      (fun x => DpH x (fun j => spacePartial j u t x) i))
    (hρ_nonneg : ∀ t ∈ Icc τ T, ∀ x, 0 ≤ ρ t x)
    (hρ_mass : (∫ x in euclideanCell d, ρ τ x) = 1)
    (hcoerc : ∀ x p, c * H x p - C₀ ≤ (∑ i : Fin d, DpH x p i * p i) - H x p)
    (hhj : ∀ t ∈ Icc τ T, ∀ x,
      -deriv (fun s => u s x) t + H x (fun j => spacePartial j u t x) =
        ε * spaceLaplacian u t x + f t x)
    (hadj : ∀ t ∈ Icc τ T, ∀ x,
      deriv (fun s => ρ s x) t - ε * spaceLaplacian ρ t x -
        spaceDriftDiv (fun s y i => DpH y (fun j => spacePartial j u s y) i) ρ t x = 0) :
    (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        (c * H x (fun j => spacePartial j u t x) + f t x) * ρ t x) ≤
      C₀ * (T - τ) + (∫ x in euclideanCell d, u τ x * ρ τ x) -
        (∫ x in euclideanCell d, u T x * ρ T x) := by
  sorry

/-- 5. Directional-derivative adjoint representation for spatially dependent forced
Hamilton-Jacobi equations (GPS Step 3, line 1150; adapting Evans Theorem 3.9 eq. (3.30)). -/
theorem forced_hj_directional_adjoint_representation {d : ℕ} {τ T ε : ℝ} (hτT : τ ≤ T)
    (k : Fin d) (u ρ f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (DxH : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hu_per : ∀ t, IsPeriodic (u t))
    (hρ_per : ∀ t, IsPeriodic (ρ t))
    (hf_per : ∀ t, IsPeriodic (f t))
    (hDpH : ∀ i, ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        DpH p.2 (fun j => spacePartial j u p.1 p.2) i))
    (hDpH_per : ∀ t i, IsPeriodic
      (fun x => DpH x (fun j => spacePartial j u t x) i))
    (hDxH_cont : Continuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        DxH p.2 (fun j => spacePartial j u p.1 p.2) k))
    (hhj_deriv : ∀ t ∈ Icc τ T, ∀ x,
      -deriv (fun s => spacePartial k u s x) t +
        (∑ i : Fin d, DpH x (fun j => spacePartial j u t x) i *
          partialDeriv i (fun y => spacePartial k u t y) x) +
        DxH x (fun j => spacePartial j u t x) k =
        ε * spaceLaplacian (fun s y => spacePartial k u s y) t x + spacePartial k f t x)
    (hadj : ∀ t ∈ Icc τ T, ∀ x,
      deriv (fun s => ρ s x) t - ε * spaceLaplacian ρ t x -
        spaceDriftDiv (fun s y i => DpH y (fun j => spacePartial j u s y) i) ρ t x = 0) :
    (∫ x in euclideanCell d, spacePartial k u τ x * ρ τ x) =
      (∫ x in euclideanCell d, spacePartial k u T x * ρ T x) +
      (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        (-DxH x (fun j => spacePartial j u t x) k) * ρ t x) -
      (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        f t x * spacePartial k ρ t x) := by
  sorry

/-- 6. Fractional-power dissipation identity for positive solutions of the forward adjoint
Fokker-Planck equation (GPS Proposition `pram1` eqs. (blabla1)-(1132), lines 1091-1141). -/
theorem adjoint_rpow_dissipation_identity {d : ℕ} {τ T ε ν : ℝ} (hτT : τ ≤ T)
    (hν0 : 0 < ν) (hν1 : ν < 1)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hb : ∀ i, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 p.2 i))
    (hρ_per : ∀ t, IsPeriodic (ρ t))
    (hb_per : ∀ t i, IsPeriodic (fun x => b t x i))
    (hρ_pos : ∀ t ∈ Icc τ T, ∀ x, 0 < ρ t x)
    (hadj : ∀ t ∈ Icc τ T, ∀ x,
      deriv (fun s => ρ s x) t - ε * spaceLaplacian ρ t x - spaceDriftDiv b ρ t x = 0) :
    (∫ x in euclideanCell d, (ρ T x) ^ ν) -
        (∫ x in euclideanCell d, (ρ τ x) ^ ν) +
      ε * ν * (1 - ν) * (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        (ρ t x) ^ (ν - 2) * ∑ i : Fin d, (spacePartial i ρ t x) ^ 2) =
      ν * (1 - ν) * (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        (ρ t x) ^ (ν - 1) * ∑ i : Fin d, b t x i * spacePartial i ρ t x) := by
  sorry

/-- 7. Periodic forced adaptation of Evans's Theorem 2.1 (p. 1055): weighted second-derivative
identity obtained by pairing the Bochner identity for `|D_x u|^2 / 2` with the adjoint density `ρ`. -/
theorem evans_weighted_second_deriv_identity {d : ℕ} {τ T ε : ℝ} (hτT : τ ≤ T)
    (u ρ f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (DxH : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hu_per : ∀ t, IsPeriodic (u t))
    (hρ_per : ∀ t, IsPeriodic (ρ t))
    (hf_per : ∀ t, IsPeriodic (f t))
    (hDpH : ∀ i, ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        DpH p.2 (fun j => spacePartial j u p.1 p.2) i))
    (hDpH_per : ∀ t i, IsPeriodic
      (fun x => DpH x (fun j => spacePartial j u t x) i))
    (hDxH_cont : ∀ k, Continuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        DxH p.2 (fun j => spacePartial j u p.1 p.2) k))
    (hhj_deriv : ∀ k : Fin d, ∀ t ∈ Icc τ T, ∀ x,
      -deriv (fun s => spacePartial k u s x) t +
        (∑ i : Fin d, DpH x (fun j => spacePartial j u t x) i *
          partialDeriv i (fun y => spacePartial k u t y) x) +
        DxH x (fun j => spacePartial j u t x) k =
        ε * spaceLaplacian (fun s y => spacePartial k u s y) t x + spacePartial k f t x)
    (hadj : ∀ t ∈ Icc τ T, ∀ x,
      deriv (fun s => ρ s x) t - ε * spaceLaplacian ρ t x -
        spaceDriftDiv (fun s y i => DpH y (fun j => spacePartial j u s y) i) ρ t x = 0) :
    ε * (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        (∑ k : Fin d, ∑ i : Fin d,
          (partialDeriv i (fun y => spacePartial k u t y) x) ^ 2) * ρ t x) +
      (∫ x in euclideanCell d,
        (2⁻¹ * ∑ k : Fin d, (spacePartial k u τ x) ^ 2) * ρ τ x) =
      (∫ x in euclideanCell d,
        (2⁻¹ * ∑ k : Fin d, (spacePartial k u T x) ^ 2) * ρ T x) +
      (∫ t in Ioc τ T, ∫ x in euclideanCell d,
        (∑ k : Fin d, spacePartial k u t x *
          (-DxH x (fun j => spacePartial j u t x) k + spacePartial k f t x)) * ρ t x) := by
  sorry

end

end EvansAdjointPlan
```

---

## 4. Deliverable groups (smallest useful first)

Each deliverable group consists of 2 to 5 results, ordered so that earlier groups have zero
unresolved dependencies beyond `AnalysisBase.Domains.TorusModel` and
`AnalysisBase.Sobolev.CylinderGreen`:

| Group | Target chapter (`book/structure.toml`) | Results (2–5 per group) | Dependencies |
|---|---|---|---|
| **G1: Core periodic adjoint duality & mass conservation** | `PDEBase/Parabolic` (or `PDEBase/FokkerPlanck`) | 1. Spatial Laplacian self-adjointness on `euclideanCell d` (`∫ (Δu) ρ = -∫ D_x u · D_x ρ = ∫ u (Δρ)`)<br>2. Drift-divergence integration by parts on `euclideanCell d` (`-∫ u div(b ρ) = ∫ (b · D_x u) ρ`)<br>3. `adjoint_duality_identity` (bilinear spacetime Green–duality on `[τ, T] × 𝕋^d`)<br>4. `adjoint_mass_conservation` (conservation of `∫ ρ(t, x) dx`, Evans eq. (1.3)) | `TorusModel.lean`, `CylinderGreen.lean` (ready now) |
| **G2: Forced Hamilton–Jacobi adjoint representation & directional identity** | `PDEBase/HamiltonJacobi` | 1. `forced_hj_adjoint_representation` (GPS eq. `(7A2)`, adapting Evans eq. (4.12))<br>2. `forced_hj_weighted_hamiltonian_le` (GPS Corollaries `cram11` and `cram12`)<br>3. `forced_hj_directional_adjoint_representation` (GPS Step 3, line 1150, adapting Evans Theorem 3.9 eq. (3.30))<br>4. `evans_weighted_second_deriv_identity` (periodic forced adaptation of Evans Theorem 2.1) | **G1** |
| **G3: Fractional-power dissipation estimates for the adjoint density** | `PDEBase/FokkerPlanck` | 1. `adjoint_rpow_dissipation_identity` (GPS eq. `(blabla1)`–`(1132)` / subquadratic eq. `(blabla)`)<br>2. Slice $L^\nu$ bound `∫ (ρ t x) ^ ν ≤ 1` for probability densities $\rho \ge 0$ and $0 < \nu < 1$<br>3. Young absorption bound for $\int_\tau^T \int_{\mathbb{T}^d} \lvert D(\rho^{\nu/2})\rvert^2$ in terms of $\int_\tau^T \int_{\mathbb{T}^d} \lvert b\rvert^2 \rho^\nu$<br>4. Specialization to `b = D_p H(x, D_x u)` under $\lvert D_p H\rvert^2 \le C \lvert p\rvert^\mu H + C$ (GPS Proposition `pram1`) | **G1**, **G2**, `AnalysisBase/Lp/Lyapunov.lean` |
| **G4: Weighted Hessian and semiconcavity estimates** | `PDEBase/HamiltonJacobi` | 1. Periodic forced second-order identity for $\Delta u$ paired with $\rho$ (adapting Evans Theorem 4.3 Step 1 and GPS Proposition `elsoe1`)<br>2. Uniformly convex / coercive Hessian trace bound (Evans Theorem 4.3 / GPS `elsoe1`)<br>3. Adjoint-method one-sided directional second-derivative bound $u_{\xi\xi} \le C$ (adapting Evans Theorem 4.2) | **G1**, **G2** |
| **G5: Sobolev–Hölder closure of the adjoint gradient bound** | `PDEBase/HamiltonJacobi` (feeding `Papers/GomesPimentelSanchezMorgado2016`) | 1. Algebraic exponent lemma (`eq:k1` in GPS Step 4, lines 1192–1222: for $p > d$ and $\frac{d-1}{d} < \nu < 1$, $\kappa = \frac{\nu}{2-\nu} \in (0, 1)$ gives $b > 2$ and $a < p$)<br>2. Interpolation bound for $\|\rho^{1-\nu/2}\|_{L^2(\tau, T; L^b(\mathbb{T}^d))}$ via $L^1$ mass and Sobolev $2^*$ on $\rho^{\nu/2}$<br>3. Forced HJ gradient bound $\|D_x u\|_{L^\infty}$ in terms of $\|f\|_{L^\infty_t L^p_x}$, $\|u\|_{L^\infty}$, and $\|D_x u\|_{L^\infty}^\mu$ (GPS Theorem `uReg1`) | **G2**, **G3**, periodic Sobolev $2^*$ port |

---

## 5. Imprecisions and discrepancies noted for the owner

### 5.1 In Evans (2010) (`Evans2010Adjoint.pdf`)

1. **Typo in Theorem 3.1(i), eq. (3.5) (p. 1057):**
   The limit on the left-hand side of (3.5) is printed as $\lim_{\varepsilon_m \to \infty}$ instead
   of $\lim_{\varepsilon_m \to 0}$ (whereas the text two lines above and the proof on p. 1058 write
   $\varepsilon_m \to 0$ / $\varepsilon_k \to 0$).
2. **Broken cross-reference on p. 1058, Proof of Theorem 3.1:**
   Lines 7 and 9 of p. 1058 refer to satisfying "(3.6) for the given radius $r_1$" and "for which
   (3.6) holds for all $r_j$", where (3.5) is meant ((3.6) is the $r_m \to 0$ limit in part (ii)).
3. **Broken cross-reference on p. 1079, above eq. (6.1):**
   The text reads "According to Theorem 3.19, we have $\dot{\phi} = -\int_{\mathbb{R}} \int_{\mathbb{R}^2} \Phi_{p_k p_l}(q) \, dm^{kl}$."
   There is no Theorem 3.19; equation (3.19) in Theorem 3.6 (or its weak form (3.25)) is meant.
4. **Notation shifts $\alpha \leftrightarrow \gamma$ for the terminal measure:**
   In Theorem 4.3, Proof Step 2, eq. (4.8) (p. 1069), the terminal integral at $t_1$ is written
   $\int_{\mathbb{R}^n} u^\varepsilon_{tt}(x, t_1) \, d\gamma$ whereas the statement of Theorem 4.3
   and the next display use $d\alpha$. Similarly, in Section 6.1 (p. 1079, 6 lines below (6.1))
   and Section 7 (p. 1086, above (7.2)), the text introduces "a probability measure $\gamma$" and
   immediately writes $\sigma^\varepsilon = \alpha$ on $\mathbb{R}^n \times \{t = t_1\}$.
5. **Proof of Theorem 7.1, Step 1 (p. 1087):**
   The middle integral on line 6 of p. 1087 writes $\int_{\mathbb{R}^n} w^\varepsilon(x, t) \, d\alpha$
   instead of $\int_{\mathbb{R}^n} w^\varepsilon(x, t_1) \, d\alpha$, and in Step 2 (line 19) the
   last integral omits the factor $\sigma^\varepsilon \, dx \, dt$ in
   $\varepsilon \int_0^{t_1} \int_{\mathbb{R}^n} \Phi_{zz} |Du^\varepsilon|^2$.
6. **Implicit decay / integrability for integration by parts on $\mathbb{R}^n$ with $\alpha = \delta_{x_1}$:**
   In Theorems 2.1, 2.2, 4.2, and 4.4, $\sigma^\varepsilon$ solves (1.2) on the whole space
   $\mathbb{R}^n \times [0, t_1)$ with terminal measure $\alpha$ (often $\alpha = \delta_{x_1}$),
   and integration by parts is performed against non-compactly supported functions such as
   $w^\varepsilon = \frac{1}{2}(|Du^\varepsilon|^2 + |u^\varepsilon_t|^2)$, $u^\varepsilon_\varepsilon$,
   or $\Psi(u^\varepsilon)$ without stating spatial decay of $\sigma^\varepsilon$ and $\nabla \sigma^\varepsilon$
   at infinity or smoothing $\alpha$ on $[0, t_1 - \delta]$. On the compact torus $\mathbb{T}^d$
   with smooth initial density $\rho(\tau, \cdot)$, both issues disappear.

### 5.2 In the GPS superquadratic adaptation (`super-April2015.tex` Section 11)

1. **Missing spacetime bound for $\int_0^T \int_{\mathbb{T}^d} H(x, Du) \, dx \, dt$ in the proof of Proposition `pram1` (line 1121):**
   As also noted in `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` (line 107),
   line 1121 of `super-April2015.tex` cites Proposition `pehm` and Corollary `cram12` to bound
   $C_\delta \int_\tau^T \int_{\mathbb{T}^d} |Du|^\mu H \, dx \, dt \le C \|Du\|_{L^\infty}^\mu \int_\tau^T \int_{\mathbb{T}^d} H \, dx \, dt$.
   However, Proposition `pehm` (line 558) bounds $\iint H(x, Du) m^\varepsilon \, dx \, dt$, not the
   unweighted integral $\iint H(x, Du) \, dx \, dt$. The unweighted bound comes from integrating the
   HJ equation over $\mathbb{T}^d \times [0, T]$ (Proposition `P41` / Corollary `c4p1` in the
   subquadratic paper `cpde_final.tex`, lines 758–788), which is omitted from Section 3 of
   `super-April2015.tex` (or alternatively follows from Corollary `cram12` itself by choosing
   initial data $\rho(\cdot, \tau) \equiv 1$ on $\mathbb{T}^d$!).
   *Observation:* Notice that in our proposed `forced_hj_weighted_hamiltonian_le` (or by setting
   $\rho \equiv 1$ in the HJ equation directly), integrating the HJ equation over $[0, T] \times \mathbb{T}^d$
   is a 3-line corollary of `periodic_cell_integration_by_parts` and FTC, so this gap is trivial to
   supply in Lean.
2. **Point-mass initial data $\rho(\cdot, \tau) = \delta_{x_0}$ vs. smooth $\rho$ in `blabla1` (lines 1050, 1102–1111):**
   In Proposition `pram1` (lines 1091–1141), $\rho$ is taken with initial data $\rho(\cdot, \tau) = \delta_{x_0}$,
   and line 1111 claims that the time integral of $\partial_t (\rho^\nu)$ on $[\tau, T] \times \mathbb{T}^d$
   is bounded because $\int_{\mathbb{T}^d} \rho^\nu(x, t) \, dx \le 1$. If $\rho(\cdot, \tau)$ is a
   genuine Dirac measure, $\rho^\nu(\cdot, \tau)$ is not classically defined at $t = \tau$ (though
   for any smooth probability density $\rho_0 \ge 0$, $0 \le \int_{\mathbb{T}^d} \rho_0^\nu \le 1$
   holds uniformly in $\rho_0$!). Stating `adjoint_rpow_dissipation_identity` and `pram1` for
   smooth positive initial densities $\rho(\tau, \cdot) = \rho_0$ with $\int_{\mathbb{T}^d} \rho_0 = 1$
   and approximating $\delta_{x_0}$ at the very end of `uReg1` via `torusSmoothKernel d n` makes the
   entire argument rigorous without singular initial traces.
3. **Dimension hypothesis $d > 2$ in `uReg1` / `uReg1c` (lines 479, 1029, 1206):**
   Step 4 of `uReg1` (line 1206) uses the critical Sobolev exponent $2^* = \frac{2d}{d-2}$, which
   requires $d > 2$, although $d > 2$ is not listed in Assumptions A1–A9 of `super-April2015.tex`
   (it appears explicitly in `techlemma` on line 1283). Any formal statement of Step 4 / `uReg1`
   using $2^*$ must include `2 < d` as an explicit hypothesis.
