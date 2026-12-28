# Time-Dependent Mean-Field Game Existence Plan

## Scope and Purpose

This document plans the formalization of the a priori estimates, regularized nonlocal problem, and passage to the limit for time-dependent second-order mean-field games (MFGs) on the cylinder $[0, T] \times \mathbb{T}^d$, as treated in:

- **GPV**: D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*, Springer Briefs in Mathematics (2016) — `literature/books/GomesPimentelVoskanyan2016.pdf`, specifically:
  - Chapter 1 (`§1.1.5`, Theorem 1.3, p. 13): Classical Lasry–Lions uniqueness on $[0, T] \times \mathbb{T}^d$.
  - Chapter 3 (`§3.1` Prop. 3.1, p. 19; `§3.4` Prop. 3.15–3.16, pp. 28–30; `§3.5` Prop. 3.20–3.22, Thm. 3.23, Cor. 3.24, pp. 31–32): Parabolic comparison principle, exponential-transform $L^\infty$ bounds, and Gagliardo–Nirenberg + heat-equation $W^{2,p}$ subquadratic gradient/Hessian bounds.
  - Chapter 4 (`§4.1` Prop. 4.1 & 4.3, pp. 35–36; `§4.2` Prop. 4.4–4.5 & Cor. 4.6–4.7, pp. 36–37; `§4.3` Prop. 4.8, pp. 37–38; `§4.4.1` Prop. 4.10 & Thm. 4.11, pp. 38–41; `§4.4.2` Prop. 4.12–4.17, pp. 41–44; `§4.4.3` Lem. 4.18–Cor. 4.21, pp. 44–46; `§4.5` Lem. 4.22–Cor. 4.25, pp. 46–47; `§4.6` Prop. 4.26–4.27, p. 48): Mass conservation, positivity, $\varphi$-entropy dissipation, singular-initial-condition adjoint energy bounds, iterative $L^\infty_t L^r_x$ regularity from $\int |\operatorname{div} b|^2 m$, polynomial drift bounds for $p < \infty$ and $p = \infty$, relative entropy, and weak Fokker–Planck uniqueness.
  - Chapter 5 (`§5.1` Prop. 5.1–5.4, pp. 51–52; `§5.4` Thm. 5.9, pp. 54–55; `§5.5` Thm. 5.11, pp. 55–56; `§5.6` Thm. 5.12 & Rem. 5.13, pp. 57–58; `§5.7` Thm. 5.14, p. 58): Nonlinear adjoint method representation formulas, semiconcavity, heat-equation Lipschitz regularity, Lipschitz regularity with $L^\infty_t L^r_x$ potentials ($r > d$), and Hopf–Cole lower density bounds.
  - Chapter 6 (`§6.1` Prop. 6.2, p. 62; `§6.2` Prop. 6.6, pp. 63–64; `§6.3` Prop. 6.7 & Cor. 6.8, p. 64; `§6.4.2` Prop. 6.10 & Rem. 6.11, p. 65; `§6.5` Prop. 6.12, pp. 65–66; `§6.7` Prop. 6.14, p. 67; `§6.8` Lem. 6.15–Cor. 6.21, pp. 68–72): Time-dependent lower bound on $u$, first-order Lasry–Lions energy estimate, Fisher information bound, time-dependent second-order estimate, $D(m Du) \in L^1$, Hamiltonian conservation, and Porretta's cross estimates.
  - Chapter 8 (`§8.1` Thm. 8.1, pp. 79–80; `§8.2` Thm. 8.3, p. 81): Model power-nonlinearity a priori bounds in the subquadratic ($1 < \gamma < 2$) and quadratic ($\gamma = 2$) regimes.
  - Chapter 9 (`§9.1` Lem. 9.1–Thm. 9.5, pp. 83–85; `§9.2` Prop. 9.6–Thm. 9.16, pp. 86–90): Singular time-dependent models (logarithmic coupling $g(m) = \ln m$ and short-time congestion).
  - Chapter 10 (`§10.2` Theorem 10.2, Lemma 10.3, Proposition 10.4, pp. 93–94): Existence for second-order nonlocal/regularized time-dependent MFGs via Schauder's fixed-point theorem on $C([0, T]; L^2(\mathbb{T}^d))$.
  - Chapter 11 (`§11.2`, Eq. (11.2)–(11.3), pp. 96–97): Symmetric double-mollifier regularization $g_\epsilon(m) = \eta_\epsilon * g(\eta_\epsilon * m)$ and uniform-in-$\epsilon$ preservation of first- and second-order estimates.
- **GPSM 2015 (Subquadratic)**: D. A. Gomes, E. A. Pimentel, and H. Sánchez-Morgado, *Time-dependent mean-field games in the subquadratic case*, Comm. Partial Differential Equations **40** (2015), no. 1, 40–76 — `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex` (2,670 lines).
- **GPSM 2016 (Superquadratic)**: D. A. Gomes, E. A. Pimentel, and H. Sánchez-Morgado, *Time-dependent mean-field games in the superquadratic case*, ESAIM Control Optim. Calc. Var. **22** (2016), no. 2, 562–580 — `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex` (1,392 lines).

This is a **design and planning document only** (no production Lean files are modified). The proposed Group 1 statements in Section 3 have been typechecked with `sorry` against the pinned Mathlib and `lean/AnalysisBase` in a scratch file outside the repository.

---

## 1. What the Book and Papers Need (With Exact Citations)

### 1.1 The Time-Dependent MFG System and Regularized Problem

Both GPSM 2015 (`cpde_final.tex`, Eq. `(eq:smfg0)`–`(itvp)`, ll. 219–235) and GPSM 2016 (`super-April2015.tex`, Eq. `(eq:smfg0)`–`(itvp)`, ll. 217–230) study the periodic initial-terminal value problem on $\mathbb{T}^d \times [0, T]$ ($T > 0$):
$$
\begin{cases}
-u_t + H(x, Du) = \Delta u + g(m) & \text{in } \mathbb{T}^d \times [0, T], \\
m_t - \operatorname{div}(D_p H(x, Du)\,m) = \Delta m & \text{in } \mathbb{T}^d \times [0, T], \\
u(x, T) = u_0(x) \text{ (or } u_T(x)\text{)}, \quad m(x, 0) = m_0(x) & \text{on } \mathbb{T}^d,
\end{cases}
$$
and its nonlocal symmetric double-mollifier regularization (`cpde_final.tex`, Eq. `(eq:smfg)`, ll. 289–298; `super-April2015.tex`, Eq. `(gep)`–`(eq:smfg)`, ll. 418–432; GPV `§11.2`, Eq. (11.2), p. 96):
$$
\begin{cases}
-u^\epsilon_t + H(x, Du^\epsilon) = \Delta u^\epsilon + g_\epsilon(m^\epsilon), & g_\epsilon(m) := \eta_\epsilon * g(\eta_\epsilon * m), \\
m^\epsilon_t - \operatorname{div}(D_p H(x, Du^\epsilon)\,m^\epsilon) = \Delta m^\epsilon, \\
u^\epsilon(x, T) = u_T(x), \quad m^\epsilon(x, 0) = m_0(x),
\end{cases}
$$
where $\eta_\epsilon$ is a smooth symmetric spatial mollifier on $\mathbb{T}^d$ ($\eta_\epsilon(-y) = \eta_\epsilon(y) \ge 0$, $\int_{\mathbb{T}^d} \eta_\epsilon = 1$, with the convention $g_0 = g$).

### 1.2 Shared vs. Divergent Assumptions in GPSM 2015 and GPSM 2016

Assumptions **A1–A6** are shared verbatim between GPSM 2015 (`§2.1`, ll. 366–470) and GPSM 2016 (`§2.1`, ll. 287–371), while **A7–A10** encode the subquadratic ($1 + \frac{1}{d+1} < \gamma < 2$) vs. superquadratic ($\gamma = 2 + \mu$, $0 < \mu < 1$) growth regimes:

| Assumption | Label | GPSM 2015 (`cpde_final.tex`) | GPSM 2016 (`super-April2015.tex`) | Mathematical Content |
|---|---|---|---|---|
| **A1** | `ah` | ll. 366–380 | ll. 287–301 | $H \in C^\infty(\mathbb{T}^d \times \mathbb{R}^d)$, $p \mapsto H(x,p)$ strictly convex, $\lim_{|p|\to\infty} H(x,p)/|p| = +\infty$, $H \ge 1$; $u_0, m_0 \in C^\infty(\mathbb{T}^d)$, $m_0 \ge 0$, $\int_{\mathbb{T}^d} m_0 = 1$ (placed in A2 in 2016, l. 307) |
| **A2** | `ag` | ll. 383–390 | ll. 303–312 | $g : \mathbb{R}_0^+ \to \mathbb{R}$ non-negative and increasing, so $g = G'$ with $G$ convex increasing |
| **A3** | `aele` | ll. 398–413 | ll. 316–331 | $\hat L(x, p) := D_p H(x, p)\cdot p - H(x, p) \ge c H(x, p) - C$ for some $c, C > 0$ |
| **A4** | `ag2` | ll. 421–424 | ll. 335–338 | Model power nonlinearity $g(m) = m^\alpha$ for $\alpha > 0$ |
| **A5** | `strong` | ll. 433–451 | ll. 348–363 | $|D_x H|, |D^2_{xx} H| \le C H + C$, and $\operatorname{tr}(D^2_{px} H\,M) \le \delta \operatorname{tr}(D^2_{pp} H\,M^2) + C_\delta H$ for all symmetric $M$ and $\delta > 0$ |
| **A6** | `bcc` | ll. 465–469 | ll. 365–369 | Strict initial positivity $m_0 \ge \kappa_0 > 0$ |
| **A7 (2015)** | `coerca` | ll. 478–484 | — | Subquadratic upper bound $H(x, p) \le C |p|^\gamma + C$ with $1 + \frac{1}{d+1} < \gamma < 2$ |
| **A8 (2015)** | `dphs` | ll. 486–493 | — | Subquadratic drift growth $|D_p H(x, p)| \le C |p|^{\gamma-1} + C$ |
| **A9 (2015)** | `asbdpph` | ll. 496–506 | — | $|D^2_{xp} H|^2 \le C H$ and $|D^2_{pp} H\,M|^2 \le C \operatorname{tr}(D^2_{pp} H\,M^2)$ |
| **A10 (2015)** | `alphaimp` | ll. 516–538 (`techlemma`) | — | $0 < \alpha < \alpha_{\gamma,d}$ (where $\alpha_{\gamma,d} > \frac{2}{d-2}$ for $d > 2$) |
| **A7 (2016)** | `superq` | — | ll. 376–382 | Superquadratic two-sided growth $c_1 |p|^{2+\mu} + C_1 \le H(x, p) \le c_2 |p|^{2+\mu} + C_2$ with $0 < \mu < 1$ |
| **A8 (2016)** | `adph` | — | ll. 384–388 | $|D_p H(x, p)|^2 \le C |p|^\mu H(x, p) + C$ |
| **A9 (2016)** | `aspdpph` | — | ll. 390–409 | $|D^2_{xp} H|^2 \le C H^{\frac{2+2\mu}{2+\mu}}$ and $|D^2_{pp} H\,M|^2 \le C H^{\frac{\mu}{2+\mu}} \operatorname{tr}(D^2_{pp} H\,M^2)$, implying Eq. `(magic)` (l. 406): $|\operatorname{div}(D_p H(x, Du))|^2 \le C H^{\frac{\mu}{2+\mu}} \operatorname{tr}(D^2_{pp} H (D^2 u)^2) + C H^{\frac{2+2\mu}{2+\mu}}$ |
| **A10 (2016)** | `alpha3` | — | ll. 411–414 | $0 < \alpha < \frac{2}{d(1+\mu)-2}$ |

### 1.3 Complete Architecture of the Two Proofs and Their Shared Components

The existence proofs in GPV, GPSM 2015, and GPSM 2016 decompose into **four stages**:
1. **Stage I (Nonlocal Regularized Existence for Fixed $\epsilon > 0$):** GPV Chapter 10 (`§10.2`, Theorem 10.2, Lemma 10.3, Proposition 10.4, pp. 93–94) and Chapter 11 (`§11.2`, Eq. (11.2), p. 96).
2. **Stage II (Shared Elementary Estimates, Uniform in $\epsilon$):** GPSM 2015 Sections 3–6 (`ll. 609–1008`) & Section 7.1 (`ent-prod`, `ll. 1033–1044`) / GPSM 2016 Section 3 (`ll. 528–590`) / GPV Chapters 4 & 6 (`pp. 35–37, 62–65`).
3. **Stage III (Core Bootstrap to Uniform Lipschitz Regularity $\|Du^\epsilon\|_{L^\infty([0,T]\times\mathbb{T}^d)} \le C$):**
   - **Branch III-A (Subquadratic $1 < \gamma < 2$):** GPSM 2015 Sections 7–10 (`ll. 1010–2045`) and GPV Chapter 8 (`§8.1`, Theorem 8.1, pp. 79–80).
   - **Branch III-B (Quadratic $\gamma = 2$ and Superquadratic $\gamma = 2+\mu$):** GPSM 2016 Sections 4–7 (`ll. 591–1388`) and GPV Chapter 8 (`§8.2`, Theorem 8.3, p. 81).
4. **Stage IV (Shared Post-Lipschitz Higher-Order Bootstrap, Hopf–Cole Density Bounds, and Passage to the Limit $\epsilon \to 0$):** GPSM 2015 Sections 11–13 (`ll. 2047–2669`), invoked directly by GPSM 2016 (`Proof of Theorem teo:intro2`, ll. 505–524).

The table below gives the exact cross-reference of every lemma, proposition, theorem, and corollary across GPSM 2015, GPSM 2016, and GPV:

| Stage / Step | Result / Role | GPSM 2015 (`cpde_final.tex`) | GPSM 2016 (`super-April2015.tex`) | GPV (`GomesPimentelVoskanyan2016.pdf`) | Shared? |
|---|---|---|---|---|---|
| **Stage I** | Nonlocal second-order MFG existence via Schauder fixed point on $C([0,T];L^2(\mathbb{T}^d))$ | Cited at l. 298 | Cited at ll. 431–432 | Thm. 10.2, Lem. 10.3, Prop. 10.4 (pp. 93–94); `§11.2` Eq. (11.2) (p. 96) | **Shared** |
| **Stage II.1** | Mass conservation $\int_{\mathbb{T}^d} m^\epsilon(t,x)\,dx = 1$ and positivity $m^\epsilon \ge 0$ | Sec. 7 intro (ll. 1013–1017) | Used in Sec. 4 (l. 623) | Prop. 4.1 (p. 35), Prop. 4.3 (p. 36) | **Shared** |
| **Stage II.2** | Stochastic Lax–Hopf / adjoint upper bound $\int u^\epsilon(t)\zeta_0 \le \int_t^T \int (L(y,b) + g_\epsilon(m^\epsilon))\zeta + \int u^\epsilon(T)\zeta(T)$ and $b=0$ corollaries | Prop. `plb` (ll. 634–669), Cor. `etreze`–`ecatorze` (ll. 678–700) | Prop. `plb` (ll. 535–555) | Prop. 5.1 & 5.2 (pp. 51–52) | **Shared** |
| **Stage II.3** | First-order Lasry–Lions + convexity estimate $\int_0^T\int (c H(x,Du^\epsilon)m^\epsilon + G(\eta_\epsilon * m^\epsilon)) \le C T + C \operatorname{osc} u^\epsilon(\cdot,T)$ | Prop. `pehm` (ll. 712–763), Cor. `capu` (ll. 790–798) | Prop. `pehm` (ll. 557–568) | Prop. 6.6 (pp. 63–64), `§11.2` (p. 96) | **Shared** |
| **Stage II.4** | Comparison lower bound $u^\epsilon(x,t) \ge \min u_T - M(T-t)$ and $L^1([0,T]\times\mathbb{T}^d)$ bound on $H(x,Du^\epsilon)$ and $\|u^\epsilon(\cdot,0)\|_{L^1}$ | Prop. `plest` (ll. 809–825), Prop. `P41` (ll. 845–865), Rem. `ilb` (ll. 867–873), Cor. `c4p1` (ll. 876–898) | Used at l. 930 & l. 1121 | Prop. 3.1 (p. 19), Prop. 6.2 (p. 62), Rem. 6.11 (p. 65) | **Shared** |
| **Stage II.5** | Time-dependent second-order estimate $\int_0^T\int (g'(\eta_\epsilon*m^\epsilon)|D(\eta_\epsilon*m^\epsilon)|^2 + \operatorname{tr}(D^2_{pp}H (D^2 u^\epsilon)^2)m^\epsilon) \le C$ and Sobolev corollary $\eta_\epsilon*m^\epsilon \in L^{\alpha+1}_t L^{\frac{2^*}{2}(\alpha+1)}_x$ | Prop. `elsoe1` (ll. 911–962), Cor. `mhjr` (ll. 972–984), Cor. `ctpt` (ll. 988–1007) | Prop. `elsoe1` (ll. 570–580), Cor. `mhjr` (ll. 582–589), Eq. `(magic)` (ll. 406–409) | Prop. 6.10 (p. 65), `§11.2` Eq. (11.3) (p. 97) | **Shared** |
| **Stage II.6** | Fokker–Planck $\varphi$-entropy dissipation identity $\frac{d}{dt}\int \varphi(m^\epsilon) + \int \operatorname{div}(D_p H)\varphi^*(m^\epsilon) = -\int \varphi''(m^\epsilon)|Dm^\epsilon|^2$ | Prop. `ent-prod` (ll. 1033–1044), Lem. `lem-ent-prod` (ll. 1216–1224) | Used in `emsupere` (l. 668) & `lpi1` (ll. 753–761) | Prop. 4.4–4.5, Cor. 4.6–4.7 (pp. 36–37) | **Shared** |
| **Stage III.1** | Base $L^\infty_t L^r_x$ integrability of $m^\epsilon$ from the second-order estimate via geometric-series iteration | Thm. `em` (ll. 1055–1173): $1 \le r < \frac{d}{d-2}$ ($d > 2$), plus Cor. `DmaL2` (ll. 1176–1199) | Thm. `emsupere` (ll. 611–743): $1 \le r < \frac{d(1+\mu)}{d(1+\mu)-2}$ ($d > 2$) and $1 \le r < 1 + \frac{1}{\mu}$ ($d = 2$) | Prop. 4.10 & Thm. 4.11 (pp. 38–41) | **Parallel** ($\mu = 0$ vs. $\mu > 0$) |
| **Stage III.2** | Polynomial estimates for $\|m^\epsilon\|_{L^\infty_t L^{\beta_n}_x}$ in terms of the drift $b = -D_p H(x, Du^\epsilon)$ | Lem. `lpp1`–`lpp4`, Prop. `ppp1`–`ppp2`, Thm. `cpp2` (ll. 302–318, 1231–1435): in $\||D_p H|^2\|_{L^r_t L^p_x}$ ($d/2 < p < \infty$) | Lem. `lpi1`–`lpi3`, Prop. `ppi1`–`ppi2`, Cor. `cpi1`, Lem. `lem:lem1sec84`, Thm. `cor:cor2sec84` (ll. 438–455, 753–920): in $\||D_p H|^2\|_{L^\infty_{t,x}}$ ($p = \infty$) | `§4.4.2` Prop. 4.12–4.17 (pp. 41–44) vs. `§4.4.3` Lem. 4.18–Cor. 4.21 (pp. 44–46) | **Divergent** ($p < \infty$ vs. $p = \infty$) |
| **Stage III.3** | Heat-kernel upper bound for $\|u^\epsilon\|_{L^\infty([0,T]\times\mathbb{T}^d)}$ in terms of $\|g_\epsilon(m^\epsilon)\|_{L^r_t L^p_x}$ or $\|g_\epsilon(m^\epsilon)\|_{L^\infty_t L^p_x}$ | Prop. `imphc0`, Cor. `imphc`–`imphc2`, Lem. `l8421` (ll. 320–328, 1454–1554) | Lem. `imphc0` (ll. 460–472, 936–973) | Prop. 3.15 & Rem. 3.16 (pp. 28–29) | **Shared** |
| **Stage III.4** | Closing the gradient/Lipschitz loop to obtain $\|Du^\epsilon\|_{L^\infty([0,T]\times\mathbb{T}^d)} \le C$ uniformly in $\epsilon$ | **Subquadratic route**: Gagliardo–Nirenberg (`c91`, l. 1588) + maximal $L^r_t L^p_x$ heat regularity (`lrsqc2`–`c92`, ll. 1598–1660) + double interpolation (`lemma2sec10`–`sec10final`, ll. 1672–1937) + linear heat adjoint (`teo1sec13`, ll. 1946–2045) | **Superquadratic route**: Nonlinear drift-adjoint equation $\rho_t - \Delta\rho - \operatorname{div}(D_p H\,\rho) = 0$ (`uReg1`, `cram11`, `cram12`, `pram1`, `uReg1c`, ll. 477–487, 1026–1238) + two-parameter exponent closure (`lem:lem1sec12`, `teo:teo1sec12`, `techlemma`, `teo:sec12`, ll. 497–501, 1244–1387) | **Subquadratic**: Thm. 3.23 (p. 32), Thm. 5.11 (p. 55), Thm. 8.1 (p. 79). **Quadratic/Superquadratic**: Prop. 4.8 (p. 37), Thm. 5.12 & Rem. 5.13 (pp. 57–58), Thm. 8.3 (p. 81) | **Divergent** |
| **Stage IV.1** | Post-Lipschitz parabolic bootstrap: $m^\epsilon \in L^\infty_t L^\beta_x$, $D_x(m^\epsilon)^\beta, D_x \ln m^\epsilon \in L^2$, $D^2_{xx} u^\epsilon, u^\epsilon_t \in L^r$, $D^3_{xxx} u^\epsilon, D^2_{xt} u^\epsilon \in L^2$, $m^\epsilon \in W^{2,1}_{\bar r} \hookrightarrow C^{0, 1-d/\bar r}$, $D^3_{xxx} m^\epsilon, D^2_{xt} m^\epsilon \in L^2$ | Prop. `ent-prod2` (l. 2058), Prop. `firstreg` (l. 2078), Cor. `freg` (l. 2161), Cor. `uregular` (l. 2177), Cor. `mregular` (l. 2202), Cor. `mholder` (l. 2239), Cor. `m+regular` (l. 2275) | Cited directly in `Proof of Theorem teo:intro2` (ll. 507–524) | Cf. `§11.1` (pp. 95–96) | **Shared** |
| **Stage IV.2** | Hopf–Cole transformation $w = \ln m^\epsilon$: adjoint representation and uniform Lipschitz bound $\|D_x \ln m^\epsilon\|_{L^\infty} \le C$, giving $0 < c_0 \le m^\epsilon \le C_0$ | Sec. 12: Cor. `imphk` (l. 2376), Prop. `7z` (l. 2402), Cor. `c8p` (l. 2420), Prop. `p8p3` (l. 2440), Cor. `cor:cor153` (l. 2456), Prop. `prop:prop153` (l. 2469), Cor. `c8p14` (l. 2532), Thm. `mLip` (ll. 2550–2599) | Cited via `GPM2` in `Proof of Theorem teo:intro2` (ll. 507–524) | Thm. 5.14 (p. 58) | **Shared** |
| **Stage IV.3** | Passage to the limit $\epsilon \to 0$: Arzelà–Ascoli compactness in $C^{0,\gamma}([0,T]\times\mathbb{T}^d)$, $L^2$-precompactness of $Du^\epsilon$, weak/viscosity limit, and higher-order Sobolev bootstrap to $C^\infty$ | Sec. 13: Lem. `lemma01sec17` (l. 2605), Lem. `lemma1sec17` (l. 2619), Cor. `cor1sec17` (l. 2628), `Proof of Theorem teo:intro1` (ll. 2648–2669) | `Proof of Theorem teo:intro2` (ll. 505–524) | `§11.2` (pp. 96–97), Thm. 1.3 (p. 13) | **Shared** |

---

## 2. What Mathlib, `lean/`, and Read-Only Siblings Already Have

We searched `.lake/packages/mathlib`, `lean/`, and the read-only sibling repositories (`<sibling folders>/StationaryMFG` and `<sibling folders>/WeakStrongUniqueness`). Below are the exact declaration names available.

### 2.1 Pinned Mathlib (`.lake/packages/mathlib`)

1. **Fundamental Theorem of Calculus, Integration by Parts, and Bochner/Product Measure Calculus:**
   - `intervalIntegral.integral_eq_sub_of_hasDerivAt` (`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`)
   - `intervalIntegral.integral_mul_deriv_eq_deriv_mul` and `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` (`Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean`)
   - `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.integral_prod_right` (`Mathlib/MeasureTheory/Integral/Prod.lean`)
   - `MeasureTheory.tendsto_integral_of_dominated_convergence` (`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`)
2. **Grönwall's Inequality (for Fokker–Planck $L^2$-stability in GPV Lemma 10.3):**
   - `gronwallBound`, `le_gronwallBound_of_liminf_deriv_right_le`, `norm_le_gronwallBound_of_norm_deriv_right_le`, `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`, `dist_le_of_approx_trajectories_ODE` (`Mathlib/Analysis/ODE/Gronwall.lean`, ll. 43–238)
3. **Arzelà–Ascoli Compactness (for GPV Prop. 10.4 and GPSM Lemmas `lemma01sec17` & `lemma1sec17`):**
   - `BoundedContinuousFunction.arzela_ascoli₁`, `BoundedContinuousFunction.arzela_ascoli₂`, `BoundedContinuousFunction.arzela_ascoli` (`Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean`, ll. 31–120)
   - ` Ascoli` uniform-space characterization (`Mathlib/Topology/UniformSpace/Ascoli.lean`)
4. **Convexity and Jensen's Inequality (for GPSM `pehm`, `imphk`, `firstreg`):**
   - `ConvexOn.map_integral_le` (`Mathlib/Analysis/Convex/Integral.lean`)
   - `Real.convexOn_exp`, `Real.strictConcaveOn_log_Ioi`, `Real.mul_log_nonneg` (`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean`)

### 2.2 Project Library (`lean/`)

1. **Torus Domain, Periodic Convolution, and Spatial Sobolev Spaces (`lean/AnalysisBase/Domains/` and `lean/AnalysisBase/Sobolev/`):**
   - `UnitAddTorus`, `torusMeasure`, `torusToCube`, `SmoothPeriodicFunction`, `SmoothPeriodicFunction.toTorus`, `SmoothPeriodicFunction.partialDerivTorus`, `SmoothPeriodicFunction.laplacianTorus`, `SmoothPeriodicFunction.integral_partialDeriv_mul_eq_neg`, `ae_eq_zero_of_integral_smoothPeriodic` (`lean/AnalysisBase/Domains/TorusModel.lean`)
   - `periodicConv`, `periodicConv_comm`, `periodicConv_assoc`, `eLpNorm_periodicConv_le`, `MemLp.periodicConv`, `SmoothPeriodicFunction.periodicConv_smooth`, `integral_mul_periodicConv_eq` (`lean/AnalysisBase/Domains/PeriodicConvolution.lean`)
   - `standardMollifier`, `mollify`, `mollify_smooth`, `mollify_nonneg`, `integral_mollify_eq`, `mollify_tendsto_uniformly`, `mollify_tendsto_Lp` (`lean/AnalysisBase/Domains/TorusSmoothing.lean`)
   - `HasWeakPartialDeriv`, `HasWeakGradient`, `W1pTorus`, `W1pTorus.norm` (`lean/AnalysisBase/Domains/TorusWeakDerivative.lean`, `lean/AnalysisBase/Sobolev/Torus.lean`)
   - `TorusPoincare` (`lean/AnalysisBase/Sobolev/TorusPoincare.lean`) and `TorusLattice` (`lean/AnalysisBase/Sobolev/TorusLattice.lean`)
2. **Space-Time Cylinder $L^p$, Weak Derivatives, Green Identities, and Slice Traces (`lean/AnalysisBase/Sobolev/Cylinder*.lean`):**
   - `cylinderMeasure d T` (`= (volume.restrict (Ioo 0 T)).prod (torusMeasure d)`), `CylinderLp d T p`, `SpatialLp d p`, `C1PeriodicTest d`, `C1PeriodicTest.toCylinder`, `C1PeriodicTest.timeDeriv`, `C1PeriodicTest.spaceDeriv`, `C1PeriodicTest.VanishesAt`, `C1PeriodicTest.VanishesAtBothEnds` (`lean/AnalysisBase/Sobolev/Cylinder.lean`, ll. 52–245)
   - `HasWeakTimeDeriv`, `HasWeakSpaceDeriv`, `weakGraph d T p`, `SobolevGraph d T p`, `terminalWeakGraph d T p`, `instUniformConvexSpaceSobolevGraph`, `instReflexiveSobolevGraph` (`lean/AnalysisBase/Sobolev/Cylinder.lean`, ll. 253–716)
   - `green_deriv`, `green`, `green_holder`, `green_c1`, `green_c1_zero_terminal`, `green_c1_zero_initial`, `spatial_green_c1`, `hasWeakTimeDeriv_c1`, `hasWeakSpaceDeriv_c1`, `c1SobolevGraph` (`lean/AnalysisBase/Sobolev/CylinderGreen.lean`, ll. 47–304)
   - `scalarTerminalPrimitive`, `timeMean`, `terminalTraceFun`, `canonicalRep`, `HasWeakTimeDeriv.ae_eq_canonicalRep` (`lean/AnalysisBase/Sobolev/CylinderTrace.lean`)
   - `IsTimeRepresentative`, `canonicalTimeRep`, `continuousOn_canonicalTimeRep`, `HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep` (`lean/AnalysisBase/Sobolev/CylinderRepresentative.lean`)
   - `sobolevTimeRep`, `sliceTrace`, `terminalTrace`, `initialTrace`, `sliceTrace_c1`, `mem_terminalWeakGraph_iff_terminalTrace_eq_zero`, `norm_value_le_of_mem_terminalWeakGraph`, `sobolev_time_green`, `sobolev_time_green_of_mem_terminalWeakGraph_left`, `sobolev_time_green_of_mem_terminalWeakGraph_right`, `sobolev_space_green_c1` (`lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean`, ll. 58–641)
   - Sibling cylinder tasks completed on branches: `CYLINDER-DENSITY-CALCULUS` (smooth density and product/chain rules on `SobolevGraph d T p`), `CYLINDER-POINCARE` (cylinder Poincaré inequalities), and `CYLINDER-RELLICH` (Rellich–Kondrachov compactness on the cylinder).
3. **$L^p$ and Monotone Operator Foundations (`lean/AnalysisBase/Lp/` and `lean/AnalysisBase/Monotone/`):**
   - `Holder`, `Young`, `Lyapunov`, `MinkowskiIntegral`, `Nemytskii`, `KolmogorovRiesz`, `Tails`, `Clarkson`, `Reflexive`, `Duality` (`lean/AnalysisBase/Lp/*.lean`)
   - `Stampacchia`, `VariationalInequality` (`lean/AnalysisBase/Monotone/*.lean`) and sibling tasks `CARATHEODORY-FUNCTIONS`, `LP-VITALI`, `MONOTONE-BROWDER-MINTY`.

### 2.3 Read-Only Sibling Repositories

1. **`WeakStrongUniqueness/WeakStrongMFG/TimeDependent/`:**
   - `Defs.lean` (458 lines): Encodes the time-dependent MFG system (Ferreira–Gomes–Majrashi) on $\mathbb{T}^d \times (0, T)$ using curried functions `f : ℝ → (Fin d → ℝ) → ℝ`:
     - `spacetimeIntegral`, `tderiv`, `HasTimeDerivST`, `HasSpatialWeakGradST`, `MemLST`, `MemBochnerSobolevST`, `SmoothPeriodicST`, `SmoothPeriodicST.slice`, `IsStrongSolution_T`, `opA1_T`, `opA2_T`, `IsWeakSolution_T`.
   - `Mollifier.lean` (567 lines): Space-time mollification in $(t, x)$ and convergence of time-dependent approximations.
   - `Uniqueness.lean` (8,686 lines): Complete formalization of time-dependent weak-strong uniqueness (`e4_slice`, `e5_slice`, `weaktimes_inequality`, time-mollified integration by parts, and Lasry–Lions monotonicity conclusion).
2. **`StationaryMFG/`:**
   - `Periodic/Sobolev.lean`, `Periodic/DensityApprox.lean`, `Periodic/Poincare.lean`, `FixPoint/Schauder.lean` (`schauder_fixed_point` in finite dimensions and `schauder_banach` on compact convex subsets of Banach spaces).

### 2.4 Summary of What Remains to Build for Time-Dependent Existence

To reach the time-dependent existence theorems in GPV (Theorem 10.2 and Section 11.2) and GPSM 2015 / GPSM 2016 (Theorems `teo:intro1` and `teo:intro2`), the missing layers are:
1. **Bochner / Mixed-Norm Time-Space Infrastructure (`AnalysisBase/TimeSpaces`):** Mixed-norm spaces $L^r((0, T); L^p(\mathbb{T}^d))$ and $L^\infty((0, T); L^p(\mathbb{T}^d))$ on `cylinderMeasure d T`, their Hölder/interpolation inequalities (`lemma2sec10`, `lem:newint`, `lem:lem1sec84`), and the Aubin–Lions / Arzelà–Ascoli compactness bridges on $[0, T] \times \mathbb{T}^d$.
2. **Parabolic / Heat-Equation Foundations on $[0, T] \times \mathbb{T}^d$ (`PDEBase/Parabolic`):**
   - Classical parabolic maximum/comparison principle on $[0, T] \times \mathbb{T}^d$ (GPV Prop. 3.1, GPSM Prop. `plest`).
   - Heat kernel $\theta(t, x)$ on $\mathbb{T}^d$: positivity, unit mass, semigroup convolution, and $L^q(\mathbb{T}^d)$ decay $\|\theta(t, \cdot)\|_{L^q(\mathbb{T}^d)} \le C t^{-\frac{d}{2p}}$ for $\frac{1}{p} + \frac{1}{q} = 1$ (used in GPSM Prop. `imphc0`, Cor. `imphk`).
   - Maximal $L^r((0, T); L^p(\mathbb{T}^d))$ regularity for the linear heat equation $u_t + \Delta u = f$ on $[0, T] \times \mathbb{T}^d$ (GPV Lemma 3.21, GPSM 2015 Lemma `lrsqc2`, Cor. `freg`, Cor. `uregular`, Cor. `mregular`, Cor. `mholder`) and parabolic Morrey embedding $W^{2,1}_{\bar r}([0, T] \times \mathbb{T}^d) \hookrightarrow C^{0,\gamma}([0, T] \times \mathbb{T}^d)$.
3. **Fokker–Planck Regularity and Stability on $[0, T] \times \mathbb{T}^d$ (`PDEBase/FokkerPlanck`):**
   - Mass conservation, positivity preservation, and $\varphi$-entropy dissipation (`ent-prod`, `ent-prod2`).
   - $L^2$-stability and Gronwall bound for the difference of two Fokker–Planck solutions with different drifts (GPV Lemma 10.3).
   - Iterative $L^\infty_t L^r_x$ bounds from $\int_0^T \int_{\mathbb{T}^d} |\operatorname{div} b|^2 m$ (GPV Thm. 4.11, GPSM 2015 Thm. `em`, GPSM 2016 Thm. `emsupere`).
   - Polynomial drift bounds in $\|b\|_{L^r_t L^p_x}$ ($p < \infty$, GPV Prop. 4.17, GPSM 2015 Thm. `cpp2`) and in $\|b\|_{L^\infty}$ ($p = \infty$, GPV Cor. 4.21, GPSM 2016 Cor. `cpi1`).
4. **Hamilton–Jacobi Regularity and Nonlinear Adjoint Method (`PDEBase/HamiltonJacobi`):**
   - Stochastic Lax–Hopf / adjoint testing upper bound (`plb`) and heat-kernel $L^\infty$ upper bound (`imphc0`).
   - Gagliardo–Nirenberg slice interpolation $\|Du\|_{L^{2p}(\mathbb{T}^d)} \le C \|D^2 u\|_{L^p(\mathbb{T}^d)}^{1/2} \|u\|_{L^\infty(\mathbb{T}^d)}^{1/2}$ (GPV Prop. 3.20, GPSM 2015 Lemma `c91` & Thm. `c92`).
   - Adjoint method Lipschitz bounds: for the linear heat equation (GPV Thm. 5.11, GPSM 2015 Thm. `teo1sec13`), for irregular potentials $V \in L^\infty_t L^r_x$ with $r > d$ and superquadratic Hamiltonians (GPV Thm. 5.12 & Rem. 5.13, GPSM 2016 Thm. `uReg1` & `uReg1c`), and for the Hopf–Cole log-density equation (GPV Thm. 5.14, GPSM 2015 Thm. `mLip`).
5. **Coupled MFG Estimates, Regularized Fixed-Point Existence, and $\epsilon \to 0$ Limit (`MFG/Systems`, `MFG/Uniqueness`, `MFG/TimeDependentExistence`, and `Papers/GomesPimentelSanchezMorgado2015` & `2016`):**
   - First-order Lasry–Lions + convexity estimate (`pehm`) and second-order estimate (`elsoe1`, `mhjr`, `ctpt`) uniformly in $\epsilon \ge 0$.
   - Nonlocal regularized existence via Schauder's fixed-point theorem (GPV Theorem 10.2).
   - Subquadratic (`GPSM 2015`) and superquadratic (`GPSM 2016`) parameter-algebra lemmas (`techlemma`) and closed gradient loops (`teosec10`, `teo:sec12`).
   - Post-Lipschitz bootstrap (`firstreg`–`mLip`) and $\epsilon \to 0$ limit (`lemma01sec17`–`cor1sec17`).

---

## 3. Proposed Exact Lean 4 Statements for Group 1 (Compiled with `sorry`)

In accordance with Section 14 of `plan.md`, Group 1 works directly on the space-time cylinder `ℝ × UnitAddTorus (Fin d)` equipped with `cylinderMeasure d T` and `torusMeasure d` from `AnalysisBase.Sobolev.Cylinder` and `AnalysisBase.Sobolev.CylinderGreen`.

We propose **two new definitions** (explicitly flagged for owner approval):
1. `C2PeriodicCylinder d`: extends `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d` with `smooth_c2 : ContDiff ℝ 2 val`, providing `spaceGrad`, `spaceHessian`, and `spaceLaplacian` on `ℝ × UnitAddTorus (Fin d)`.
2. `ClassicalTimeDependentMFGSolution d T ε H DpH V F uT m0`: packages a classical solution pair `(u, m)` of the time-dependent second-order MFG system on `[0, T] × 𝕋^d`, parameterized by a general space-time coupling term `F : ℝ × UnitAddTorus (Fin d) → ℝ` so that every theorem in Group 1 applies **both** to the local system ($F(t, x) = g(m(t, x))$) and to the regularized nonlocal system ($F(t, x) = g_\delta(m(t, \cdot))(x) = (\eta_\delta * g(\eta_\delta * m(t, \cdot)))(x)$).

All declarations below have been verified to compile cleanly with `sorry` against the pinned Mathlib and `AnalysisBase.Sobolev.CylinderGreen` in `~/.gemini/antigravity/brain/e54d4dac-5617-4dbf-a8b8-4f281f4ac2a4/scratch/TimeDependentExistencePlanCheck.lean`:

```lean
/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderGreen

open MeasureTheory Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGreen
open scoped ENNReal ContDiff BigOperators

namespace MFG.TimeDependentExistence

noncomputable section

/-- NEW DEFINITION (flagged for owner approval):
A `C²` function on the space-time cylinder `ℝ × EuclideanSpace ℝ (Fin d)` that is `1`-periodic in
the spatial variables. Extends `C1PeriodicTest d` with second-order spatial derivatives and the
spatial Laplacian on `ℝ × UnitAddTorus (Fin d)`. -/
structure C2PeriodicCylinder (d : ℕ) extends C1PeriodicTest d where
  smooth_c2 : ContDiff ℝ 2 toFun

namespace C2PeriodicCylinder

variable {d : ℕ}

/-- Spatial gradient `D_x u (t, x) : Fin d → ℝ` at `z : ℝ × UnitAddTorus (Fin d)`. -/
def spaceGrad (u : C2PeriodicCylinder d) (z : ℝ × UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i => u.spaceDeriv i z

/-- Second-order spatial partial derivative `∂_{x_i} ∂_{x_j} u` on `ℝ × UnitAddTorus (Fin d)`. -/
def spaceHessian (u : C2PeriodicCylinder d) (i j : Fin d) :
    ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z =>
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => u.toFun (z.1, x))
        y (EuclideanSpace.single i (1 : ℝ)))
      (torusSection d z.2) (EuclideanSpace.single j (1 : ℝ))

/-- Spatial Laplacian `Δ_x u = ∑ i, ∂_{x_i}² u` on `ℝ × UnitAddTorus (Fin d)`. -/
def spaceLaplacian (u : C2PeriodicCylinder d) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => ∑ i : Fin d, u.spaceHessian i i z

end C2PeriodicCylinder

/-- NEW DEFINITION (flagged for owner approval):
A classical solution `(u, m)` of the time-dependent second-order mean-field game system on
`[0, T] × 𝕋^d` (GPV Eq. (1.1)–(1.2), p. 9, and Eq. (6.2)–(6.3), p. 61; GPSM 2015 Eq. (1)–(2),
ll. 220–235, and regularized system Eq. (3), ll. 292–297; GPSM 2016 Eq. (1)–(2), ll. 218–230,
and Eq. (4), ll. 425–430). -/
structure ClassicalTimeDependentMFGSolution (d : ℕ) (T ε : ℝ)
    (H : UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (DpH : UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (V F : ℝ × UnitAddTorus (Fin d) → ℝ)
    (uT m0 : UnitAddTorus (Fin d) → ℝ) where
  /-- Value function `u ∈ C²(ℝ × 𝕋^d)`. -/
  u : C2PeriodicCylinder d
  /-- Agent density `m ∈ C²(ℝ × 𝕋^d)`. -/
  m : C2PeriodicCylinder d
  /-- Pointwise Hamilton–Jacobi–Bellman equation on `[0, T] × 𝕋^d`. -/
  hjb_eq : ∀ t ∈ Icc 0 T, ∀ x : UnitAddTorus (Fin d),
    -u.timeDeriv (t, x) - ε * u.spaceLaplacian (t, x) +
      H x (u.spaceGrad (t, x)) + V (t, x) = F (t, x)
  /-- Slice-wise weak Fokker–Planck equation on `[0, T] × 𝕋^d` against every smooth periodic spatial
  test function `ψ : SmoothPeriodic d`. -/
  fp_weak : ∀ t ∈ Icc 0 T, ∀ ψ : SmoothPeriodic d,
    (∫ x, m.timeDeriv (t, x) * ψ.toTorus x ∂torusMeasure d) +
      ε * (∑ i : Fin d, ∫ x, m.spaceDeriv i (t, x) * ψ.derivToTorus i x ∂torusMeasure d) -
      (∑ i : Fin d, ∫ x, m.toCylinder (t, x) *
        DpH x (u.spaceGrad (t, x)) i * ψ.derivToTorus i x ∂torusMeasure d) = 0
  /-- Terminal condition `u(T, x) = uT(x)`. -/
  terminal_u : ∀ x : UnitAddTorus (Fin d), u.toCylinder (T, x) = uT x
  /-- Initial condition `m(0, x) = m0(x)`. -/
  initial_m : ∀ x : UnitAddTorus (Fin d), m.toCylinder (0, x) = m0 x
  /-- Strict positivity of `m` on `[0, T] × 𝕋^d`. -/
  m_pos : ∀ t ∈ Icc 0 T, ∀ x : UnitAddTorus (Fin d), 0 < m.toCylinder (t, x)
  /-- Probability normalization of the initial density `m0`. -/
  mass_m0 : ∫ x, m0 x ∂torusMeasure d = 1

/-- **Result 1.1 (Mass conservation for the Fokker–Planck equation, GPV Prop. 4.1, p. 35;
GPSM 2015 Section 7, l. 1014).**
For any classical solution of the time-dependent MFG system on `[0, T] × 𝕋^d`, the spatial integral
of the density `m(t, ·)` is equal to `1` at every time `t ∈ [0, T]`. -/
theorem fokkerPlanck_mass_conservation {d : ℕ} {T ε : ℝ} (hT : 0 ≤ T)
    {H : UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ}
    {DpH : UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ)}
    {V F : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT m0 : UnitAddTorus (Fin d) → ℝ}
    (sol : ClassicalTimeDependentMFGSolution d T ε H DpH V F uT m0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, sol.m.toCylinder (t, x) ∂torusMeasure d) = 1 := by
  sorry

/-- **Result 1.2a (General `φ`-entropy dissipation identity for the Fokker–Planck equation,
GPV Prop. 4.4 Eq. (4.6), p. 36; GPSM 2015 Prop. `ent-prod`, ll. 1033–1044 & Prop. `ent-prod2`,
ll. 2058–2068).**
For any `C²` function `φ : ℝ → ℝ` with first and second derivatives `φ'` and `φ''`, a classical
solution `m` of the Fokker–Planck equation satisfies the integrated entropy identity on
`[0, T] × 𝕋^d`. -/
theorem fokkerPlanck_phi_entropy_identity {d : ℕ} {T ε : ℝ} (hT : 0 ≤ T)
    {H : UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ}
    {DpH : UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ)}
    {V F : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT m0 : UnitAddTorus (Fin d) → ℝ}
    (sol : ClassicalTimeDependentMFGSolution d T ε H DpH V F uT m0)
    (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hφ''_cont : Continuous φ'') :
    (∫ x, φ (sol.m.toCylinder (T, x)) ∂torusMeasure d) -
      (∫ x, φ (m0 x) ∂torusMeasure d) +
      ε * (∑ i : Fin d, ∫ z, φ'' (sol.m.toCylinder z) *
        (sol.m.spaceDeriv i z) ^ 2 ∂cylinderMeasure d T) =
      ∑ i : Fin d, ∫ z, sol.m.toCylinder z * φ'' (sol.m.toCylinder z) *
        sol.m.spaceDeriv i z * DpH z.2 (sol.u.spaceGrad z) i ∂cylinderMeasure d T := by
  sorry

/-- **Result 1.2b (Shannon entropy and Fisher information bound for the Fokker–Planck equation,
GPV Cor. 4.7, p. 37; GPV Prop. 6.7, p. 64).**
For `ε = 1`, the terminal Shannon entropy `∫ m(T) ln m(T)` plus half the space-time Fisher
information `∫₀ᵀ ∫_{𝕋^d} |D_x m|² / (2 m)` is bounded by the initial Shannon entropy plus half the
kinetic drift energy `∫₀ᵀ ∫_{𝕋^d} m |D_p H|² / 2`. -/
theorem fokkerPlanck_shannon_entropy_bound {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {H : UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ}
    {DpH : UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ)}
    {V F : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT m0 : UnitAddTorus (Fin d) → ℝ}
    (sol : ClassicalTimeDependentMFGSolution d T 1 H DpH V F uT m0) :
    (∫ x, sol.m.toCylinder (T, x) * Real.log (sol.m.toCylinder (T, x)) ∂torusMeasure d) +
      (2 : ℝ)⁻¹ * (∑ i : Fin d, ∫ z, (sol.m.spaceDeriv i z) ^ 2 /
        sol.m.toCylinder z ∂cylinderMeasure d T) ≤
      (∫ x, m0 x * Real.log (m0 x) ∂torusMeasure d) +
        (2 : ℝ)⁻¹ * (∑ i : Fin d, ∫ z, sol.m.toCylinder z *
          (DpH z.2 (sol.u.spaceGrad z) i) ^ 2 ∂cylinderMeasure d T) := by
  sorry

/-- **Result 1.3a (Time-dependent first-order Lasry–Lions duality identity,
GPSM 2015 Prop. `pehm` proof, ll. 725–737; GPSM 2016 Prop. `pehm`, ll. 558–568;
cf. GPV Prop. 6.6, p. 63).**
Testing the Hamilton–Jacobi equation against `m` and the Fokker–Planck equation against `u` on
`[0, T] × 𝕋^d` cancels the diffusion terms `-ε Δ_x u` and `-ε Δ_x m` and yields the exact
first-order energy identity. -/
theorem timeDependent_first_order_duality_identity {d : ℕ} {T ε : ℝ} (hT : 0 ≤ T)
    {H : UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ}
    {DpH : UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ)}
    {V F : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT m0 : UnitAddTorus (Fin d) → ℝ}
    (sol : ClassicalTimeDependentMFGSolution d T ε H DpH V F uT m0) :
    (∫ z, ((∑ i : Fin d, DpH z.2 (sol.u.spaceGrad z) i * sol.u.spaceDeriv i z) -
        H z.2 (sol.u.spaceGrad z) - V z + F z) *
      sol.m.toCylinder z ∂cylinderMeasure d T) =
      (∫ x, sol.u.toCylinder (0, x) * m0 x ∂torusMeasure d) -
        (∫ x, uT x * sol.m.toCylinder (T, x) ∂torusMeasure d) := by
  sorry

/-- **Result 1.3b (Time-dependent first-order energy bound under Legendre coercivity,
GPSM 2015 Prop. `pehm`, ll. 713–737; GPSM 2016 Prop. `pehm`, ll. 558–568).**
Under Assumption A3 (`aele`: `D_p H(x, p) · p - H(x, p) ≥ c H(x, p) - C_L`), the space-time
integral `c ∫₀ᵀ ∫_{𝕋^d} H(x, D_x u) m + ∫₀ᵀ ∫_{𝕋^d} F m` is bounded in terms of `C_L T`,
`∫₀ᵀ ∫_{𝕋^d} V m`, and the initial-terminal pairing `∫ u(0) m0 - ∫ uT m(T)`. -/
theorem timeDependent_first_order_energy_bound {d : ℕ} {T ε c CL : ℝ} (hT : 0 ≤ T)
    {H : UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ}
    {DpH : UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ)}
    {V F : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT m0 : UnitAddTorus (Fin d) → ℝ}
    (sol : ClassicalTimeDependentMFGSolution d T ε H DpH V F uT m0)
    (hLegendre : ∀ x p,
      c * H x p - CL ≤ (∑ i : Fin d, DpH x p i * p i) - H x p) :
    c * (∫ z, H z.2 (sol.u.spaceGrad z) * sol.m.toCylinder z ∂cylinderMeasure d T) +
      (∫ z, F z * sol.m.toCylinder z ∂cylinderMeasure d T) ≤
      CL * T + (∫ z, V z * sol.m.toCylinder z ∂cylinderMeasure d T) +
        (∫ x, sol.u.toCylinder (0, x) * m0 x ∂torusMeasure d) -
        (∫ x, uT x * sol.m.toCylinder (T, x) ∂torusMeasure d) := by
  sorry

/-- **Result 1.4 (Classical Lasry–Lions uniqueness identity on the cylinder,
GPV Theorem 1.3, p. 13, Eq. (1.23)–(1.24); GPSM 2015 Thm. `teo:intro1`, ll. 275–279;
GPSM 2016 Thm. `teo:intro2`, l. 271).**
For any two classical solutions `(u₁, m₁)` and `(u₂, m₂)` sharing the same terminal value `uT` and
initial density `m0`, the cross-testing identity holds: the space-time coupling monotonicity
pairing plus the space-time Bregman divergence of `H` weighted by `m₁` and `m₂` vanishes. -/
theorem timeDependent_lasry_lions_uniqueness_identity {d : ℕ} {T ε : ℝ} (hT : 0 ≤ T)
    {H : UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ}
    {DpH : UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ)}
    {V F₁ F₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT m0 : UnitAddTorus (Fin d) → ℝ}
    (sol₁ : ClassicalTimeDependentMFGSolution d T ε H DpH V F₁ uT m0)
    (sol₂ : ClassicalTimeDependentMFGSolution d T ε H DpH V F₂ uT m0) :
    (∫ z, (F₁ z - F₂ z) *
        (sol₁.m.toCylinder z - sol₂.m.toCylinder z) ∂cylinderMeasure d T) +
      (∫ z,
        (sol₁.m.toCylinder z *
          (H z.2 (sol₂.u.spaceGrad z) - H z.2 (sol₁.u.spaceGrad z) -
            ∑ i : Fin d, DpH z.2 (sol₁.u.spaceGrad z) i *
              (sol₂.u.spaceDeriv i z - sol₁.u.spaceDeriv i z)) +
        sol₂.m.toCylinder z *
          (H z.2 (sol₁.u.spaceGrad z) - H z.2 (sol₂.u.spaceGrad z) -
            ∑ i : Fin d, DpH z.2 (sol₂.u.spaceGrad z) i *
              (sol₁.u.spaceDeriv i z - sol₂.u.spaceDeriv i z)))
        ∂cylinderMeasure d T) = 0 := by
  sorry

end

end MFG.TimeDependentExistence
```

---

## 4. Deliverable Groups (2 to 6 Results Each, Smallest Useful First)

Each group below has 3–6 results, is assigned to its target chapter in `book/structure.toml`, and lists its exact dependencies.

### Group 1: Classical Time-Dependent MFG Specification, First-Order Energy, Entropy Dissipation, and Classical Uniqueness
- **Target Chapters:** `MFG/Systems`, `PDEBase/FokkerPlanck`, `MFG/TimeDependentExistence`, `MFG/Uniqueness`
- **Dependencies:** `AnalysisBase/Sobolev/CylinderGreen.lean` (`green_c1`, `spatial_green_c1`), `AnalysisBase/Domains/TorusModel.lean`. Requires **zero** new PDE or Sobolev embedding theorems beyond existing cylinder Green identities.
- **Results (4 main theorems, 6 declarations total, exact Lean 4 statements in Section 3):**
  1. `fokkerPlanck_mass_conservation` (`PDEBase/FokkerPlanck`, GPV Prop. 4.1, p. 35; GPSM 2015 l. 1014): $\int_{\mathbb{T}^d} m(t, x)\,dx = 1$ for all $t \in [0, T]$.
  2. `fokkerPlanck_phi_entropy_identity` & `fokkerPlanck_shannon_entropy_bound` (`PDEBase/FokkerPlanck`, GPV Prop. 4.4 & Cor. 4.7, pp. 36–37; GPSM 2015 Prop. `ent-prod` l. 1033 & Prop. `ent-prod2` l. 2058): general $\varphi(m)$ dissipation identity and Shannon entropy / Fisher information bound $\int_{\mathbb{T}^d} m(T)\ln m(T) + \frac{1}{2}\int_0^T\int_{\mathbb{T}^d} |D_x m|^2 / m \le \int_{\mathbb{T}^d} m_0 \ln m_0 + \frac{1}{2}\int_0^T\int_{\mathbb{T}^d} m |D_p H|^2$.
  3. `timeDependent_first_order_duality_identity` & `timeDependent_first_order_energy_bound` (`MFG/TimeDependentExistence`, GPSM 2015 Prop. `pehm` ll. 713–737; GPSM 2016 Prop. `pehm` ll. 558–568; GPV Prop. 6.6, p. 63): cross-testing identity between HJB and FP on $[0, T] \times \mathbb{T}^d$ and Legendre coercivity bound.
  4. `timeDependent_lasry_lions_uniqueness_identity` (`MFG/Uniqueness`, GPV Thm. 1.3, p. 13; GPSM 2015 l. 275; GPSM 2016 l. 271): classical Lasry–Lions uniqueness identity on the cylinder.

### Group 2: Stochastic Lax–Hopf Adjoint Testing, Comparison Lower Bound, and Uniform First-Order Estimates for the Regularized System
- **Target Chapters:** `PDEBase/HamiltonJacobi`, `MFG/TimeDependentExistence`
- **Dependencies:** Group 1 + `AnalysisBase/Domains/PeriodicConvolution.lean` (`integral_mul_periodicConv_eq`, `eLpNorm_periodicConv_le`).
- **Results (5 results — shared by GPSM 2015 and GPSM 2016):**
  1. `hamiltonJacobi_adjoint_testing_upper_bound` (`PDEBase/HamiltonJacobi`, GPSM 2015 Prop. `plb` ll. 635–669; GPSM 2016 Prop. `plb` ll. 536–555; GPV Prop. 5.1–5.2, pp. 51–52): for any smooth drift $b$ and solution $\zeta$ of $\zeta_s + \operatorname{div}(b\zeta) = \Delta\zeta$ on $[t, T] \times \mathbb{T}^d$ with $\zeta(\cdot, t) = \zeta_0 \ge 0$, $\int_{\mathbb{T}^d} u(t)\zeta_0 \le \int_t^T \int_{\mathbb{T}^d} (L(y, b) + F)\zeta + \int_{\mathbb{T}^d} u_T \zeta(T)$, with equality when $b = -D_p H(x, Du)$.
  2. `hamiltonJacobi_mean_initial_upper_bound` (`PDEBase/HamiltonJacobi`, GPSM 2015 Cor. `etreze`–`ecatorze` ll. 678–700): setting $b = 0$ and $\zeta_0 = m_0$ (resp. $\zeta_0 = 1$) bounds $\int_{\mathbb{T}^d} u(0)m_0$ and $\int_{\mathbb{T}^d} u(0)$.
  3. `regularized_first_order_convexity_bound` (`MFG/TimeDependentExistence`, GPSM 2015 Prop. `pehm` ll. 713–763 & Cor. `capu` ll. 791–798; GPSM 2016 Prop. `pehm` ll. 558–568; GPV `§11.2` p. 96): using symmetry of $\eta_\epsilon$ and convexity $g(\eta_\epsilon * m^\epsilon)\eta_\epsilon * (\mu - m^\epsilon) \le G(\eta_\epsilon * \mu) - G(\eta_\epsilon * m^\epsilon)$, derives $\int_0^T \int_{\mathbb{T}^d} (c H(x, Du^\epsilon) m^\epsilon + (\eta_\epsilon * m^\epsilon)^{\alpha+1}) \le C$ uniformly in $\epsilon$.
  4. `hamiltonJacobi_comparison_lower_bound` (`PDEBase/HamiltonJacobi`, GPV Prop. 3.1 p. 19 & Prop. 6.2 p. 62; GPSM 2015 Prop. `plest` ll. 810–825): classical parabolic minimum principle on $[0, T] \times \mathbb{T}^d$ giving $u^\epsilon(t, x) \ge \min u_T - (T - t)\max_x H(x, 0)$ when $F \ge 0$.
  5. `hamiltonJacobi_L1_energy_and_initial_L1_bound` (`MFG/TimeDependentExistence`, GPSM 2015 Prop. `P41` ll. 846–865 & Cor. `c4p1` ll. 877–898): integrating the HJB equation over $[0, T] \times \mathbb{T}^d$ and combining with `plest` yields $\int_0^T \int_{\mathbb{T}^d} H(x, Du^\epsilon) \le C + \operatorname{osc} u_T$ and $\|u^\epsilon(0, \cdot)\|_{L^1(\mathbb{T}^d)} \le C + 3\|u_T\|_{L^\infty(\mathbb{T}^d)}$.

### Group 3: Time-Dependent Second-Order Estimate and Weighted Drift-Divergence Bounds
- **Target Chapters:** `MFG/TimeDependentExistence`
- **Dependencies:** Group 2 + spatial Bochner identity on $\mathbb{T}^d$ (`StationaryExistencePlan` Group 4) + `AnalysisBase/Sobolev/TorusPoincare.lean`.
- **Results (4 results — shared by GPSM 2015 and GPSM 2016):**
  1. `timeDependent_second_order_identity` (`MFG/TimeDependentExistence`, GPV Prop. 6.10 proof, p. 65; GPSM 2015 Prop. `elsoe1` proof, ll. 925–951; GPV `§11.2` Eq. (11.3), p. 97): differentiating HJB by $\Delta_x$, testing against $m^\epsilon$, and using symmetry of $\eta_\epsilon$.
  2. `timeDependent_second_order_bound` (`MFG/TimeDependentExistence`, GPSM 2015 Prop. `elsoe1` ll. 911–962; GPSM 2016 Prop. `elsoe1` ll. 570–580; GPV Prop. 6.10, p. 65): under Assumption A5 (`strong`), bounds $\int_0^T \int_{\mathbb{T}^d} g'(\eta_\epsilon * m^\epsilon)|D_x(\eta_\epsilon * m^\epsilon)|^2 + \int_0^T \int_{\mathbb{T}^d} \operatorname{tr}(D^2_{pp} H (D^2_{xx} u^\epsilon)^2) m^\epsilon \le C$ uniformly in $\epsilon$.
  3. `regularized_density_sobolev_time_integral_bound` (`MFG/TimeDependentExistence`, GPSM 2015 Cor. `mhjr` ll. 973–984; GPSM 2016 Cor. `mhjr` ll. 583–589): slice-wise Sobolev embedding on $\mathbb{T}^d$ applied to $(\eta_\epsilon * m^\epsilon)^{(\alpha+1)/2}$ yields $\int_0^T \|\eta_\epsilon * m^\epsilon\|_{L^{\frac{2^*}{2}(\alpha+1)}(\mathbb{T}^d)}^{\alpha+1}\,dt \le C$.
  4. `weighted_drift_divergence_L2_bound` (`MFG/TimeDependentExistence`, GPSM 2015 Cor. `ctpt` ll. 989–1007; GPSM 2016 Eq. `(magic)` ll. 406–409 & `(key-supere)` ll. 632–639): pointwise bound on $|\operatorname{div}(D_p H(x, Du^\epsilon))|^2$ under A9 (`asbdpph` in 2015; `aspdpph` in 2016) and the resulting space-time integral bound $\int_0^T \int_{\mathbb{T}^d} |\operatorname{div} D_p H|^2 m^\epsilon \le C$ (in 2015) and $\int_{\mathbb{T}^d} \operatorname{div}(D_p H) m^{\beta+1}$ interpolation bound (in 2016).

### Group 4: Iterative $L^\infty_t L^r_x$ Regularity of the Fokker–Planck Equation from the Second-Order Estimate
- **Target Chapters:** `PDEBase/FokkerPlanck`, `MFG/TimeDependentExistence`
- **Dependencies:** Group 3 + spatial Sobolev/Gagliardo–Nirenberg embedding on $\mathbb{T}^d$ (GPV Prop. 4.10, p. 38).
- **Results (4 results — parallel between GPSM 2015 and GPSM 2016):**
  1. `fokkerPlanck_power_entropy_identity` (`PDEBase/FokkerPlanck`, GPV Eq. (4.15), p. 40; GPSM 2015 Eq. `(igm-eq2)`, ll. 1115–1120): specializing `fokkerPlanck_phi_entropy_identity` to $\varphi(z) = z^{\beta+1}$ ($\beta > 0$) on $[0, \tau] \times \mathbb{T}^d$.
  2. `fokkerPlanck_iterative_Lr_bound_subquadratic` (`PDEBase/FokkerPlanck` / `MFG/TimeDependentExistence`, GPV Thm. 4.11, pp. 39–41; GPSM 2015 Thm. `em`, ll. 1055–1173): geometric recurrence $\beta_{n+1} = \frac{2}{d}(\beta_n + 1) \to \frac{2}{d-2}$ gives $\|m^\epsilon\|_{L^\infty(0, T; L^r(\mathbb{T}^d))} \le C_r$ for all $1 \le r < \frac{d}{d-2}$ ($d > 2$) and all $1 \le r < \infty$ ($d = 2$).
  3. `fokkerPlanck_singular_power_gradient_bound` (`MFG/TimeDependentExistence`, GPSM 2015 Cor. `DmaL2`, ll. 1176–1199): for $-\frac{1}{2} \le \beta \le 0$, $\int_0^T \int_{\mathbb{T}^d} (m^\epsilon)^{\beta-1} |D_x m^\epsilon|^2 \le C$.
  4. `fokkerPlanck_iterative_Lr_bound_superquadratic` (`MFG/TimeDependentExistence`, GPSM 2016 Thm. `emsupere`, ll. 611–743): geometric recurrence $\beta_{n+1} = \frac{2}{d(1+\mu)}(\beta_n + 1) \to \frac{2}{d(1+\mu)-2}$ gives $\|m^\epsilon\|_{L^\infty(0, T; L^r(\mathbb{T}^d))} \le C_r$ for all $1 \le r < \frac{d(1+\mu)}{d(1+\mu)-2}$ ($d > 2$) and $1 \le r < 1 + \frac{1}{\mu}$ ($d = 2$).

### Group 5: Mixed-Norm Spaces $L^r(0, T; L^p(\mathbb{T}^d))$ and Polynomial Drift Estimates for the Fokker–Planck Equation ($p < \infty$ and $p = \infty$)
- **Target Chapters:** `AnalysisBase/TimeSpaces`, `PDEBase/FokkerPlanck`
- **Dependencies:** Group 4 + `AnalysisBase/Lp/Holder.lean` + `AnalysisBase/Lp/MinkowskiIntegral.lean`.
- **Results (5 results — covers both GPSM 2015 Section 7.2 and GPSM 2016 Sections 4.2–4.3):**
  1. `MixedLpNorm` & `mixedLp_holder_interpolation` (`AnalysisBase/TimeSpaces`): mixed Bochner/slice norm $\|f\|_{L^r(0, T; L^p(\mathbb{T}^d))}$ on `cylinderMeasure d T` and mixed-norm Hölder interpolation (`lemma2sec10` l. 1689, `lem:newint` l. 1745, `lem:lem1sec84` l. 900).
  2. `fokkerPlanck_power_time_deriv_le_Lp_drift` (`PDEBase/FokkerPlanck`, GPV Prop. 4.12 & Lem. 4.14 & Prop. 4.15, pp. 41–43; GPSM 2015 Lem. `lpp1`–`lpp4` & Prop. `ppp1`–`ppp2`, ll. 1231–1391): for $p > d/2$, $\frac{1}{p} + \frac{1}{q} = 1$, $\beta_{n+1} = \theta \beta_n$, $\kappa = \frac{d+2q-dq}{q[(\theta-1)d+2]}$, and $r = 1/\kappa$, $\frac{d}{dt}\int_{\mathbb{T}^d} (m^\epsilon)^{\beta_{n+1}} \le C + C \||D_p H|^2\|_{L^p(\mathbb{T}^d)}^r (\int_{\mathbb{T}^d} (m^\epsilon)^{\beta_n})^\theta$.
  3. `fokkerPlanck_polynomial_drift_bound_Lp` (`PDEBase/FokkerPlanck`, GPV Prop. 4.17, pp. 43–44; GPSM 2015 Thm. `cpp2`, ll. 302–318, 1394–1435): by induction on $n$, $\sup_{\tau \in [0, T]} \int_{\mathbb{T}^d} (m^\epsilon)^{\beta_n}(\tau, x)\,dx \le C + C \||D_p H|^2\|_{L^r(0, T; L^p(\mathbb{T}^d))}^{r_n}$ with $r_n = r \frac{\theta^n - 1}{\theta - 1}$.
  4. `fokkerPlanck_polynomial_drift_bound_Linfty` (`PDEBase/FokkerPlanck`, GPV Lem. 4.18–Cor. 4.21, pp. 44–46; GPSM 2016 Lem. `lpi1`–`lpi3`, Prop. `ppi1`–`ppi2`, Cor. `cpi1`, ll. 753–882): for $p = \infty$, $\beta_1 = \theta \beta_0$, and $r_\theta = \frac{1}{\kappa} = \frac{d(\theta-1)+2}{2}$, $\sup_{\tau \in [0, T]} \int_{\mathbb{T}^d} (m^\epsilon)^{\beta_1}(\tau, x)\,dx \le C + C \||D_p H|^2\|_{L^\infty([0, T] \times \mathbb{T}^d)}^{r_\theta}$.
  5. `regularized_coupling_interpolated_bound_superquadratic` (`MFG/TimeDependentExistence`, GPSM 2016 Lem. `lem:lem1sec84` & Thm. `cor:cor2sec84`, ll. 438–455, 888–920): interpolating `emsupere` and `cpi1` yields $\|g_\epsilon(m^\epsilon)\|_{L^\infty(0, T; L^p(\mathbb{T}^d))} \le C + C \|Du^\epsilon\|_{L^\infty(0, T; L^\infty(\mathbb{T}^d))}^{\frac{(2+2\mu) r_\theta \upsilon \alpha}{\theta \beta_0}}$.

### Group 6: Periodic Heat Kernel $L^q$ Decay and $L^\infty$ Upper Bounds for the Hamilton–Jacobi Equation
- **Target Chapters:** `PDEBase/Parabolic`, `PDEBase/HamiltonJacobi`
- **Dependencies:** Group 2 + Group 5 + Fourier/heat kernel on $\mathbb{T}^d$ (`TORUS-FOURIER-SOBOLEV`).
- **Results (3 results — shared by GPSM 2015 Section 8 and GPSM 2016 Section 5):**
  1. `periodicHeatKernel_norm_Lq_le` (`PDEBase/Parabolic`, GPSM 2015 l. 1491; GPSM 2016 l. 952): the fundamental solution $\theta(t, x)$ of the heat equation on $\mathbb{T}^d$ is positive, has unit integral, solves $\partial_t \theta = \Delta_x \theta$, and satisfies $\|\theta(t, \cdot)\|_{L^q(\mathbb{T}^d)} \le C t^{-\frac{d}{2p}}$ for $t \in (0, T]$ where $\frac{1}{p} + \frac{1}{q} = 1$.
  2. `hamiltonJacobi_Linfty_bound_of_Linfty_Lp` (`PDEBase/HamiltonJacobi`, GPSM 2015 Prop. `imphc0` first part & Cor. `imphc`, ll. 1455–1536; GPSM 2016 Lem. `imphc0`, ll. 460–472, 936–973; GPV Rem. 3.16, p. 29): for $p > d/2$, $\|u^\epsilon\|_{L^\infty([0, T] \times \mathbb{T}^d)} \le C + C \|g_\epsilon(m^\epsilon)\|_{L^\infty(0, T; L^p(\mathbb{T}^d))}$.
  3. `hamiltonJacobi_Linfty_bound_of_Lr_Lp` (`PDEBase/HamiltonJacobi`, GPSM 2015 Prop. `imphc0` second part, Cor. `imphc2` & Lem. `l8421`, ll. 320–328, 1465–1554; GPV Prop. 3.15, p. 28): for $a, b > 1$ with $\frac{b(a-1)}{a} > \frac{d}{2}$, $\|u^\epsilon\|_{L^\infty([0, T] \times \mathbb{T}^d)} \le C + C \|g_\epsilon(m^\epsilon)\|_{L^a(0, T; L^b(\mathbb{T}^d))}$.

### Group 7: Subquadratic Parabolic Sobolev Regularity, Gagliardo–Nirenberg Interpolation, and the Subquadratic Gradient Loop (`GPSM 2015` Sections 9–10)
- **Target Chapters:** `PDEBase/Parabolic`, `PDEBase/HamiltonJacobi`, `Papers/GomesPimentelSanchezMorgado2015`
- **Dependencies:** Group 5 + Group 6.
- **Results (6 results — specific to GPSM 2015 and GPV Chapter 8.1):**
  1. `torus_gagliardo_nirenberg_grad_L2p` (`AnalysisBase/Sobolev` / `PDEBase/HamiltonJacobi`, GPV Prop. 3.20, p. 31; GPSM 2015 Lem. `c91`, ll. 1588–1596): for $u \in W^{2,p}(\mathbb{T}^d)$ and $1 < \gamma \le 2$, $\|Du\|_{L^{\gamma p}(\mathbb{T}^d)} \le C \|D^2 u\|_{L^p(\mathbb{T}^d)}^{1/2} \|u\|_{L^\infty(\mathbb{T}^d)}^{1/2}$.
  2. `parabolic_maximal_Lr_Lp_regularity` (`PDEBase/Parabolic`, GPV Lemma 3.21, p. 32; GPSM 2015 Lemma `lrsqc2`, ll. 1598–1608): for $1 < p, r < \infty$, any solution of $-u_t - \Delta u = f$ on $[0, T] \times \mathbb{T}^d$ with terminal data $u(T) = u_T \in C^\infty(\mathbb{T}^d)$ satisfies $\|u_t\|_{L^r(0,T; L^p(\mathbb{T}^d))} + \|D^2_{xx} u\|_{L^r(0,T; L^p(\mathbb{T}^d))} \le C (\|f\|_{L^r(0,T; L^p(\mathbb{T}^d))} + \|u_T\|_{W^{2,p}(\mathbb{T}^d)})$.
  3. `subquadratic_hessian_Lr_Lp_bound` (`PDEBase/HamiltonJacobi`, GPV Prop. 3.22 & Thm. 3.23, p. 32; GPSM 2015 Lem. `lrsqc3` & Thm. `c92`, ll. 332–337, 1610–1660): for $1 < \gamma < 2$, $\|D^2_{xx} u^\epsilon\|_{L^r(0,T; L^p(\mathbb{T}^d))} \le c \|g_\epsilon(m^\epsilon)\|_{L^r(0,T; L^p(\mathbb{T}^d))} + c \|u^\epsilon\|_{L^\infty([0,T]\times\mathbb{T}^d)}^{\frac{\gamma}{2-\gamma}} + C$.
  4. `subquadratic_model_loop_gpv` (`MFG/TimeDependentExistence`, GPV Thm. 8.1, pp. 79–80): self-contained single-step loop for $0 < \alpha < \frac{2-\gamma}{2d(\gamma-1)}$ proving $\|m\|_{L^s} + \|Du\|_{L^s} \le C_s$ for all $1 < s < \infty$ without computer algebra.
  5. `subquadratic_double_interpolation_loop` (`Papers/GomesPimentelSanchezMorgado2015`, GPSM 2015 Lem. `lemma2sec10`–`lemma3sec10`, Cor. `cor1sec10`–`cor2sec10`, ll. 1664–1874): combines `mhjr`, `cpp2`, `imphc0`, and `c92` to derive the sublinear power inequality for $\|Du^\epsilon\|_{L^F(0,T; L^G(\mathbb{T}^d))}$.
  6. `subquadratic_parameter_feasibility_and_Lp_bounds` (`Papers/GomesPimentelSanchezMorgado2015`, GPSM 2015 Lem. `techlemma` ll. 516–533, Lem. `lemma4sec10` l. 1876, Thm. `teosec10` l. 1907, Cor. `sec10final` l. 1924): for $0 < \alpha < \alpha_{\gamma, d}$, closes the inequality to give uniform bounds on $\|m^\epsilon\|_{L^\infty(0,T; L^\beta(\mathbb{T}^d))}$, $\|Du^\epsilon\|_{L^r(0,T; L^p(\mathbb{T}^d))}$, and $\|D^2_{xx} u^\epsilon\|_{L^r(0,T; L^p(\mathbb{T}^d))}$ for all $1 < \beta, p, r < \infty$.

### Group 8: The Nonlinear Adjoint Method and Superquadratic Lipschitz Regularity (`GPSM 2015` Section 10 & `GPSM 2016` Sections 6–7)
- **Target Chapters:** `PDEBase/HamiltonJacobi`, `MFG/TimeDependentExistence`, `Papers/GomesPimentelSanchezMorgado2016`
- **Dependencies:** Group 5 + Group 6.
- **Results (5 results — covers both linear heat-adjoint and nonlinear drift-adjoint Lipschitz bounds):**
  1. `adjoint_singular_power_gradient_bound` (`PDEBase/FokkerPlanck`, GPV Prop. 4.8, pp. 37–38; GPSM 2015 Eq. `(blabla)` ll. 1970–1985; GPSM 2016 Prop. `pram1` ll. 1091–1141): for $0 < \nu < 1$ and a regularized/smooth approximation $\rho$ of the adjoint equation $\rho_t - \Delta\rho - \operatorname{div}(b\rho) = 0$ on $[\tau, T] \times \mathbb{T}^d$ with $\rho(\tau) = \eta_\delta(\cdot - x_0)$, bounds $\int_\tau^T \int_{\mathbb{T}^d} |D(\rho^{\nu/2})|^2\,dx\,dt$ and the Sobolev interpolated norm $\|\rho^{1-\nu/2}\|_{L^2(\tau, T; L^b(\mathbb{T}^d))}$.
  2. `heat_equation_lipschitz_of_La_rhs` (`PDEBase/Parabolic` / `PDEBase/HamiltonJacobi`, GPV Thm. 5.11, pp. 55–56; GPSM 2015 Thm. `teo1sec13`, ll. 1946–2045): if $u_t + \Delta u = f$ on $[0, T] \times \mathbb{T}^d$ with $u(T) = \psi \in W^{1,\infty}(\mathbb{T}^d)$ and $f \in L^a([0, T] \times \mathbb{T}^d)$ for $a > d + 2$, then $\|Du\|_{L^\infty([0, T] \times \mathbb{T}^d)} \le \|\psi\|_{W^{1,\infty}} + C \|f\|_{L^a}$. Applied to Corollary `sec10final`, this gives $\|Du^\epsilon\|_{L^\infty} \le C$ in GPSM 2015.
  3. `superquadratic_adjoint_lipschitz_estimate` (`PDEBase/HamiltonJacobi` / `Papers/GomesPimentelSanchezMorgado2016`, GPV Thm. 5.12 & Rem. 5.13, pp. 57–58; GPSM 2016 Cor. `cram11`–`cram12`, Prop. `pram1`, Thm. `uReg1` & Thm. `uReg1c`, ll. 477–487, 1026–1238): for $p > d$, $\|Du^\epsilon\|_{L^\infty([0,T]\times\mathbb{T}^d)} \le C + C \|g_\epsilon(m^\epsilon)\|_{L^\infty(0,T; L^p(\mathbb{T}^d))}^{\frac{1}{1-\mu}} (1 + \|u^\epsilon\|_{L^\infty([0,T]\times\mathbb{T}^d)}^{\frac{1}{1-\mu}})$.
  4. `superquadratic_parameter_feasibility` (`Papers/GomesPimentelSanchezMorgado2016`, GPSM 2016 Lemma `techlemma`, ll. 1304–1379): explicit 3-case algebraic proof (`w ≤ 2-M`, `2-M < w ≤ M`, `M < w < 2`) that for $0 \le \mu < 1$, $d > 2$, and $0 < \alpha < \frac{2}{d(1+\mu)-2}$, there exist parameters $\beta_0, \theta, \tilde\theta, \upsilon, \tilde\upsilon$ with $p > d$, $\tilde p > d/2$, and $\frac{2(1+\mu)\alpha}{(1-\mu)\beta_0}(\frac{r\upsilon}{\theta} + \frac{\tilde r\tilde\upsilon}{\tilde\theta}) < 1$.
  5. `superquadratic_uniform_lipschitz_bound` (`Papers/GomesPimentelSanchezMorgado2016`, GPSM 2016 Lem. `lem:lem1sec12`, Prop. `teo:teo1sec12`, Thm. `teo:sec12`, ll. 497–501, 1244–1301, 1383–1387; cf. GPV Thm. 8.3, p. 81): combines `cor:cor2sec84`, `imphc0`, `uReg1c`, and `techlemma` to establish $\|Du^\epsilon\|_{L^\infty([0, T] \times \mathbb{T}^d)} \le C$ uniformly in $\epsilon$.

### Group 9: Shared Post-Lipschitz Higher-Order Bootstrap and Hopf–Cole Density Bounds (`GPSM 2015` Sections 11–12 & `GPSM 2016` Theorem `teo:intro2`)
- **Target Chapters:** `MFG/TimeDependentExistence`
- **Dependencies:** Group 8 (`\|Du^\epsilon\|_{L^\infty} \le C`) + Group 7 (`parabolic_maximal_Lr_Lp_regularity`).
- **Results (5 results — 100% shared between GPSM 2015 and GPSM 2016):**
  1. `postLipschitz_fokkerPlanck_Lp_and_power_grad_bounds` (`MFG/TimeDependentExistence`, GPSM 2015 Prop. `firstreg`, ll. 2078–2159): once $\|Du^\epsilon\|_{L^\infty} \le C$, $|D_p H(x, Du^\epsilon)| \le C$, so for $\delta \in \{0, \epsilon\}$ and every $\beta > 0$, $\eta_\delta * m^\epsilon \in L^\infty(0, T; L^\beta(\mathbb{T}^d))$, $D_x((\eta_\delta * m^\epsilon)^\beta) \in L^2([0, T] \times \mathbb{T}^d)$, and $D_x \ln(\eta_\delta * m^\epsilon) \in L^2([0, T] \times \mathbb{T}^d)$ uniformly in $\epsilon, \delta$.
  2. `postLipschitz_u_W2r_and_W32_bounds` (`MFG/TimeDependentExistence`, GPSM 2015 Cor. `freg` & Cor. `uregular`, ll. 2161–2200): parabolic regularity gives $D^2_{xx} u^\epsilon, u^\epsilon_t \in L^r([0, T] \times \mathbb{T}^d)$ for all $r < \infty$, and $D^3_{xxx} u^\epsilon, D^2_{xt} u^\epsilon \in L^2([0, T] \times \mathbb{T}^d)$, $D^2_{xx} u^\epsilon \in L^\infty(0, T; L^2(\mathbb{T}^d))$ uniformly in $\epsilon$.
  3. `postLipschitz_m_W2r_holder_and_W32_bounds` (`MFG/TimeDependentExistence`, GPSM 2015 Cor. `mregular`, Cor. `mholder`, Cor. `m+regular`, ll. 2202–2334): $\operatorname{div}(D_p H(x, Du^\epsilon)) \in L^r$, so $D^2_{xx} m^\epsilon, m^\epsilon_t \in L^2$, and finite induction $\beta_{n+1} = (1 + \frac{2}{d})\beta_n$ yields $\bar r > d + 2$ with $D_x m^\epsilon, D^2_{xx} m^\epsilon, m^\epsilon_t \in L^{\bar r}([0, T] \times \mathbb{T}^d)$, $m^\epsilon \in C^{0, \gamma}([0, T] \times \mathbb{T}^d)$, and $D^3_{xxx} m^\epsilon, D^2_{xt} m^\epsilon \in L^2([0, T] \times \mathbb{T}^d)$ uniformly in $\epsilon$.
  4. `hopfCole_log_density_adjoint_bounds` (`MFG/TimeDependentExistence`, GPSM 2015 Cor. `imphk`, Prop. `7z`, Cor. `c8p`, Prop. `p8p3`, Cor. `cor:cor153`, Prop. `prop:prop153`, Cor. `c8p14`, ll. 2376–2548): for $w^\epsilon = \ln m^\epsilon$ solving $w_t = \operatorname{div}(D_p H) + D_p H \cdot Dw + |Dw|^2 + \Delta w$ and its adjoint $\rho$, proves uniform bounds on $\|\rho\|_{L^2_t L^q_x}$, $\int_0^t \int_{\mathbb{T}^d} |Dw^\epsilon|^2 \rho$, and $\|D(\rho^{\nu/2})\|_{L^2_{t,x}}$.
  5. `hopfCole_log_density_lipschitz` (`MFG/TimeDependentExistence`, GPV Thm. 5.14, p. 58; GPSM 2015 Thm. `mLip`, ll. 2550–2599): proves $\|D_x \ln m^\epsilon\|_{L^\infty([0, T] \times \mathbb{T}^d)} \le C$ and $0 < c_0 \le m^\epsilon(t, x) \le C_0$ uniformly in $\epsilon$.

### Group 10: Nonlocal Regularized Existence (`GPV` Theorem 10.2) and Passage to the Limit $\epsilon \to 0$ (`GPSM 2015` Theorem `teo:intro1` & `GPSM 2016` Theorem `teo:intro2`)
- **Target Chapters:** `MFG/TimeDependentExistence`, `Papers/GomesPimentelSanchezMorgado2015`, `Papers/GomesPimentelSanchezMorgado2016`
- **Dependencies:** Group 9 + `AnalysisBase/FixedPoints` (Schauder fixed-point theorem) + `Mathlib/Analysis/ODE/Gronwall.lean` + `Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean` + `CYLINDER-RELLICH`.
- **Results (5 results):**
  1. `fokkerPlanck_L2_stability_gronwall` (`PDEBase/FokkerPlanck` / `MFG/TimeDependentExistence`, GPV Lemma 10.3, pp. 93–94): for two Fokker–Planck solutions $\tilde m_1, \tilde m_2$ with bounded drifts $b_1, b_2$, $w = \tilde m_1 - \tilde m_2$ satisfies $\frac{d}{dt}\|w(t)\|_{L^2(\mathbb{T}^d)}^2 \le C \|b_1\|_{L^\infty}^2 \|w(t)\|_{L^2(\mathbb{T}^d)}^2 + C \|\tilde m_2(b_1 - b_2)\|_{L^2(\mathbb{T}^d)}^2$, so Gronwall's inequality gives continuity of $\Phi : C([0, T]; L^2(\mathbb{T}^d)) \to C([0, T]; L^2(\mathbb{T}^d))$.
  2. `nonlocal_second_order_mfg_existence` (`MFG/TimeDependentExistence`, GPV Prop. 10.4 & Thm. 10.2, pp. 93–94; GPSM 2015 Eq. `(eq:smfg)` l. 298; GPSM 2016 Eq. `(eq:smfg)` l. 431): Arzelà–Ascoli compactness of $\Phi(C([0, T]; L^2(\mathbb{T}^d)))$ and Schauder's fixed-point theorem give existence of a smooth solution $(u^\epsilon, m^\epsilon)$ to the $\epsilon$-regularized MFG system for each $\epsilon > 0$.
  3. `regularized_mfg_holder_and_grad_compactness` (`MFG/TimeDependentExistence`, GPSM 2015 Lem. `lemma01sec17`, Lem. `lemma1sec17`, Cor. `cor1sec17`, ll. 2605–2644): from the uniform bounds of Group 9, $(u^\epsilon, m^\epsilon)$ has a subsequence converging in $C^{0,\gamma}([0, T] \times \mathbb{T}^d)$ with $Du^{\epsilon_k} \to Du$ strongly in $L^2([0, T] \times \mathbb{T}^d)$ and a.e., and $(u, m)$ solves the local MFG system with $u, m \in \bigcap_{k, p} W^{k, p}([0, T] \times \mathbb{T}^d) = C^\infty([0, T] \times \mathbb{T}^d)$.
  4. `timeDependent_mfg_existence_unique_subquadratic` (`Papers/GomesPimentelSanchezMorgado2015`, GPSM 2015 Thm. `teo:intro1`, ll. 272–277, 2648–2669): existence and uniqueness of a smooth positive solution $(u, m)$ under Assumptions A1–A10 of GPSM 2015 ($1 + \frac{1}{d+1} < \gamma < 2$, $0 < \alpha < \alpha_{\gamma, d}$).
  5. `timeDependent_mfg_existence_unique_superquadratic` (`Papers/GomesPimentelSanchezMorgado2016`, GPSM 2016 Thm. `teo:intro2`, ll. 267–269, 505–524): existence and uniqueness of a smooth positive solution $(u, m)$ under Assumptions A1–A10 of GPSM 2016 ($\gamma = 2 + \mu$, $0 < \mu < 1$, $0 < \alpha < \frac{2}{d(1+\mu)-2}$).

---

## 5. Imprecisions and Technical Points in the Sources (Flagged Neutrally for the Owner)

During our line-by-line review of `GomesPimentelVoskanyan2016.pdf`, `cpde_final.tex` (GPSM 2015), and `super-April2015.tex` (GPSM 2016), we noted the following minor imprecisions and technical conventions that require explicit care when writing Lean 4 specifications:

1. **Missing constant and terminal-data norm in GPSM 2015 Lemma `lrsqc2` (`cpde_final.tex`, ll. 1598–1605; cf. GPV Lemma 3.21, p. 32):**
   - Lemma `lrsqc2` writes $\|u^\epsilon_t\|_{L^r(0,T;L^p(\mathbb{T}^d))}, \|D^2 u^\epsilon\|_{L^r(0,T;L^p(\mathbb{T}^d))} \le \|g_\epsilon(m^\epsilon)\|_{L^r(0,T;L^p(\mathbb{T}^d))} + \|H\|_{L^r(0,T;L^p(\mathbb{T}^d))}$ without a multiplicative constant $C_{p,r}$ or an additive inhomogeneous terminal-data term $C \|u_0\|_{W^{2,p}(\mathbb{T}^d)}$ (and similarly for $\|Du^\epsilon\|_{L^\infty([0,T];L^2(\mathbb{T}^d))}$).
   - Note that the immediately following Theorem `c92` (`cpde_final.tex`, l. 336 and l. 1657) restores both the multiplicative constant $c$ and the additive constant $+ C$ (which absorbs $\|u_0\|_{W^{2,p}(\mathbb{T}^d)}$ since $u_0 \in C^\infty(\mathbb{T}^d)$ is fixed). In Lean, `lrsqc2` should include the multiplicative constant $C > 0$ and the additive $+ C$ (or explicit $\|u_T\|_{W^{2,p}}$) from the outset.

2. **Exponent typo in the proof of GPSM 2015 Corollary `cor2sec10` (`cpde_final.tex`, l. 1869):**
   - In the proof of Corollary `cor2sec10`, the intermediate display on l. 1869 writes $(2 + 2\zeta - \zeta\gamma)$ in the numerator of the exponent of $\|Du^\epsilon\|_{L^F L^G}$, whereas the statement of Corollary `cor2sec10` (l. 1856) and Lemma `lemma4sec10` (l. 1888, l. 1892) write $(4\zeta - \gamma\zeta)$.
   - Tracing from Lemma `lemma3sec10` (l. 1788), where the exponent of $\|g_\epsilon\|$ is $\frac{\zeta}{2-\gamma} + \frac{\zeta}{2} = \frac{\zeta(4-\gamma)}{2(2-\gamma)}$, multiplying by $2(1-\lambda)(\gamma-1)$ from Lemma `lemma03sec10` (l. 1753) cancels the factor of $2$ and gives $\frac{(1-\lambda)(\gamma-1)(4\zeta - \gamma\zeta)}{2-\gamma}$. Thus the statement of `cor2sec10` (l. 1856) and `lemma4sec10` (l. 1892) is the algebraically correct one, and l. 1869 is a local typo in the proof display.

3. **Anisotropic vs. isotropic Morrey exponent in GPSM 2015 Corollary `mholder` (`cpde_final.tex`, ll. 2239–2273):**
   - Corollary `mholder` obtains $\bar r > d$ such that $D_x m^\epsilon, D^2_{xx} m^\epsilon, m^\epsilon_t \in L^{\bar r}(\mathbb{T}^d \times [0, T])$ via the geometric recurrence $\beta_{n+1} = (1 + \frac{2}{d})\beta_n$, and concludes $m^\epsilon \in C^{0, 1 - d/\bar r}(\mathbb{T}^d \times [0, T])$ by Morrey's theorem.
   - On the $(d+1)$-dimensional space-time cylinder $\mathbb{T}^d \times [0, T]$, isotropic $W^{1, \bar r}(\mathbb{T}^d \times [0, T])$ Morrey embedding requires $\bar r > d + 1$ (giving $C^{0, 1 - (d+1)/\bar r}$), while parabolic $W^{2,1}_{\bar r}(\mathbb{T}^d \times [0, T])$ embedding uses parabolic dimension $d + 2$. Because the geometric recurrence $\beta_{n+1} = (1 + \frac{2}{d})\beta_n$ in the proof of `mholder` can be iterated finitely many additional steps to exceed $d + 1$ (or $d + 2$) using the exact same inputs ($\operatorname{div}(D_p H) \in L^p$ for all $p < \infty$ and $m^\epsilon \in L^\infty_t L^r_x$ for all $r < \infty$), in Lean we should simply run the finite induction until $\beta_N > d + 2$ so that standard isotropic Morrey on $[0, T] \times \mathbb{T}^d$ applies directly.

4. **Computer-algebra citation in GPSM 2015 Lemma `techlemma` (`cpde_final.tex`, ll. 516–533) vs. explicit proof in GPSM 2016 Lemma `techlemma` (`super-April2015.tex`, ll. 1304–1379):**
   - In GPSM 2016 (`ll. 1323–1379`), the parameter-feasibility lemma `techlemma` has a self-contained 50-line elementary proof split into Cases I, II, and III (with two minor typographical slips in the proof text: `v(2-M)` for `\upsilon(2-M)` on l. 1357 and `Fix \nu > 0` for `Fix \upsilon > 0` on l. 1366).
   - In GPSM 2015 (`ll. 516–525`), the proof of `techlemma` states *"The Lemma is proved by using the symbolic software Mathematica. For the details, we refer the reader to [PIM]."* Interestingly, commented-out lines 1938–1939 of `cpde_final.tex` record the explicit rational parameter formulas:
     $$
     p = \frac{d^2 \gamma (4 + (2-\gamma)\gamma)}{4(\gamma-1)(-2(4-\gamma) + d(4 + (2-\gamma)\gamma))}, \qquad \theta = \frac{1}{6}\left(3 + \frac{2}{4-\gamma} + \frac{5}{\gamma-1} - \frac{6}{\gamma}\right).
     $$
     In Lean, we should first formalize GPV Theorem 8.1 (Group 7.4, which requires no computer algebra) and then formalize GPSM 2015 `techlemma` using the explicit rational witness formulas from ll. 1938–1939 + `nlinarith`/`positivity`.

5. **Dimension hypothesis $d > 2$ in GPSM 2016 Assumptions A1–A10 (`super-April2015.tex`, ll. 287–414):**
   - GPSM 2015 explicitly includes $d > 2$ in Assumption A1 (`cpde_final.tex`, l. 369). In GPSM 2016, $d > 2$ is omitted from the text of Assumption A1 (`super-April2015.tex`, l. 290), even though Assumption A10 (`alpha3`, l. 413: $\alpha < \frac{2}{d(1+\mu)-2}$), Section 4.2 (`lpi2`, l. 765, which uses $2^* = \frac{2d}{d-2}$), and Lemma `techlemma` (l. 1306) explicitly require $d > 2$ (while Theorem `emsupere` l. 615 and l. 702 also treat $d = 2$ separately). In Lean, the theorem hypotheses for GPSM 2016 should explicitly include `hd : 2 < d` (or state the $d = 2$ variant separately).

6. **Regularized approximation of the Dirac delta initial condition in the adjoint method (`GPV` Remark 4.9, p. 38; `GPSM 2015` l. 1968 & l. 2373; `GPSM 2016` l. 1050):**
   - The nonlinear adjoint method tests the PDE against the solution $\rho$ of the backward/forward adjoint Fokker–Planck equation with Dirac delta initial data $\rho(\cdot, \tau) = \delta_{x_0}$. As GPV Remark 4.9 (p. 38) explicitly notes, to justify all integrations by parts and $\int \rho^\nu \le 1$ rigorously without measure-valued PDE theory, one replaces $\delta_{x_0}$ by a smooth positive probability approximation $\eta_\delta(\cdot - x_0)$ (such as the periodic mollifier `mollify` or the positive heat kernel at time $\tau + \delta$), establishes the uniform bounds independent of $\delta > 0$, and passes to $\delta \to 0$. In Lean (Group 8), stating `adjoint_singular_power_gradient_bound` for any smooth positive initial density $\rho_\tau \in C^\infty(\mathbb{T}^d)$ with $\rho_\tau > 0$ and $\int_{\mathbb{T}^d} \rho_\tau = 1$ completely avoids distributional Dirac deltas while yielding the exact pointwise bounds via mollifier evaluation as $\delta \to 0$.

7. **Citation in the proof of GPSM 2016 Proposition `pram1` (`super-April2015.tex`, l. 1121):**
   - On l. 1121, the proof bounds $\int_\tau^T \int_{\mathbb{T}^d} |Du|^\mu H\,dx\,dt \le \|Du\|_{L^\infty}^\mu \int_\tau^T \int_{\mathbb{T}^d} H\,dx\,dt$ and cites `Proposition \ref{pehm}` for the bound on $\int_0^T \int_{\mathbb{T}^d} H\,dx\,dt$. Since `pehm` bounds $\int_0^T \int_{\mathbb{T}^d} H m^\epsilon\,dx\,dt$ (weighted by $m^\epsilon$), the unweighted bound $\int_0^T \int_{\mathbb{T}^d} H\,dx\,dt \le C$ actually comes from GPSM 2015 Proposition `P41` / Corollary `c4p1` (`cpde_final.tex`, ll. 846–898), which holds under A1–A4 in both papers. Including `P41`/`c4p1` in Group 2 (shared elementary estimates) makes it directly available for `pram1`.
