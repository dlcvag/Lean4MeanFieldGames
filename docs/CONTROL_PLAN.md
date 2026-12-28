# Deterministic and Stochastic Optimal Control Plan (`PDEBase/Control`)

This document plans the deterministic and stochastic optimal control results required by the six registered MFG papers (`GomesRicciardi2026`, `GomesUcer2026`, `FerreiraGomesUcer2025`, `FerreiraGomesTada2021`, `GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`), grounded in Lawrence C. Evans, *Partial Differential Equations*, 2nd edition (`evansPartialDifferentialEquations2010`, `literature/books/foundations/Evans2010.pdf`), specifically **Section 3.3** (*Introduction to Hamilton–Jacobi Equations*, printed pp. 114–134, PDF pp. 130–150) and **Section 10.3** (*Control Theory, Dynamic Programming*, printed pp. 590–602, PDF pp. 601–613).

### Architectural Boundaries with Adjacent Plans

To avoid duplication across library layers and chapters in `book/structure.toml`:

- **`AnalysisBase/Convex`** (`CONVEX-PLAN`, `GR-VARIATIONAL-PLAN`, `GR-AFFINE-POWER`, `GR-COUPLING`): Owns the abstract Legendre–Fenchel conjugate `AnalysisBase.Convex.conjugate`, subdifferential `AnalysisBase.Convex.subdifferential`, infimal convolution `AnalysisBase.Convex.infConvolution`, Fenchel–Young and Fenchel–Moreau duality (`CONVEX-CONJUGATE`, `CONVEX-BICONJUGATION`), the standard-sign power conjugate bounds `AnalysisBase.Convex.conjugate_norm_rpow` and `AnalysisBase.Convex.conjugate_power_bounds` (`GR-AFFINE-POWER`), optimizer attainment `AnalysisBase.Convex.conjugate_optimizer` (`GR-COUPLING`), and the perspective function `perspective` (`GR-VARIATIONAL-PLAN` Group G5).
- **`MFG/Systems`** (`GU-HAMILTONIAN-BOUNDS`): Owns the Lasry–Lions coupled monotonicity consequences `MFG.Systems.antitone_convex_of_coupled_monotone`, `MFG.Systems.upper_bound_of_gradient_growth`, and `MFG.Systems.lagrangian_lower_bound` (lower bound on $D_p H(x, p, m) \cdot p - H(x, p, m)$ from gradient power growth).
- **`PDEBase/HamiltonJacobi`** (`HJ-PLAN`): Owns viscosity solutions, comparison principles, semiconcavity, and viscosity stability (`lem:hjb-limsup`).
- **`MFG/Potential`** (`POTENTIAL-PLAN`): Owns the Fenchel–Rockafellar primal-dual variational MFG equivalence (`var1`, `var2`, `var3`, `teo:ex_mfg`, `reverse`).
- **`PDEBase/Control`** (this plan, `CONTROL-PLAN`): Owns:
  1. The **MFG signed Legendre Lagrangian** $L(x, v) = H^*(x, -v) = \sup_p \{-p \cdot v - H(x, p)\}$, its equivalence with the **momentum-form Lagrangian** $\hat{L}(x, p) = D_p H(x, p) \cdot p - H(x, p) = L(x, -D_p H(x, p))$, and its pointwise/growth properties transferred from `AnalysisBase.Convex.conjugate` and `GR-AFFINE-POWER`;
  2. **Pathwise HJB subsolution action bounds** and **classical verification theorems** along trajectories and tent-path families;
  3. The **Dynamic Programming Principle (DPP)**, **Hopf–Lax variational reduction and attainment**, and **Euler–Lagrange / Hamilton's ODE**;
  4. **Controlled ODE trajectory stability** and value-function boundedness/Lipschitz regularity;
  5. **PDE / Fokker–Planck duality verification** ("stochastic Lax–Hopf estimates" proved via parabolic integration by parts without requiring Itô calculus).

---

## 1. What the Papers Need (with Line Citations and Evans References)

### 1.1 The Lagrangian as Signed Legendre Transform and Momentum-Form Lagrangian

All six registered papers use the backward-in-time MFG sign convention where the Hamilton–Jacobi equation is written $-u_t + H(x, \nabla u) = f(x, m)$ (with $+H(x, \nabla u)$ on the left-hand side) and the running cost at velocity $v = \dot{x}$ is the **signed Legendre transform**
$$L(x, v) := H^*(x, -v) = \sup_{p \in \mathbb{R}^d} \{-p \cdot v - H(x, p)\}.$$
When $H(x, \cdot)$ is convex and differentiable at $p$, the supremum for $v = -D_p H(x, p)$ is attained at $p$, yielding the **momentum-form Lagrangian**
$$\hat{L}(x, p) := D_p H(x, p) \cdot p - H(x, p) = L(x, -D_p H(x, p)).$$

| Paper & `.tex` File | Exact Lines & Labels | Control / Lagrangian Content Used | Evans (2010) Reference |
|---|---|---|---|
| **Gomes–Ricciardi (2026)** (`literature/papers/GomesRicciardi2026/final_version.tex`, SHA-256 `5d147973...`) | Lines 456–460 (`legtransH`); lines 545–599 (`hp:CC`, `lem:strictHstar`); lines 631–636 (`rem21`); lines 822–826; lines 913–967 (`prop_regM`); lines 2104–2136 (`teo:ex_mfg`) | Defines $H^*(x, p^*) = \sup_{p \in \mathbb{R}^N} \{p \cdot p^* - H(x, p)\}$ and $L(x, p^*) := H^*(x, -p^*)$ (`legtransH`). Remark 2.1 (`rem21`, lines 631–636) transfers two-sided $r$-power growth of $H$ ($C^{-1}|p|^r - C \le H(x, p) \le C(|p|^r + 1)$, $r > 1$) to two-sided $r'$-power growth of $H^*$ and $L$ ($r' = r/(r-1)$). Lines 822–826 use the momentum identity $m L(x, -H_p(x, \nabla u)) = m(H_p(x, \nabla u)\cdot \nabla u - H(x, \nabla u)) \le C m(1 + |\nabla u|^r)$. Proposition 2.6 (`prop_regM`, lines 913–967, assigned to `PDEBase/Control` in `GomesRicciardi2026-graph.md` line 107) deduces $w \in L^\beta$ ($\beta = qr/(qr-q+1)$) from finite perspective action $\iint m L(x, w/m) < \infty$ and $m \in L^q$. Theorem 7.1 (`teo:ex_mfg`, lines 2104–2136) uses the Fenchel–Young defect $\delta_n = L(x, w/m) + H(x, \nabla v^n) + (w/m)\cdot \nabla v^n \ge 0$ to identify the optimal feedback flux $w = -m H_p(x, \nabla u)$. | §3.3.2 Definition (p. 120, eq. (13)–(14)) & Theorem 3 (*Convex duality of Hamiltonian and Lagrangian*, p. 121, eq. (15)–(16)) |
| **Gomes–Üçer (2026)** (`literature/papers/GomesUcer2026/main.tex`) | Lines 610–635 (`onH.powergrowth`, `res:H.upper.simple`, `dphdotp-minus-h.lower.bound`); lines 845–855 (`onH.Lagrangianlowerbound`, Assumption 3A); lines 1712–1823 (`prop:uepsi-lower-bound-A` & Remark) | Assumption 3A (`onH.Lagrangianlowerbound`, lines 845–855) defines $L(t, x, v, m) = \sup_{p \in \mathbb{R}^d} \{-p \cdot v - H(t, x, p, m)\}$ and derives the lower bound $L(t, x, v, m) \ge -H(t, x, 0, m) \ge -H(t, x, 0, 0) \ge -c$ by testing at $p = 0$, explaining that boundedness below of $L$ prevents agents from achieving arbitrarily large negative running costs. The Remark at lines 1811–1823 interprets the upper and lower bounds on $u^\varepsilon(s, x)$ via the optimal control representation $u(s, x) = \inf_\gamma \{\int_s^T L(t, \gamma(t), \dot{\gamma}(t), m(t, \gamma(t)))\,dt + u_T(\gamma(T))\}$: testing with the stationary trajectory $\gamma(t) \equiv x$ gives an upper bound via $L(t, x, 0, m) = \sup_p \{-H(t, x, p, m)\} \le C(m^{\beta-1} + V(t, x))$, while $L \ge -c$ along every trajectory gives the uniform lower bound $u(s, x) \ge \inf u_T - c(T - s)$. | §3.3.2 Definition (p. 120) & Lemma 2 Proof (p. 126, eq. (29), testing at stationary path $w(s) \equiv x$); §10.3.2 eq. (6) |
| **Ferreira–Gomes–Üçer (2025)** (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`) | Lines 255–257; lines 532–554 (`lem:A1+anyother`, `laglowerbound`); lines 605–620 (`lem:lower.simple`); lines 1619–1685 (`eq:defHdelta`, `lem:inf-conv-props`) | Identifies $D_p H(x, p, m) \cdot p - H(x, p, m)$ as the Lagrangian in momentum coordinates (`laglowerbound`, lines 543–554) and uses its coercivity in the energy identity (`lem:energy1`, lines 660–715). In Section 6 (`lem:inf-conv-props`, lines 1619–1685), regularizes $H$ via infimal convolution $H^\varepsilon(x, p, m) = \inf_q \{H(x, p-q, m) + \varepsilon^{-1} K(q)\}$, noting that in the Lagrangian picture this adds a coercive superlinear term to $L$, and uses the Legendre transform $\widehat{K}(v) = \sup_q \{q \cdot v - K(q)\}$ to express the unique minimizer $q^* = D\widehat{K}(\varepsilon D_p H(x, p - q^*, m))$. | §3.3.2 Theorem 3 (p. 121, eq. (16)) |
| **Gomes–Pimentel–Sánchez-Morgado (2015, 2016)** (`cpde_final.tex`, `super-April2015.tex`) | `cpde_final.tex` lines 392–413 (`hatele`, `ele`, `aele`); `super-April2015.tex` lines 313–331 | Defines $\hat{L}(x, p) = D_p H(x, p) \cdot p - H(x, p)$ (`hatele`) and $L(x, v) = \sup_p \{-p \cdot v - H(x, p)\}$ (`ele`), states the Legendre identity $\hat{L}(x, p) = L(x, -D_p H(x, p))$ via $v = -D_p H(x, p)$, and imposes Assumption A3 (`aele`): $\hat{L}(x, p) \ge c H(x, p) - C$. | §3.3.1 Definition (p. 118, eq. (9)) & §3.3.2 Theorem 3 (p. 121, eq. (16)) |
| **Ferreira–Gomes–Tada (2021)** (`literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`) | Lines 291–312; line 520 (`Hcoer`) | Introduces $L(x, v) = \sup_p \{-p \cdot v - H(x, p)\}$ as the running cost of a reference agent moving at velocity $v$, and uses $D_p H(x, p)\cdot p - H(x, p) \ge |p|^\gamma / C - C$ (`Hcoer`). | §3.3.2 Definition (p. 120) & Theorem 3 (p. 121) |

### 1.2 Dynamic Programming Principle, Pathwise Verification, and Optimal Trajectories

| Paper & `.tex` File | Exact Lines & Labels | DPP / Verification / Trajectory Content Used | Evans (2010) Reference |
|---|---|---|---|
| **Gomes–Ricciardi (2026)** (`final_version.tex`) | Lines 1676–1727 (`lem:holder`, `eq:holder`) | Proves the one-sided temporal Hölder estimate $v(s, x) \le v(t, x) + C(t-s)^\kappa (\|\alpha\|_{L^{q'}} + 1)$ for smooth subsolutions of $-v_t + H(x, \nabla v) \le \alpha(t, x)$ by applying the **pathwise HJB subsolution / dynamic programming inequality** along a family of tent-like curves $x_\sigma(\tau) = x + \sigma \min(\tau-s, t-\tau)^\varpi$ ($\sigma \in B_{\delta_0}$). Specifically, lines 1705–1712 use Fenchel–Young $-H(x_\sigma, \nabla v) \le L(x_\sigma, x'_\sigma) + \nabla v \cdot x'_\sigma$ and the chain rule $\frac{d}{d\tau} v(\tau, x_\sigma(\tau)) = v_t + \nabla v \cdot x'_\sigma$ to obtain $\frac{d}{d\tau}\bigl[v(\tau, x_\sigma(\tau)) - \int_\tau^t L(x_\sigma(l), x'_\sigma(l))\,dl\bigr] \ge -\alpha(\tau, x_\sigma(\tau))$ and hence $v(s, x) \le v(t, x) + \int_s^t (L(x_\sigma(\tau), x'_\sigma(\tau)) + \alpha(\tau, x_\sigma(\tau)))\,d\tau$. | §3.3.2 Theorem 4 (p. 123) & Lemma 1 (*DPP*, p. 124, eq. (22)); §10.3.2 Theorem 1 (*DPP*, p. 592, eq. (7)); §10.3.3 eq. (41)–(42) |
| **Gomes–Pimentel–Sánchez-Morgado (2015, 2016)** (`cpde_final.tex`, `super-April2015.tex`) | `cpde_final.tex` lines 609–685 (`soc`, `plb`, `lhe2`) & lines 2336–2374 (`eq:laxw`, `lhw`); `super-April2015.tex` lines 535–555 (`plb`, `lhe2`) | Motivates the HJB solution $u^\varepsilon(x, t)$ via the stochastic optimal control value function $u^\varepsilon(x, t) = \inf_{\mathbf{v}} \mathbb{E}\int_t^T (L(\mathbf{x}(s), \mathbf{v}(s)) + g_\varepsilon(m^\varepsilon)(\mathbf{x}(s), s))\,ds + u^\varepsilon(\mathbf{x}(T), T)$ (`soc`, lines 622–630), and proves **Proposition 4.1 (`plb`, "Lax–Hopf estimate")** directly by PDE duality against the forward Fokker–Planck equation $\zeta_s + \operatorname{div}(b\zeta) = \Delta \zeta$, $\zeta(\cdot, t) = \zeta_0 \ge 0$: using $-H(x, Du^\varepsilon) \le b \cdot Du^\varepsilon + L(x, b)$ and integration by parts, $-\frac{d}{ds}\int_{\mathbb{T}^d} u^\varepsilon \zeta\,dx \le \int_{\mathbb{T}^d} (L(x, b) + g_\varepsilon(m^\varepsilon))\zeta\,dx$, yielding `lhe2` (lines 636–639) with **equality** at the optimal feedback control $b = -D_p H(x, Du^\varepsilon)$ (`cpde_final.tex` line 674; `super-April2015.tex` line 555). In Section 15 (`cpde_final.tex` lines 2336–2374), applies the same PDE duality to the Hopf–Cole log-density $w = \ln m$ (`lhw`, lines 2362–2373) with quadratic Lagrangian $\tilde{L}(x, v, t) = \frac{1}{4}|v - D_p H|^2 + \operatorname{div}(D_p H)$. | §10.3.3 "Design of optimal controls" (p. 600, eq. (41)–(42), classical verification inequality & feedback equality) |
| **Gomes–Ricciardi (2026)** (`final_version.tex`) | Lines 1799–1837 (`cor:dual`, `dual_leq`); lines 2047–2225 (`teo:ex_mfg`, `reverse`); lines 2232–2273 (`lem81`, `gen_dual_eq`) | Proves the first-order measure-flow analogue of the Lax–Hopf verification inequality (`cor:dual`, `lem81`): for a subsolution $v$ of $-v_t + H(x, \nabla v) \le f_n$ and continuity equation pair $(m, w)$ solving $m_t + \operatorname{div} w = 0$, integrating Fenchel–Young against $m$ gives $\int_\Omega (m(0)v(0) - m(T)v(T)) \le \iint_{Q_T} (m f_n + m L(x, w/m))$, with equality if and only if $v$ solves the HJB equation $m$-a.e. and $w = -m H_p(x, \nabla v)$ is the optimal feedback flux (`teo:ex_mfg`, `reverse`). | §3.3.2 Theorem 3 (p. 121, eq. (16)) & §10.3.3 (p. 600, eq. (41)–(42)) |

### 1.3 Summary of Evans (2010) Sections 3.3 and 10.3 Results Mapped to `PDEBase/Control`

- **Evans Section 3.3** (*Introduction to Hamilton–Jacobi Equations*, printed pp. 114–134, PDF pp. 130–150):
  - **§3.3.1** (*Calculus of variations, Hamilton's ODE*, pp. 115–119):
    - Action functional (p. 115, eq. (2)): $I[w(\cdot)] := \int_0^t L(\dot{w}(s), w(s))\,ds$.
    - **Theorem 1** (*Euler–Lagrange equations*, p. 116, eq. (4)): $-\frac{d}{ds}(D_v L(\dot{x}(s), x(s))) + D_x L(\dot{x}(s), x(s)) = 0$.
    - **Definition** (*Hamiltonian*, p. 118, eq. (9)): $H(p, x) := p \cdot \mathbf{v}(p, x) - L(\mathbf{v}(p, x), x)$ where $p = D_v L(\mathbf{v}(p, x), x)$.
    - **Theorem 2** (*Derivation of Hamilton's ODE*, p. 119, eq. (10)): $\dot{x}(s) = D_p H(p(s), x(s))$, $\dot{p}(s) = -D_x H(p(s), x(s))$, and conservation of $s \mapsto H(p(s), x(s))$.
  - **§3.3.2** (*Legendre transform, Hopf–Lax formula*, pp. 120–128):
    - **Definition** (*Legendre transform*, p. 120, eq. (13)–(14)): $L^*(p) := \sup_{v \in \mathbb{R}^n} \{p \cdot v - L(v)\}$, $H := L^*$.
    - **Theorem 3** (*Convex duality of Hamiltonian and Lagrangian*, p. 121, eq. (15)–(16)): Convexity and superlinearity of $H = L^*$, biconjugation $L = H^*$, and Fenchel–Young equality $p \cdot v = L(v) + H(p) \iff p = DL(v) \iff v = DH(p)$.
    - **Theorem 4** (*Hopf–Lax formula*, p. 123, eq. (17)–(21)): $u(x, t) := \inf_w \{\int_0^t L(\dot{w}(s))\,ds + g(w(0))\} = \min_{y \in \mathbb{R}^n} \{t L(\frac{x-y}{t}) + g(y)\}$, with optimal straight-line trajectory $w^*(s) = y^* + \frac{s}{t}(x - y^*)$.
    - **Lemma 1** (*Functional identity / Semigroup DPP*, p. 124, eq. (22)): $u(x, t) = \min_{y \in \mathbb{R}^n} \{(t-s) L(\frac{x-y}{t-s}) + u(y, s)\}$ for $0 \le s < t$.
    - **Lemma 2** (*Lipschitz continuity*, p. 126, eq. (28)–(30)): Joint $(x, t)$-Lipschitz continuity of the Hopf–Lax value function and attainment of initial data $u(\cdot, 0) = g$.
  - *(Note: §3.3.2 Theorems 5–6 and §3.3.3 Lemmas 3–4, Theorems 7–8 on semiconcavity and weak/viscosity solutions of HJ equations belong to `PDEBase/HamiltonJacobi` and are covered by `HJ-PLAN`.)*
- **Evans Section 10.3** (*Control Theory, Dynamic Programming*, printed pp. 590–602, PDF pp. 601–613):
  - **§10.3.1** (*Introduction to optimal control theory*, pp. 591–592): Controlled ODE $\dot{x}(s) = f(x(s), a(s))$ ($t < s < T$), $x(t) = x$ (eq. (1)), admissible controls $\mathcal{A} = \{a : [0, T] \to A \text{ measurable}\}$ with compact $A \subset \mathbb{R}^m$ (eq. (2)), bounded Lipschitz $f, r, g$ (eq. (3), (5)), and cost functional $C_{x, t}[a(\cdot)] := \int_t^T r(x(s), a(s))\,ds + g(x(T))$ (eq. (4)).
  - **§10.3.2** (*Dynamic programming*, pp. 592–594): Value function $u(x, t) := \inf_{a(\cdot) \in \mathcal{A}} C_{x, t}[a(\cdot)]$ (eq. (6)) and **Theorem 1** (*Optimality conditions / Dynamic Programming Principle*, p. 592, eq. (7)):
    $$u(x, t) = \inf_{a(\cdot) \in \mathcal{A}} \left\{ \int_t^{t+h} r(x(s), a(s))\,ds + u(x(t+h), t+h) \right\} \quad (0 \le t < t+h \le T).$$
  - **§10.3.3** (*Hamilton–Jacobi–Bellman equation*, pp. 594–600):
    - **Lemma** (*Estimates for value function*, p. 594): $|u(x, t)| \le C$ and $|u(x, t) - u(\hat{x}, \hat{t})| \le C(|x - \hat{x}| + |t - \hat{t}|)$.
    - **Design of optimal controls** (p. 600, eq. (41)–(42)): Classical verification theorem showing that a feedback control $a^*(s) = \alpha(x^*(s), s)$ attaining $\min_{a \in A}\{f(x, a) \cdot Du + r(x, a)\}$ along $\dot{x}^*(s) = f(x^*(s), a^*(s))$ generates a minimum-cost trajectory.
  - *(Note: §10.3.3 Theorem 2 and §10.3.4 Theorem 3 on viscosity solution characterization of HJB/Hopf–Lax belong to `PDEBase/HamiltonJacobi` in `HJ-PLAN`.)*

---

## 2. What Mathlib, `lean/`, Pending Branches, and Siblings Already Have

All declaration names below have been confirmed against `.lake/packages/mathlib` (`v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), `lean/`, pending task branches (`work/CONVEX-*`, `work/GR-AFFINE-POWER`, `work/GR-COUPLING`, `work/GR-VARIATIONAL-PLAN`, `work/GU-HAMILTONIAN-BOUNDS`), and the four read-only sibling repositories (`stationary MFG`, `WeakStrongUniqueness`, `LpSpaces`, `DeGiorgi`).

### 2.1 This Repository (`lean/`, `Challenges/`, and Pending Work Branches)

1. **Convex Analysis Spec (`lean/AnalysisBase/Spec/Convex/Basic.lean`, on `main`):**
   - `AnalysisBase.Convex.IsProper` (`(E → EReal) → Prop`)
   - `AnalysisBase.Convex.subdifferential` (`(E → EReal) → E → Set (StrongDual ℝ E)`)
   - `AnalysisBase.Convex.conjugate` (`(E → EReal) → StrongDual ℝ E → EReal`, defined as `⨆ x : E, ((x' x : ℝ) : EReal) - f x`)
   - `AnalysisBase.Convex.infConvolution` (`(E → EReal) → (E → EReal) → E → EReal`)
2. **Proved Convex Results on `main` (`lean/AnalysisBase/Convex/`):**
   - `AnalysisBase.Convex.exists_subgradient_of_continuousAt`, `AnalysisBase.Convex.eq_iSup_affine_minorants` (`Duality.lean`)
   - `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`, `AnalysisBase.Convex.contDiff_of_continuous_subgradient` (`Subgradient.lean`)
   - `AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto` (`WeakLowerSemicontinuity.lean`)
3. **Pending Convex Duality Challenges (`Challenges/AnalysisBase/Convex/`, tasks `CONVEX-CONJUGATE`, `CONVEX-BICONJUGATION`, `CONVEX-CALCULUS`):**
   - `AnalysisBase.Convex.fenchel_young`, `AnalysisBase.Convex.fenchel_equality`, `AnalysisBase.Convex.conjugate_convex`, `AnalysisBase.Convex.conjugate_lowerSemicontinuous`, `AnalysisBase.Convex.conjugate_antitone`, `AnalysisBase.Convex.affine_minorant_iff_conjugate_le` (`Conjugate.lean`)
   - `AnalysisBase.Convex.fenchel_moreau`, `AnalysisBase.Convex.inverse_subgradient` (`Biconjugation.lean`)
   - `AnalysisBase.Convex.conjugate_translate_add_linear`, `AnalysisBase.Convex.conjugate_const_smul`, `AnalysisBase.Convex.conjugate_indicator` (`Calculus.lean`)
4. **Pending Gomes–Ricciardi Conjugate & Variational Tasks (`work/GR-AFFINE-POWER`, `work/GR-COUPLING`, `work/GR-VARIATIONAL-PLAN`):**
   - `AnalysisBase.Convex.conjugate_norm_rpow`, `AnalysisBase.Convex.conjugate_power_bounds`, `AnalysisBase.Convex.conjugate_halfLine_power_bounds`, `AnalysisBase.Convex.conjugate_halfLine_threshold` (`Challenges/AnalysisBase/Convex/PowerConjugate.lean` on `work/GR-AFFINE-POWER`)
   - `AnalysisBase.Convex.affine_constraint_conjugate`, `AnalysisBase.Convex.affine_constraint_proper_closed_convex` (`Challenges/AnalysisBase/Convex/AffineConstraint.lean` on `work/GR-AFFINE-POWER`)
   - `AnalysisBase.Convex.continuous_conjugate`, `AnalysisBase.Convex.conjugate_optimizer`, `AnalysisBase.Convex.halfLine_conjugate_optimizer` (`Challenges/AnalysisBase/Convex/ConjugateOptimizer.lean` on `work/GR-COUPLING`)
   - `AnalysisBase.Convex.coupling_primitive`, `AnalysisBase.Convex.coupling_endpoint`, `AnalysisBase.Convex.continuous_coupling_primitive`, `AnalysisBase.Convex.continuous_halfLine_conjugate` (`Challenges/AnalysisBase/Convex/CouplingPrimitive.lean` on `work/GR-COUPLING`)
   - Planned in `docs/GR_VARIATIONAL_PLAN.md` (Groups G5 & G9): `AnalysisBase.Convex.perspective`, `perspective_convex`, `perspective_lowerSemicontinuous`, `perspective_equality`, `perspective_add_strictConvex`, `finite_action_memLp`, `action_strict_integral`.
5. **Pending Coupled Hamiltonian Bounds (`work/GU-HAMILTONIAN-BOUNDS`, `Challenges/MFG/Systems/HamiltonianBounds.lean`):**
   - `MFG.Systems.antitone_convex_of_coupled_monotone`
   - `MFG.Systems.upper_bound_of_gradient_growth`
   - `MFG.Systems.lagrangian_lower_bound` (proves $c_0 \|p\|^\alpha - C_0 V(x) \le \langle G(x, p, m), p \rangle - H(x, p, m)$ from coupled monotonicity and gradient growth)
6. **Pilot Paper Code (`lean/Papers/FerreiraGomesUcer2025/PilotReprove.lean`):**
   - `Papers.FerreiraGomesUcer2025.hamiltonian_upper_before_young`, `Papers.FerreiraGomesUcer2025.hamiltonian_upper`, `Papers.FerreiraGomesUcer2025.adfgu_flux`.

### 2.2 Pinned Mathlib (`v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)

1. **Riesz Representation & Inner Product Duals (`Mathlib/Analysis/InnerProductSpace/Dual.lean`):**
   - `innerSL` (`E →L[𝕜] StrongDual 𝕜 E`, with `innerSL ℝ w p = ⟪w, p⟫_ℝ` and `‖innerSL ℝ w‖ = ‖w‖` via `innerSL_apply_norm`).
2. **Young's Inequality & Conjugate Exponents (`Mathlib/Analysis/MeanInequalities.lean`, `Mathlib/Data/Real/ConjExponents.lean`):**
   - `Real.HolderConjugate` (`r.HolderConjugate r'`)
   - `Real.young_inequality_of_nonneg` (`a * b ≤ a ^ p / p + b ^ q / q`)
3. **ODE Existence, Uniqueness, and Gronwall Stability (`Mathlib/Analysis/ODE/`):**
   - `IsPicardLindelof` (`Mathlib/Analysis/ODE/PicardLindelof.lean`)
   - `IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard` (`PicardLindelof.lean`, existence of local/interval ODE solutions via Picard iteration)
   - `ODE_solution_unique`, `ODE_solution_unique_of_Eventually` (`Mathlib/Analysis/ODE/Gronwall.lean`)
   - `gronwallBound`, `le_gronwallBound_of_liminf_deriv_right_le`, `norm_le_gronwallBound_of_norm_deriv_right_le` (`Gronwall.lean`)
   - `dist_le_of_trajectories_ODE`, `dist_le_of_approx_trajectories_ODE` (`Gronwall.lean`, bounding the distance between two ODE trajectories in terms of initial distance and RHS defect—directly provides Step 2 of Evans §10.3.3 Lemma!)
4. **Fundamental Theorem of Calculus, Chain Rule, and Comparison of Integrals (`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`, `Mathlib/Analysis/Calculus/Deriv/Comp.lean`):**
   - `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right`
   - `intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le`, `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le`
   - `intervalIntegral.integral_mono_on`
   - `HasFDerivAt.comp_hasDerivAt`, `HasFDerivWithinAt.comp_hasDerivWithinAt`
5. **Jensen's Inequality & Coercive Minimization (`Mathlib/Analysis/Convex/Integral.lean`, `Mathlib/Topology/MetricSpace/ProperSpace.lean`):**
   - `ConvexOn.map_average_le`, `ConvexOn.map_integral_le` (`Mathlib/Analysis/Convex/Integral.lean`—directly drives the Hopf–Lax straight-line reduction in Evans §3.3.2 Theorem 4!)
   - `LowerSemicontinuous.exists_isMinOn` (`Mathlib/Topology/Semicontinuous.lean`, Weierstrass minimum attainment on compact balls)
6. **Probability & Stochastic Processes (`Mathlib/Probability/`):**
   - Mathlib `v4.35.0` has `ProbabilityTheory.prebrownian` / Brownian motion construction (`Mathlib/Probability/BrownianMotion/Basic.lean`), filtrations and adapted/predictable processes (`Mathlib/Probability/Process/Adapted.lean`, `Predictable.lean`), and optional stopping (`Mathlib/Probability/Martingale/OptionalStopping.lean`).
   - **What Mathlib lacks:** Mathlib `v4.35.0` has **no Itô integral, no Itô's formula, and no SDE solver**. As documented in Section 1.2 above, this is **not a blocker for any registered paper**, because GPS (2015, 2016) use the stochastic optimal control value function `soc` / `eq:laxw` purely as heuristic motivation and prove Proposition 4.1 (`plb`, `lhe2`) and Proposition 15.1 (`lhw`) by PDE integration by parts against the forward Fokker–Planck equation.

### 2.3 Read-Only Sibling Repositories

1. **`<sibling folders>/stationary MFG`:**
   - `StationaryMFG/Hamiltonian/Estimates.lean`:
     - `lagrangian_lower_bound` (line 94: proves $D_p H(x, p, m)\cdot p - H(x, p, m) \ge \tilde{c}\|p\|^\alpha - \tilde{C}V(x)$ under Lasry–Lions monotonicity; already ported to `Challenges/MFG/Systems/HamiltonianBounds.lean` on `work/GU-HAMILTONIAN-BOUNDS`).
     - `upper_bound_powergrowth` (line 205), `mDpH_pointwise_bound` (line 671).
   - `StationaryMFG/Theorems/InfimalConvolution/InfConv.lean`:
     - `Hdelta` (line 138: infimal convolution regularization $H_\delta(x, p, m) = \inf_q \{H(x, q, m) + \delta^{-1} K(p - q)\}$).
     - `Hdelta_lagrangian_lower_bound` (line 540: uniform lower bound on the momentum Lagrangian of $H_\delta$).
     - `qStar_exists` (line 624), `qStar` (line 650), `qStar_continuous_of_unique` (line 1055).
   - Contains **no** time-dependent optimal control, dynamic programming, or Hopf–Lax modules.
2. **`<sibling folders>/WeakStrongUniqueness`, `LpSpaces`, `DeGiorgi`:**
   - Searched for `Legendre`, `Lagrangian`, `HopfLax`, `DynamicProgramming`, `ValueFunction`, `OptimalControl`: **zero matches**.

---

## 3. Proposed Exact Lean 4 Statements (Compiled against Pinned Mathlib)

### 3.1 Choice of Setting (Section 14 of `plan.md`) and Definitions Policy

- **Setting:**
  - Pointwise Legendre–Fenchel Lagrangian identities, Fenchel–Young inequalities, growth bounds, and the Hopf–Lax Jensen inequality (`Group C1` and `hopf_lax_chord_le_action` in `Group C3`) do not depend on finite-dimensional coordinate geometry; following Section 14 of `plan.md`, they are stated on a general real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`, with `[CompleteSpace E]` when Bochner integration is used) and an arbitrary state parameter type `X : Type*` (which specializes seamlessly to `EuclideanSpace ℝ (Fin d)`, `ℝ × EuclideanSpace ℝ (Fin d)`, or ` EuclideanSpace ℝ (Fin d) × ℝ` when $t$ or $m$ is present).
  - Trajectory calculus, pathwise HJB subsolution inequalities, classical verification theorems, and Weierstrass compactness attainment (`Group C2` and `hopf_lax_exists_minimizer`, `hopf_lax_semigroup_dpp` in `Group C3`) use `EuclideanSpace ℝ (Fin d)` (`[ProperSpace (EuclideanSpace ℝ (Fin d))]`) and `IntervalIntegrable` / `HasDerivWithinAt` on `Set.Icc s t`.
- **Definitions Policy (No Unavoidable New Definitions in Groups C1–C3):**
  - Rather than introducing a separate definition for the MFG signed Legendre transform $L(x, v) = \sup_p \{-p \cdot v - H(x, p)\}$ that would duplicate `AnalysisBase.Convex.conjugate`, we express $L(x, v)$ directly as
    ```lean
    conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (-v))
    ```
    (and its real value via `.toReal`). Because `innerSL ℝ (-v) q = ⟪-v, q⟫_ℝ = -⟪q, v⟫_ℝ`, this unfolds judgmentally/simp-cleanly to $\sup_q \{- \langle q, v \rangle - H(x, q)\}$ and allows immediate reuse of every theorem in `AnalysisBase/Convex/` and `GR-AFFINE-POWER` (`conjugate_power_bounds`, `conjugate_optimizer`, `fenchel_young`, `fenchel_moreau`) via the involution $v \mapsto -v$ (`‖-v‖ = ‖v‖`).
  - *Optional convenience abbreviation for owner decision:* If desired for book readability, a transparent `abbrev signedConjugate (H : X → E → ℝ) (x : X) (v : E) : EReal := conjugate (fun q => (H x q : EReal)) (innerSL ℝ (-v))` can be added to `lean/PDEBase/Spec/Control/Basic.lean` with owner approval, but **none of the theorems below require a new definition**.

### 3.2 Readable Mathematical Statements for Group C1 (and Core C2–C3 Verification/DPP Targets)

1. **`lagrangian_fenchel_young`** (Gomes–Ricciardi 2026 `legtransH` lines 456–460; Evans §3.3.2 eq. (15)):
   For any $H : X \to E \to \mathbb{R}$, state $x \in X$, momentum $p \in E$, and velocity $v \in E$,
   $$-\langle p, v \rangle - H(x, p) \le H^*(x, \operatorname{innerSL}_{\mathbb{R}}(-v)) =: L(x, v) \quad \text{in } \overline{\mathbb{R}}.$$
2. **`lagrangian_fenchel_young_toReal`** (Gomes–Ricciardi 2026 lines 1705, 2106; GPS 2015 line 662):
   When $L(x, v) \ne +\infty$, the real-valued Fenchel–Young inequality holds:
   $$-\langle p, v \rangle - H(x, p) \le (L(x, v)).\text{toReal}.$$
3. **`lagrangian_lower_bound_of_at_zero`** (Gomes–Üçer 2026 Assumption 3A `onH.Lagrangianlowerbound`, lines 845–855, 1822):
   If $H(x, 0) \le c$, then for every velocity $v \in E$,
   $$-c \le -H(x, 0) \le L(x, v).$$
4. **`lagrangian_zero_velocity_le`** (Gomes–Üçer 2026 Remark lines 1819–1820; GPS 2015 Proposition `plb` at $b = 0$):
   If $-C \le H(x, p)$ for all $p \in E$, then the stationary-velocity Lagrangian satisfies
   $$L(x, 0) = \sup_{p \in E} \{-H(x, p)\} \le C.$$
5. **`lagrangian_power_bounds`** (Gomes–Ricciardi 2026 Remark 2.1 `rem21`, lines 631–636; links directly to `AnalysisBase.Convex.conjugate_power_bounds` in `GR-AFFINE-POWER`):
   If $1 < r$, $r'$ is the Hölder conjugate of $r$, $c_1, c_2 > 0$, and $c_1 \|p\|^r - C_1 \le H(x, p) \le c_2 \|p\|^r + C_2$ for all $p \in E$, then for every $v \in E$, $L(x, v) = H^*(x, \operatorname{innerSL}_{\mathbb{R}}(-v))$ is finite ($L(x, v) \notin \{\pm\infty\}$) and satisfies
   $$k_1 \|v\|^{r'} - C_2 \le (L(x, v)).\text{toReal} \le k_2 \|v\|^{r'} + C_1, \qquad k_1 = \frac{(r c_2)^{-(r'-1)}}{r'}, \quad k_2 = \frac{(r c_1)^{-(r'-1)}}{r'}.$$
6. **`momentum_lagrangian_eq_conjugate`** (GPS 2015 `hatele`–`ele`, lines 392–403; Gomes–Ricciardi 2026 lines 822–826; Evans §3.3.2 Theorem 3 eq. (16)):
   If $G(x, p) \in E$ is a subgradient of $H(x, \cdot)$ at $p$ (i.e., $H(x, p) + \langle G(x, p), q - p \rangle \le H(x, q)$ for all $q \in E$), then evaluating the signed Legendre Lagrangian at the optimal feedback velocity $v = -G(x, p)$ recovers the momentum-form Lagrangian:
   $$L(x, -G(x, p)) = \langle G(x, p), p \rangle - H(x, p).$$
7. **`pathwise_hjb_subsolution_action_le`** (Gomes–Ricciardi 2026 `lem:holder`, lines 1705–1712; Evans §10.3.3 eq. (41)):
   Along any curve $\gamma : [s, t] \to \mathbb{R}^d$ with derivative $\gamma'$ and classical HJB subsolution $-v_t(\tau, \gamma(\tau)) + H(\tau, \gamma(\tau), \nabla_x v(\tau, \gamma(\tau))) \le \alpha(\tau)$, any running cost $l(\tau)$ satisfying the pointwise Fenchel–Young bound $-\langle \nabla_x v(\tau, \gamma(\tau)), \gamma'(\tau) \rangle - H(\tau, \gamma(\tau), \nabla_x v(\tau, \gamma(\tau))) \le l(\tau)$ yields
   $$v(s, \gamma(s)) - v(t, \gamma(t)) \le \int_s^t \bigl(l(\tau) + \alpha(\tau)\bigr)\,d\tau.$$
8. **`classical_verification_eq_along_feedback`** (Evans §10.3.3 "Design of optimal controls", p. 600, eq. (41)–(42); GPS 2015 line 674):
   If $u$ solves $-u_t + H(\tau, x, \nabla_x u) = 0$ along $\gamma^*$ and $\gamma^*$ satisfies the optimal feedback law $\dot{\gamma}^*(\tau) = -G(\tau, \gamma^*(\tau), \nabla_x u(\tau, \gamma^*(\tau)))$, then
   $$u(s, \gamma^*(s)) = \int_s^t \bigl(\langle G(\tau, \gamma^*(\tau), \nabla_x u(\tau, \gamma^*(\tau))), \nabla_x u(\tau, \gamma^*(\tau)) \rangle - H(\tau, \gamma^*(\tau), \nabla_x u(\tau, \gamma^*(\tau)))\bigr)\,d\tau + u(t, \gamma^*(t)).$$
9. **`hopf_lax_chord_le_action`, `hopf_lax_exists_minimizer`, and `hopf_lax_semigroup_dpp`** (Evans §3.3.2 Theorem 4, p. 123, eq. (18)–(21) & Lemma 1, p. 124, eq. (22)):
   Jensen reduction from curve action to straight-line chord cost, Weierstrass attainment of the Hopf–Lax minimum $y^* \in \mathbb{R}^d$, and the semigroup Dynamic Programming Principle on $\mathbb{R}^d$.

### 3.3 Exact Lean 4 Statements (Verified with `lake env lean` in `ControlPlanScratch.lean`)

The following file was compiled in `~/.gemini/antigravity/brain/d5c45a45-0232-4d34-9e92-a1fb4c24641e/scratch/ControlPlanScratch.lean` against the pinned Mathlib (`v4.35.0`) and `lean/AnalysisBase/Spec/Convex/Basic.lean` with `-DautoImplicit=false -DrelaxedAutoImplicit=false`, exiting with code `0` and only the expected `sorry` warnings:

```lean
/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace PDEBase.Control

open AnalysisBase.Convex

/-! ## Group C1: Signed Legendre Lagrangian, Growth Bounds, and Momentum Form -/

/-- Pointwise Fenchel-Young inequality in the MFG sign convention
`L(x, v) = H^*(x, -v) = sup_p { -⟪p, v⟫ - H(x, p) }`, expressed directly via
`AnalysisBase.Convex.conjugate (fun p => (H x p : EReal)) (innerSL ℝ (-v))`. -/
theorem lagrangian_fenchel_young {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : X → E → ℝ) (x : X) (p v : E) :
    ((-inner ℝ p v - H x p : ℝ) : EReal) ≤
      conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (-v)) := by
  sorry

/-- Real-valued Fenchel-Young inequality when the signed Legendre transform is finite at `(x, v)`. -/
theorem lagrangian_fenchel_young_toReal {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : X → E → ℝ) (x : X) (p v : E)
    (h_top : conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (-v)) ≠ ⊤) :
    -inner ℝ p v - H x p ≤
      (conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (-v))).toReal := by
  sorry

/-- Lower bound on the signed Legendre Lagrangian from evaluating at `p = 0`:
`-H(x, 0) ≤ L(x, v)`, and if `H(x, 0) ≤ c` then `-c ≤ L(x, v)`
(Gomes-Üçer 2026, Assumption 3A `onH.Lagrangianlowerbound`, lines 845-855, 1822). -/
theorem lagrangian_lower_bound_of_at_zero {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : X → E → ℝ) (c : ℝ) (x : X) (v : E)
    (hH0 : H x 0 ≤ c) :
    ((-c : ℝ) : EReal) ≤
      conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (-v)) := by
  sorry

/-- Upper bound on the signed Legendre Lagrangian at zero velocity (`v = 0`) from a lower bound
`-C ≤ H(x, p)` for all `p`: `L(x, 0) = sup_p (-H(x, p)) ≤ C`
(Gomes-Üçer 2026, Remark at lines 1819-1820; GPS 2015 Proposition `plb` at `b = 0`). -/
theorem lagrangian_zero_velocity_le {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : X → E → ℝ) (C : ℝ) (x : X)
    (h_lower : ∀ p : E, -C ≤ H x p) :
    conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (0 : E)) ≤ (C : EReal) := by
  sorry

/-- Two-sided power-growth bounds for the signed Legendre Lagrangian `L(x, v) = H^*(x, -v)`
derived from Hamiltonian power growth `c₁ ‖p‖^r - C₁ ≤ H(x, p) ≤ c₂ ‖p‖^r + C₂` (`1 < r`),
linking directly to `AnalysisBase.Convex.conjugate_power_bounds` in `GR-AFFINE-POWER`
(Gomes-Ricciardi 2026, Remark 2.1 `rem21`, lines 631-636). -/
theorem lagrangian_power_bounds {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : X → E → ℝ) {r r' c₁ c₂ C₁ C₂ : ℝ}
    (hr : 1 < r) (hconj : r.HolderConjugate r')
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (x : X)
    (h_lower : ∀ p : E, c₁ * ‖p‖ ^ r - C₁ ≤ H x p)
    (h_upper : ∀ p : E, H x p ≤ c₂ * ‖p‖ ^ r + C₂) (v : E) :
    let Lxv := conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (-v))
    let k₁ := (r * c₂) ^ (-(r' - 1)) / r'
    let k₂ := (r * c₁) ^ (-(r' - 1)) / r'
    Lxv ≠ ⊤ ∧ Lxv ≠ ⊥ ∧
      k₁ * ‖v‖ ^ r' - C₂ ≤ Lxv.toReal ∧
      Lxv.toReal ≤ k₂ * ‖v‖ ^ r' + C₁ := by
  sorry

/-- Equivalence of the momentum-form Lagrangian `L̂(x, p) = ⟪G(x, p), p⟫ - H(x, p)` and the
signed Legendre Lagrangian evaluated at the optimal feedback velocity `v = -G(x, p)` when
`G(x, p)` is a subgradient of `H(x, ·)` at `p`
(GPS 2015 eq. `hatele`-`ele`, lines 392-403; Gomes-Ricciardi 2026 lines 822-826;
Evans 2010 §3.3.2 Theorem 3 eq. (16)). -/
theorem momentum_lagrangian_eq_conjugate {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : X → E → ℝ) (G : X → E → E) (x : X) (p : E)
    (h_sub : ∀ q : E, H x p + inner ℝ (G x p) (q - p) ≤ H x q) :
    conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (-G x p)) =
      ((inner ℝ (G x p) p - H x p : ℝ) : EReal) := by
  sorry

/-! ## Group C2: Pathwise HJB Subsolution Action Bound and Classical Verification -/

/-- Pathwise action inequality along an admissible trajectory for a classical subsolution of the
backward Hamilton-Jacobi-Bellman inequality `-∂_t v(τ, γ(τ)) + H(τ, γ(τ), ∇_x v(τ, γ(τ))) ≤ α(τ)`
(Gomes-Ricciardi 2026 `lem:holder`, lines 1705-1712; Evans 2010 §10.3.3 eq. (41)-(42)). -/
theorem pathwise_hjb_subsolution_action_le {d : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (vt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (vx : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin d))
    (α l : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (h_chain : ∀ τ ∈ Set.Icc s t,
      HasDerivWithinAt (fun r => v r (γ r))
        (vt τ (γ τ) + inner ℝ (vx τ (γ τ)) (γ' τ)) (Set.Icc s t) τ)
    (h_sub : ∀ τ ∈ Set.Icc s t, -vt τ (γ τ) + H τ (γ τ) (vx τ (γ τ)) ≤ α τ)
    (h_fenchel : ∀ τ ∈ Set.Icc s t,
      -inner ℝ (vx τ (γ τ)) (γ' τ) - H τ (γ τ) (vx τ (γ τ)) ≤ l τ)
    (h_int_v : IntervalIntegrable
      (fun τ => vt τ (γ τ) + inner ℝ (vx τ (γ τ)) (γ' τ)) MeasureTheory.volume s t)
    (h_int_l : IntervalIntegrable (fun τ => l τ + α τ) MeasureTheory.volume s t) :
    v s (γ s) - v t (γ t) ≤ ∫ τ in s..t, (l τ + α τ) := by
  sorry

/-- Classical verification theorem for optimal feedback trajectories: if `u` solves
`-∂_t u + H(τ, x, ∇_x u) = 0` along `γ*` and `γ*'(τ) = -G(τ, γ*(τ), ∇_x u(τ, γ*(τ)))` where
`l*(τ) = ⟪G, ∇_x u⟫ - H(τ, γ*(τ), ∇_x u)`, then `u(s, γ*(s)) = ∫_s^t l*(τ) dτ + u(t, γ*(t))`
(Evans 2010 §10.3.3 "Design of optimal controls", p. 600, eq. (41)-(42)). -/
theorem classical_verification_eq_along_feedback {d : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ut : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ux : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γStar γStar' : ℝ → EuclideanSpace ℝ (Fin d))
    {s t : ℝ} (hst : s ≤ t)
    (h_chain : ∀ τ ∈ Set.Icc s t,
      HasDerivWithinAt (fun r => u r (γStar r))
        (ut τ (γStar τ) + inner ℝ (ux τ (γStar τ)) (γStar' τ)) (Set.Icc s t) τ)
    (h_hjb : ∀ τ ∈ Set.Icc s t, -ut τ (γStar τ) + H τ (γStar τ) (ux τ (γStar τ)) = 0)
    (h_fb : ∀ τ ∈ Set.Icc s t, γStar' τ = -G τ (γStar τ) (ux τ (γStar τ)))
    (h_int : IntervalIntegrable
      (fun τ => inner ℝ (G τ (γStar τ) (ux τ (γStar τ))) (ux τ (γStar τ)) -
        H τ (γStar τ) (ux τ (γStar τ))) MeasureTheory.volume s t) :
    u s (γStar s) =
      (∫ τ in s..t,
        (inner ℝ (G τ (γStar τ) (ux τ (γStar τ))) (ux τ (γStar τ)) -
          H τ (γStar τ) (ux τ (γStar τ)))) + u t (γStar t) := by
  sorry

/-! ## Group C3: Hopf-Lax Jensen Reduction, Attainment, and Semigroup DPP -/

/-- Jensen reduction in the Hopf-Lax formula (Evans 2010 §3.3.2 Theorem 4, p. 123, eq. (18)-(20)):
for convex `L : E → ℝ` and any differentiable curve `w : ℝ → E` on `[0, t]` (`0 < t`),
the straight-line chord cost `t * L ((w t - w 0) / t) + g (w 0)` bounds the action functional
`(∫ s in (0 : ℝ)..t, L (w' s)) + g (w 0)` from below. -/
theorem hopf_lax_chord_le_action {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L g : E → ℝ) (w w' : ℝ → E) {t : ℝ} (ht : 0 < t)
    (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_cont : Continuous L)
    (hw_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt w (w' s) (Set.Icc 0 t) s)
    (hw'_int : MeasureTheory.IntegrableOn w' (Set.Ioc 0 t) MeasureTheory.volume)
    (hLw'_int : MeasureTheory.IntegrableOn (fun s => L (w' s)) (Set.Ioc 0 t) MeasureTheory.volume) :
    t * L (t⁻¹ • (w t - w 0)) + g (w 0) ≤ (∫ s in (0 : ℝ)..t, L (w' s)) + g (w 0) := by
  sorry

/-- Attainment of the Hopf-Lax minimum (Evans 2010 §3.3.2 Theorem 4 Step 3, p. 124):
if `L` has superlinear power lower bound `c₁ ‖v‖^r - C₁ ≤ L v` (`1 < r`, `0 < c₁`) and is
lower semicontinuous, and `g` is lower semicontinuous and Lipschitz, then
for every `(t, x)` with `0 < t` there exists `y*` minimizing `y ↦ t * L ((x - y) / t) + g y`. -/
theorem hopf_lax_exists_minimizer {d : ℕ}
    (L g : EuclideanSpace ℝ (Fin d) → ℝ) {r c₁ C₁ Lip : ℝ}
    (hr : 1 < r) (hc₁ : 0 < c₁) (hLip : 0 ≤ Lip)
    (hL_lsc : LowerSemicontinuous L)
    (hL_coer : ∀ v, c₁ * ‖v‖ ^ r - C₁ ≤ L v)
    (hg_lsc : LowerSemicontinuous g)
    (hg_lip : ∀ x y, |g x - g y| ≤ Lip * ‖x - y‖)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ yStar : EuclideanSpace ℝ (Fin d),
      ∀ y : EuclideanSpace ℝ (Fin d),
        t * L (t⁻¹ • (x - yStar)) + g yStar ≤ t * L (t⁻¹ • (x - y)) + g y := by
  sorry

/-- Semigroup Dynamic Programming Principle for the Hopf-Lax value function
(Evans 2010 §3.3.2 Lemma 1, p. 124, eq. (22)): for convex continuous superlinear `L : E → ℝ`,
Lipschitz `g : E → ℝ`, and `0 < s < t`, the Hopf-Lax infimum at time `t` equals the one-step
Hopf-Lax infimum over `(t - s)` applied to the value function at time `s`. -/
theorem hopf_lax_semigroup_dpp {d : ℕ}
    (L g : EuclideanSpace ℝ (Fin d) → ℝ) {r c₁ C₁ Lip : ℝ}
    (hr : 1 < r) (hc₁ : 0 < c₁) (hLip : 0 ≤ Lip)
    (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_cont : Continuous L)
    (hL_coer : ∀ v, c₁ * ‖v‖ ^ r - C₁ ≤ L v)
    (hg_lip : ∀ x y, |g x - g y| ≤ Lip * ‖x - y‖)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x : EuclideanSpace ℝ (Fin d)) :
    (⨅ y : EuclideanSpace ℝ (Fin d), t * L (t⁻¹ • (x - y)) + g y) =
      ⨅ z : EuclideanSpace ℝ (Fin d),
        (t - s) * L ((t - s)⁻¹ • (x - z)) +
          (⨅ y : EuclideanSpace ℝ (Fin d), s * L (s⁻¹ • (z - y)) + g y) := by
  sorry

end PDEBase.Control
```

---

## 4. Deliverable Groups (Smallest Useful First, with `book/structure.toml` Chapters)

Each group contains 3 to 6 results and is ordered so that earlier groups immediately unblock the papers' estimates (`GomesUcer2026`, `GomesRicciardi2026`, `GomesPimentelSanchezMorgado2015-2016`).

### Group C1: Signed Legendre Lagrangian, Growth Transfer, and Momentum Identity (6 results)
- **Book chapter (`book/structure.toml`):** Part II, `PDEBase/Control` (*Deterministic and Stochastic Optimal Control*)
- **Target file:** `lean/PDEBase/Control/Lagrangian.lean` (Challenge: `Challenges/PDEBase/Control/Lagrangian.lean`)
- **Dependencies:** `AnalysisBase/Spec/Convex/Basic.lean` (on `main`) and `AnalysisBase.Convex.conjugate_power_bounds` (`GR-AFFINE-POWER`, or self-contained 10-line wrapper).
- **Results:**
  1. `lagrangian_fenchel_young`: Pointwise `EReal` Fenchel–Young inequality $-\langle p, v \rangle - H(x, p) \le H^*(x, \operatorname{innerSL}_{\mathbb{R}}(-v))$.
  2. `lagrangian_fenchel_young_toReal`: Real-valued Fenchel–Young inequality when $L(x, v) \ne \top$.
  3. `lagrangian_lower_bound_of_at_zero`: Lower bound $-c \le -H(x, 0) \le L(x, v)$ from $H(x, 0) \le c$ (Gomes–Üçer Assumption 3A `onH.Lagrangianlowerbound`, lines 845–855).
  4. `lagrangian_zero_velocity_le`: Stationary-velocity upper bound $L(x, 0) \le C$ from $-C \le H(x, p)$ (Gomes–Üçer Remark lines 1819–1820).
  5. `lagrangian_power_bounds`: Two-sided $r'$-power growth bounds and finiteness of $L(x, v) = H^*(x, -v)$ from $r$-power growth of $H$ (Gomes–Ricciardi Remark 2.1 `rem21`, lines 631–636).
  6. `momentum_lagrangian_eq_conjugate`: Subgradient identity $L(x, -G(x, p)) = \langle G(x, p), p \rangle - H(x, p)$ linking the velocity-form Lagrangian and momentum-form Lagrangian $\hat{L}(x, p)$ (GPS 2015 `hatele`–`ele`, lines 392–403; Gomes–Ricciardi lines 822–826; Evans §3.3.2 Theorem 3 eq. (16)).

### Group C2: Pathwise HJB Subsolution Action Bounds & Classical Verification (5 results)
- **Book chapter (`book/structure.toml`):** Part II, `PDEBase/Control` (*Deterministic and Stochastic Optimal Control*)
- **Target file:** `lean/PDEBase/Control/Verification.lean` (Challenge: `Challenges/PDEBase/Control/Verification.lean`)
- **Dependencies:** Group C1 + Mathlib `FundThmCalculus.lean`.
- **Results:**
  1. `pathwise_hjb_subsolution_action_le`: Differential and integral action inequality $v(s, \gamma(s)) - v(t, \gamma(t)) \le \int_s^t (l(\tau) + \alpha(\tau))\,d\tau$ along an arbitrary differentiable trajectory $\gamma$ for a classical subsolution of $-v_t + H(t, x, \nabla_x v) \le \alpha$ (Gomes–Ricciardi `lem:holder`, lines 1705–1712).
  2. `subsolution_lower_bound_of_lagrangian_lower_bound`: For a classical HJB subsolution with $\alpha \le 0$ and terminal bound $u_T(y) \le v(T, y)$, if $L(t, x, \dot{\gamma}) \ge -c$ along an admissible trajectory reaching $y = \gamma(T)$, or if $\dot{\gamma} = -G(t, \gamma, \nabla_x v)$ realizes equality, then $\inf u_T - c(T - s) \le v(s, x)$ (Gomes–Üçer lines 850–855, 1822).
  3. `stationary_trajectory_action_upper_bound`: Evaluating the pathwise subsolution inequality along the constant curve $\gamma(\tau) \equiv x$ ($\dot{\gamma} \equiv 0$) yields $v(s, x) \le v(t, x) + \int_s^t ((L(\tau, x, 0)).\text{toReal} + \alpha(\tau, x))\,d\tau$ (Gomes–Üçer Remark lines 1819–1820; Evans §3.3.2 Lemma 2 eq. (29)).
  4. `classical_verification_eq_along_feedback`: Exact action identity $u(s, \gamma^*(s)) = \int_s^t \hat{L}(\tau, \gamma^*(\tau), \nabla_x u(\tau, \gamma^*(\tau)))\,d\tau + u(t, \gamma^*(t))$ along a feedback trajectory $\dot{\gamma}^* = -G(\tau, \gamma^*, \nabla_x u)$ of $-u_t + H(\tau, x, \nabla_x u) = 0$ (Evans §10.3.3 p. 600, eq. (41)–(42)).
  5. `classical_verification_minimizes_action`: Combining (1) and (4), the feedback trajectory $\gamma^*$ minimizes the Bolza action $\int_s^T L(\tau, \gamma(\tau), \dot{\gamma}(\tau))\,d\tau + u(T, \gamma(T))$ over all admissible curves $\gamma$ starting at $\gamma(s) = \gamma^*(s)$ (Evans §10.3.3 p. 600).

### Group C3: Hopf–Lax Formula, Optimal Straight-Line Trajectories, and Semigroup DPP (5 results)
- **Book chapter (`book/structure.toml`):** Part II, `PDEBase/Control` (*Deterministic and Stochastic Optimal Control*)
- **Target file:** `lean/PDEBase/Control/HopfLax.lean` (Challenge: `Challenges/PDEBase/Control/HopfLax.lean`)
- **Dependencies:** Mathlib `ConvexOn.map_average_le` (`Mathlib/Analysis/Convex/Integral.lean`) and `LowerSemicontinuous.exists_isMinOn`.
- **Results:**
  1. `hopf_lax_chord_le_action`: By Jensen's inequality along $[0, t]$, $t L(\frac{w(t) - w(0)}{t}) + g(w(0)) \le \int_0^t L(\dot{w}(s))\,ds + g(w(0))$ for every $C^1$ curve $w$ (Evans §3.3.2 Theorem 4, p. 123, eq. (18)–(20)).
  2. `hopf_lax_action_eq_chord_inf`: The infimum of the Bolza action over $C^1$ curves ending at $w(t) = x$ equals the finite-dimensional Hopf–Lax infimum $\inf_{y \in \mathbb{R}^d} \{t L(\frac{x-y}{t}) + g(y)\}$ (Evans §3.3.2 Theorem 4, p. 123, eq. (21)).
  3. `hopf_lax_exists_minimizer`: Under superlinear power coercivity $c_1 \|v\|^r - C_1 \le L(v)$ ($r > 1$) and Lipschitz $g$, the Hopf–Lax infimum is attained at some $y^* \in \mathbb{R}^d$, so the straight-line trajectory $w^*(s) = y^* + \frac{s}{t}(x - y^*)$ is an optimal trajectory (Evans §3.3.2 Theorem 4 Step 3, p. 124).
  4. `hopf_lax_semigroup_dpp`: Dynamic Programming Principle for the Hopf–Lax value function: for $0 < s < t$, $u(x, t) = \inf_{z \in \mathbb{R}^d} \{(t-s) L(\frac{x-z}{t-s}) + u(z, s)\}$ (Evans §3.3.2 Lemma 1, p. 124, eq. (22)).
  5. `hopf_lax_lipschitz`: Spatial and temporal Lipschitz continuity of the Hopf–Lax value function under Lipschitz $g$ and superlinear $L$ (Evans §3.3.2 Lemma 2, p. 126, eq. (28)–(30)).

### Group C4: Controlled ODE Trajectories, General DPP, and Value Function Estimates (4 results)
- **Book chapter (`book/structure.toml`):** Part II, `PDEBase/Control` (*Deterministic and Stochastic Optimal Control*)
- **Target file:** `lean/PDEBase/Control/DynamicProgramming.lean` (Challenge: `Challenges/PDEBase/Control/DynamicProgramming.lean`)
- **Dependencies:** Mathlib `dist_le_of_trajectories_ODE` (`Mathlib/Analysis/ODE/Gronwall.lean`).
- **Results:**
  1. `controlled_ode_trajectory_dist_le`: Uniform Gronwall stability $\|x_1(s) - x_2(s)\| \le \|x_1(t) - x_2(t)\| e^{K(s-t)}$ for trajectories solving $\dot{x}_i(s) = f(x_i(s), a(s))$ under uniform spatial Lipschitz constant $K$ (Evans §10.3.3 Lemma Step 2, p. 595, eq. (16)–(18)).
  2. `bolza_dynamic_programming`: Abstract Dynamic Programming Principle for the finite-horizon Bolza cost over concatenated admissible trajectory/control pairs on $[t, t+h]$ and $[t+h, T]$ (Evans §10.3.2 Theorem 1, p. 592, eq. (7)).
  3. `optimal_control_value_bounded`: Uniform bound $|u(x, t)| \le (T - t)\|r\|_\infty + \|g\|_\infty$ for the optimal control value function under bounded running and terminal costs (Evans §10.3.3 Lemma Step 1, p. 595, eq. (15)).
  4. `optimal_control_value_lipschitz`: Joint $(x, t)$-Lipschitz estimate $|u(x, t) - u(\hat{x}, \hat{t})| \le C(\|x - \hat{x}\| + |t - \hat{t}|)$ using `controlled_ode_trajectory_dist_le` and `bolza_dynamic_programming` (Evans §10.3.3 Lemma Steps 2–3, pp. 595–596, eq. (19)–(21)).

### Group C5: PDE / Fokker–Planck Duality Verification ("Stochastic Lax–Hopf Estimates") (3 results)
- **Book chapter (`book/structure.toml`):** Part II, `PDEBase/Control` (*Deterministic and Stochastic Optimal Control*)
- **Target file:** `lean/PDEBase/Control/LaxHopfDuality.lean` (Challenge: `Challenges/PDEBase/Control/LaxHopfDuality.lean`)
- **Dependencies:** Group C1 (`lagrangian_fenchel_young_toReal`, `momentum_lagrangian_eq_conjugate`) + `FundThmCalculus.lean`.
- **Results:**
  1. `pde_lax_hopf_subsolution_le` (GPS 2015 Proposition 4.1 `plb`, `cpde_final.tex` lines 634–669; GPS 2016 Proposition 3.1 `plb`, `super-April2015.tex` lines 535–555): Given a time-differentiable pairing $s \mapsto \int u(s, x)\zeta(s, x)\,dx$ where $-u_s + H(x, \nabla u) - \Delta u \le g$ and $\zeta_s + \operatorname{div}(b\zeta) - \Delta \zeta = 0$ with $\zeta \ge 0$ (abstracted via the spatial integration-by-parts identity $\int \Delta u \, \zeta = \int u \, \Delta \zeta$ and $\int (\nabla u \cdot b)\zeta = -\int u \operatorname{div}(b\zeta)$), the Fenchel–Young bound $-H(x, \nabla u) - b \cdot \nabla u \le L(x, b)$ yields
     $$\int u(t, x)\zeta(t, x)\,dx \le \int_t^T \int \bigl(L(x, b(s, x)) + g(s, x)\bigr)\zeta(s, x)\,dx\,ds + \int u(T, x)\zeta(T, x)\,dx.$$
  2. `pde_lax_hopf_feedback_eq` (GPS 2015 `cpde_final.tex` line 674; GPS 2016 `super-April2015.tex` line 555): When $-u_s + H(x, \nabla u) - \Delta u = g$ holds with equality and $b(s, x) = -D_p H(x, \nabla u(s, x))$, `momentum_lagrangian_eq_conjugate` gives $L(x, b) = D_p H(x, \nabla u)\cdot \nabla u - H(x, \nabla u)$ and the Lax–Hopf inequality holds with equality.
  3. `hopf_cole_lax_hopf_lower_bound` (GPS 2015 Proposition 15.1 `lhw`, `cpde_final.tex` lines 2362–2373): For $w = \ln m$ satisfying $w_s = \operatorname{div}(D_p H) + D_p H \cdot \nabla w + |\nabla w|^2 + \Delta w$ and $\zeta_s + \operatorname{div}(b\zeta) = \Delta \zeta$ ($\zeta \ge 0$), the elementary quadratic duality $-\frac{1}{4}|b - D_p H|^2 \le (D_p H - b)\cdot \nabla w + |\nabla w|^2$ yields
     $$\int w(T, x)\zeta(T, x)\,dx \le \int w(t, x)\zeta(t, x)\,dx + \int_t^T \int \left(\frac{1}{4}|b - D_p H|^2 + \operatorname{div}(D_p H)\right)\zeta\,dx\,ds.$$

*(Note: Gomes–Ricciardi Proposition 2.6 `prop_regM`, which is listed under `PDEBase/Control` in `GomesRicciardi2026-graph.md` line 107, is already planned as `finite_action_memLp` in `docs/GR_VARIATIONAL_PLAN.md` Group G9; once Group G5 `perspective` lands in `AnalysisBase/Convex`, `prop_regM` can either live in `AnalysisBase/Convex/PerspectiveAction.lean` or `PDEBase/Control/Lagrangian.lean` as a 1-lemma corollary of `lagrangian_power_bounds` + Hölder's inequality.)*

---

## 5. Imprecisions and Convention Differences in the Sources (For Owner Review)

1. **Opposite Sign Conventions for the Lagrangian $L(x, v)$ Between Evans (2010) and the MFG Papers:**
   - In **Evans (2010)** §3.3.2 (p. 120, eq. (13)–(14)), the forward-in-time Hamilton–Jacobi equation is $u_t + H(Du) = 0$ and the Legendre transform is defined with the **standard sign** $H(p) = L^*(p) = \sup_v \{p \cdot v - L(v)\}$, $L(v) = H^*(v) = \sup_p \{p \cdot v - H(p)\}$, so the optimal velocity is $\dot{x} = +DH(p)$.
   - In **all six registered MFG papers** (`GomesRicciardi2026` line 459 `legtransH`, `GomesUcer2026` line 848, `FerreiraGomesUcer2025` line 552, `FerreiraGomesTada2021` line 295, `GPS 2015` line 397 `ele`, `GPS 2016` line 315), the backward-in-time HJB equation is written $-u_t + H(x, Du) = f$ and the Lagrangian is defined with a **minus sign** on the velocity pairing:
     $$L(x, v) = H^*(x, -v) = \sup_p \{-p \cdot v - H(x, p)\},$$
     so the optimal velocity/drift is $\dot{x} = -D_p H(x, \nabla u)$ and the momentum-form Lagrangian is $\hat{L}(x, p) = D_p H(x, p)\cdot p - H(x, p) = L(x, -D_p H(x, p))$.
   - *Resolution in this plan:* `AnalysisBase.Convex.conjugate` uses the standard convex-analysis sign $\sup_p \{\langle p^*, p \rangle - H(p)\}$ (matching Evans §3.3.2), while `PDEBase/Control` passes `innerSL ℝ (-v)` to `conjugate` for the MFG signed Lagrangian $L(x, v) = H^*(x, -v)$. This makes the sign convention completely explicit in every theorem signature and avoids any conflict between `AnalysisBase/Convex` and the MFG papers.
2. **Measurable Controls vs. Classical ODE Solutions in Evans §10.3.1–10.3.2:**
   - In Evans §10.3.1 (p. 591, eq. (1)–(3)), the admissible control set is defined as $\mathcal{A} = \{a : [0, T] \to A \text{ measurable}\}$, while the controlled ODE is written $\dot{x}(s) = f(x(s), a(s))$ ($t < s < T$). For a general measurable $a(\cdot)$, $s \mapsto f(x, a(s))$ is only measurable (not continuous) in $s$, so $x(\cdot)$ is an **absolutely continuous Carathéodory solution** satisfying $\dot{x}(s) = f(x(s), a(s))$ for a.e. $s \in (t, T)$ rather than everywhere, and Mathlib's `IsPicardLindelof` (which assumes continuity in time) does not apply directly without a Carathéodory extension or restricting $\mathcal{A}$ to piecewise-continuous controls.
   - However, Mathlib's `dist_le_of_trajectories_ODE` (`Mathlib/Analysis/ODE/Gronwall.lean`) only assumes `HasDerivWithinAt` on `[t, T]` (or right derivatives), and in `Group C4` we hypothesize trajectories `(x, a)` satisfying the ODE derivative relation directly, which avoids needing a Carathéodory existence theorem while faithfully capturing Evans §10.3.2 Theorem 1 and §10.3.3 Lemma.
3. **Existence of Optimal Controls in Evans §10.3 vs. §3.3.2:**
   - Evans §10.3 does **not** prove an existence theorem for an optimal measurable control $a^*(\cdot) \in \mathcal{A}$ in the general nonconvex controlled ODE setting $\dot{x} = f(x, a)$ (which in general requires convexity of the velocity-cost epigraph $\{(f(x, a), r(x, a) + \eta) \mid a \in A, \eta \ge 0\}$ and Filippov's measurable selection lemma). Instead, Evans proves:
     1. Existence of an explicit optimal straight-line trajectory in the convex calculus-of-variations / Hopf–Lax setting (§3.3.2 Theorem 4, p. 123);
     2. Verification of optimality for feedback controls when the value function is smooth (§10.3.3 "Design of optimal controls", p. 600, eq. (41)–(42)).
   - The MFG papers only use (1), (2), and the weak-LSC/compactness direct method for the relaxed measure-flux pair $(m, w)$ in `GomesRicciardi2026` (`teo:ex_mfg`, planned in `POTENTIAL-PLAN`), never Filippov's lemma.
4. **"Stochastic Optimal Control" Citations in GPS (2015, 2016) (`soc`, `plb`, `eq:laxw`, `lhw`):**
   - In `cpde_final.tex` (lines 620–630 and 2345–2359) and `super-April2015.tex` (lines 535–555), the authors motivate Proposition 4.1 (`plb`) and Proposition 15.1 (`lhw`) by writing the stochastic optimal control formulas $u^\varepsilon(x, t) = \inf_{\mathbf{v}} \mathbb{E}[\dots]$ driven by $d\mathbf{x} = \mathbf{v}\,ds + \sqrt{2}\,dW_s$ and citing Fleming–Soner (`flemingControlledMarkovProcesses2006`).
   - Crucially, **neither paper uses stochastic processes or Itô's formula in the actual proof**: the proof of `plb` (`cpde_final.tex` lines 655–669) and the proof of `lhw` (`cpde_final.tex` lines 2368–2373) are purely deterministic PDE duality computations against a smooth solution $\zeta$ of the forward Fokker–Planck equation $\zeta_s + \operatorname{div}(b\zeta) = \Delta \zeta$. Formalizing them as PDE duality theorems in `Group C5` is 100% faithful to the papers' proofs and requires zero stochastic calculus infrastructure.
5. **Minor Typo in Evans §10.3.2 Proof of Theorem 1 (p. 593, eq. (11)):**
   - On printed p. 593 of Evans (2010), eq. (11) defines the stitched control as
     $$\bar{a}(s) := \begin{cases} a_1(s) & \text{if } t \le s \le t+h \\ a_2(s) & \text{if } t+h < s \le T \end{cases}$$
     and then line 20 of p. 593 writes "We next use the control $a(\cdot) = \tilde{a}(\cdot)$ in (6)...", switching notation from $\bar{a}$ to $\tilde{a}$ mid-proof. This is harmless in formalization.
