# Plan: Lasry–Lions Uniqueness Theorems for Mean-Field Games on the Torus (`LASRY-LIONS-PLAN`)

This document plans the formalization of the Lasry–Lions uniqueness theorems for mean-field games
(MFG) on the periodic torus $\mathbb{T}^d$: stationary and time-dependent, first and second order,
for classical solutions (paired with classical or weak Fokker–Planck/transport equations), together
with the shared monotonicity argument and classical Hamilton–Jacobi–Bellman (HJB) comparison
principles they rely on.

---

## 1. What the Papers, `plan.md`, and Evans (2010) Need

### 1.1 Representative MFG Target in `plan.md` §14

In `plan.md` §14 ("Representative MFG Target", lines 1000–1012), the project specifies the anchor
stationary second-order uniqueness statement on $\mathbb{T}^d$:

- **System (`plan.md` lines 1004–1007):**
  $$-\nu \Delta u + H(x, Du) + \lambda = F(x, m) \quad \text{in } \mathbb{T}^d,$$
  $$\int_{\mathbb{T}^d} m\bigl(-\nu \Delta \varphi + D_p H(x, Du) \cdot D\varphi\bigr)\,dx = 0
    \quad \text{for all } \varphi \in C^2(\mathbb{T}^d).$$
- **Hypotheses (`plan.md` lines 1002–1009):**
  - $\nu > 0$ (or $\nu \ge 0$ for the density uniqueness pairing itself);
  - $u \in C^2(\mathbb{T}^d)$, $m \in C(\mathbb{T}^d)$ with $m \ge 0$ and $\int_{\mathbb{T}^d} m = 1$,
    $\lambda \in \mathbb{R}$;
  - $H \in C^1(\mathbb{T}^d \times \mathbb{R}^d)$, convex in $p$ for each $x \in \mathbb{T}^d$;
  - $F$ strictly monotone on admissible densities:
    $$\int_{\mathbb{T}^d} \bigl(F(x, m_1(x)) - F(x, m_2(x))\bigr)\bigl(m_1(x) - m_2(x)\bigr)\,dx > 0
      \quad \text{for } m_1 \ne m_2.$$
- **Conclusion and split (`plan.md` lines 1010–1012):**
  - Primary conclusion: any two solutions $(u_1, m_1, \lambda_1)$ and $(u_2, m_2, \lambda_2)$ have
    $m_1 = m_2$.
  - Uniqueness of $(u, \lambda)$ modulo additive constants on $u$ is explicitly designated a
    **separate statement** (`plan.md` lines 1011–1012).

---

### 1.2 Survey of the Project's Papers (with Exact File and Line Citations)

#### (A) Gomes–Pimentel–Sánchez-Morgado 2015 (`GPM2`) and 2016 (`GPM3`) — Time-Dependent Second-Order Classical MFG on $\mathbb{T}^d$

- **Sources:**
  - `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex` (subquadratic Hamiltonians)
  - `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex` (superquadratic Hamiltonians)
  - `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` (lines 23–28, 368–371)
- **System and boundary conditions:**
  - Parabolic separated MFG system on $\mathbb{T}^d \times [0, T]$ (`cpde_final.tex` eq. `(eq:smfg0)`,
    lines 220–225; `super-April2015.tex` eq. `(eq:smfg0)`, lines 219–223):
    $$-u_t + H(x, Du) = \Delta u + g(m), \qquad m_t - \operatorname{div}(D_p H(x, Du)\,m) = \Delta m.$$
  - Initial-terminal value problem (`cpde_final.tex` eq. `(itvp)`, lines 229–235;
    `super-April2015.tex` eq. `(itvp)`, lines 224–230):
    $$u(x, T) = u_0(x), \qquad m(x, 0) = m_0(x),$$
    with $m_0 \in C^\infty(\mathbb{T}^d)$, $m_0 > 0$, $\int_{\mathbb{T}^d} m_0\,dx = 1$, and
    $u_0 \in C^\infty(\mathbb{T}^d)$.
- **Structural assumptions used for uniqueness:**
  - Assumption (A2) (`cpde_final.tex` line 326; `super-April2015.tex` line 325): $g : \mathbb{R}^+ \to \mathbb{R}$
    is smooth (`C^\infty`) and strictly increasing ($g' \ge 0$, or strictly increasing for strict
    coupling monotonicity).
  - Assumption (A3) (`cpde_final.tex` lines 328–329; `super-April2015.tex` lines 327–328): $H(x, p)$
    is strictly convex in $p$ ($D^2_{pp} H(x, p) > 0$, or uniform convexity $D^2_{pp} H \ge \beta I$).
- **How uniqueness is invoked:**
  - `cpde_final.tex` Theorem 1.1 (`teo:intro1`, lines 272–277) states that `(eq:smfg0)`–`(itvp)` has
    a **unique classical solution**; line 279 states: *"The uniqueness part of the Theorem follows
    from the results in \cite{ll2,ll3}"* without giving an inline proof.
  - `super-April2015.tex` Theorem 1.1 (`teo:intro2`, lines 267–269) states existence of a smooth
    ($C^\infty$) solution with $m > 0$; line 271 states: *"We observe that uniqueness of solutions
    to \eqref{eq:smfg0}-\eqref{itvp} follows from earlier results in \cite{ll1,ll2}."*
  - For the HJB maximum/comparison principle on $\mathbb{T}^d \times [0, T]$, `cpde_final.tex`
    Proposition 5.1 (`plest`, lines 810–840) uses the linear-in-time barrier
    $t \mapsto \|g_\varepsilon\|_\infty(T - t) + \|u(\cdot, T)\|_\infty$ and evaluates at an
    interior/initial extremum $(x_0, t_0)$ where $Du = 0$, $\Delta u \le 0$ (or $\ge 0$), and
    $u_t \le 0$ (lines 826–839).

#### (B) Ferreira–Gomes–Tada 2021 (`FeGoTa21`) — Time-Dependent Classical & Regularized Uniqueness on $\mathbb{T}^d$

- **Sources:**
  - `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`
  - `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md` (lines 118–266)
- **System and assumptions:**
  - Time-dependent degenerate second-order (`-\operatorname{Tr}(A(x) D^2 u)`) and elliptic-regularized
    MFG on $\Omega_T = (0, T) \times \mathbb{T}^d$ with separated coupling $g(m, h(\boldsymbol{m}))$
    (`FGT_Jan2020.tex` eq. `(MFG1)`, lines 234–245).
  - Assumption H2 (`Hconv`, lines 752–773): convexity of $p \mapsto H(x, t, p)$ and the gradient
    inequality
    $$H(x, t, p_2) - H(x, t, p_1) \ge D_p H(x, t, p_1) \cdot (p_2 - p_1) + \gamma(x)|p_2 - p_1|^2$$
    (`Hconv2`, lines 768–773).
  - Assumption C2 (`gint`, lines 780–795): integral coupling monotonicity
    $$\int_{\Omega_T} \bigl(g(m_1, h(\boldsymbol{m}_1)) - g(m_2, h(\boldsymbol{m}_2))\bigr)(m_1 - m_2)\,dx\,dt \ge 0.$$
  - Operator monotonicity (`Hmono`, lines 880–895): combines `Hconv2` and `gint` to show that the
    full MFG operator $F$ is monotone in $L^2(\Omega_T) \times L^2(\Omega_T)$.
- **Uniqueness theorems:**
  - **Proposition 5.4 (`ExiUniS1`, proof lines 1804–1869):** Uniqueness of regularized weak solutions
    $(m_1, u_1) = (m_2, u_2)$ via the cross-testing energy identity (`eq:5.20`–`eq:5.22`, lines 1811–1837),
    the Bregman convexity inequality for $H$ (lines 1840–1850), and the boundary cancellation from
    $m_1(0) = m_2(0) = m_0$ and $u_1(T) = u_2(T) = u_T$.
  - **Proposition 7.3 (`ECS1`, lines 2388–2423):** **Uniqueness of classical solutions** under strict
    $L^2$-monotonicity of $g$ (`stmono1`, lines 2394–2397):
    $$\int_0^T \int_{\mathbb{T}^d} \bigl(g(m_1, h(\boldsymbol{m}_1)) - g(m_2, h(\boldsymbol{m}_2))\bigr)
      (m_1 - m_2)\,dx\,dt > 0 \quad \text{for } m_1 \ne m_2.$$
    Cross-testing the classical HJB and Fokker–Planck equations (lines 2401–2416) gives $m_1 = m_2$;
    subtracting the two HJB equations once $m_1 = m_2$ yields a parabolic PDE for $\bar u = u_1 - u_2$
    with $\bar u(x, T) = 0$, from which the maximum principle gives $u_1 = u_2$ (lines 2417–2422).

#### (C) Ferreira–Gomes–Üçer 2025 (`ferreiraSolvingMeanFieldGames2025`) — Stationary First-Order Discounted Non-Separated MFG on $\mathbb{T}^d$

- **Sources:**
  - `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`
  - `paper_registry/analysis/FerreiraGomesUcer2025.md` (lines 48–75, 297)
  - Existing spec in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Hamiltonian.lean`
    and `Solutions.lean`
- **System (`FGU-monotone_revised.tex` Problem 1.1, lines 225–234; Definition 1.2 `def:strong`, lines 261–278):**
  $$-u(x) - H(x, Du(x), m(x)) + V(x) \le 0 \quad \text{in } \mathbb{T}^d \quad (= 0 \text{ on } \{m > 0\}),$$
  $$m(x) - \operatorname{div}\bigl(m(x)\,D_p H(x, Du(x), m(x))\bigr) - 1 = 0 \quad \text{in } \mathcal{D}'(\mathbb{T}^d).$$
- **Joint Lasry–Lions monotonicity condition (`onH.monotone`, Assumption 2.1, lines 420–432, eq. `(hmon)` lines 423–428):**
  For all $x \in \mathbb{T}^d$, $m_1, m_2 \in \mathbb{R}^+$, and $p_1, p_2 \in \mathbb{R}^d$,
  $$\bigl(-H(x, p_1, m_1) + H(x, p_2, m_2)\bigr)(m_1 - m_2)
    + \bigl(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\bigr) \cdot (p_1 - p_2) \ge 0.$$
  Line 418 notes that `(hmon)` *"is the standard assumption introduced in \cite{ll2} to establish
  the uniqueness of solutions."*
- **Consequences of `(hmon)` (`rmk:cxty`, Remark 2.2, lines 433–443):**
  1. Setting $p_1 = p_2 = p$ gives $(-H(x, p, m_1) + H(x, p, m_2))(m_1 - m_2) \ge 0$, so
     $m \mapsto H(x, p, m)$ is nonincreasing on $\mathbb{R}^+$ (lines 435–437).
  2. Setting $m_1 = m_2 = m > 0$ gives $(D_p H(x, p_1, m) - D_p H(x, p_2, m)) \cdot (p_1 - p_2) \ge 0$,
     so $p \mapsto D_p H(x, p, m)$ is monotone and $p \mapsto H(x, p, m)$ is convex (lines 438–442).
- **Integral pairing (`subs:solutions`, lines 846–894, eqs. at lines 882–893):**
  Testing the transport equation against $\tilde u - u$ and combining with the HJB complementarity
  inequality produces the nonnegativity of the integral of the `(hmon)` expression over $\mathbb{T}^d$,
  showing that every strong solution is a variational weak solution.

#### (D) Gomes–Üçer 2026 (`gomesFirstOrderTimeDependent2026`) — Time-Dependent First-Order Non-Separated MFG on $(0, T) \times \mathbb{T}^d$

- **Sources:**
  - `literature/papers/GomesUcer2026/main.tex` and `appendices.tex`
  - `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md` (lines 17–117)
  - `paper_registry/analysis/GomesUcer2026-graph.md`
- **System (`main.tex` Problem 1.1 `prob.mfg`, lines 204–219; Definition 1.2 `def:strong`, lines 242–264):**
  On $Q = (0, T) \times \mathbb{T}^d$,
  $$\partial_t m - \operatorname{div}\bigl(m D_p H(t, x, Du, m)\bigr) = 0, \qquad m(0, x) = m_0(x),$$
  $$-\partial_t u + H(t, x, Du, m) \le 0 \quad (= 0 \text{ on } \{m > 0\}), \qquad u(T, x) = u_T(x).$$
- **Assumptions and monotonicity lemmas:**
  - Assumption 1 (`onH.monotone`, lines 539–549, eq. `hmon`) and Remark 2.1 (`rmk:cxty`, lines 555–559):
    time-dependent version of `(hmon)`.
  - Lemma 2.2 (`strong.is.weak`, lines 563–593): spacetime Lasry–Lions integration-by-parts pairing
    with initial/terminal boundary terms at $t = 0$ and $t = T$.
  - **Assumption $1^+$ (`onH.strict-monotone`, lines 599–601):** Strict inequality in `(hmon)`
    whenever $m_1 \ne m_2$.
- **Uniqueness results:**
  - **HJB comparison and uniqueness of the value function on $\{m > 0\}$:**
    - Prototype in `appendices.tex`: Lemma A.1 (`lem:maximal`, lines 13–98) and Corollary A.2
      (`cor:initial-uniqueness`, lines 101–165) show that for any subsolution $\tilde u$ of HJB and
      any solution $(m, u)$ paired via the transport equation with $m \ge 0$, convexity of $H$ in $p$
      implies $\int_{\mathbb{T}^d} m_0(x)(\tilde u(0, x) - u(0, x))\,dx \le 0$; if both $(m, u_1)$
      and $(m, u_2)$ share the same $m$, then $u_1 = u_2$ on $\{m > 0\}$ and $u_1(0, \cdot) = u_2(0, \cdot)$
      on $\{m_0 > 0\}$.
    - Main text: Lemma 6.2 (`lem:hjb-sub-under-value`, `main.tex` lines 3113–3165) and Theorem 1.7
      item (I) (`maximal-u-exists`, lines 403–415; proof lines 3275–3345).
  - **Uniqueness of the density $m$:**
    - Theorem 1.7 item (II) (`thmitem:unique.m`, lines 416–419) and Corollary 1.8 (`strong.exists`,
      lines 428–442): under Assumption $1^+$, if $(m_1, u_1)$ and $(m_2, u_2)$ are strong solutions
      (or weak/strong pair), testing with $u_1 - u_2$ (`lem:upsilontest-wo-mintegr`, lines 3731–3834)
      and applying Assumption $1^+$ yields $m_1 = m_2$ a.e. on $Q$ (lines 3836–3860).

#### (E) Gomes–Ricciardi 2026 (`gomesFirstOrderMean2026`) — First-Order Variational Uniqueness on Bounded Domains

- **Sources:**
  - `literature/papers/GomesRicciardi2026/final_version.tex` (Section 8 / `uniqueness.tex`, lines 2227–2333)
  - `paper_registry/analysis/GomesRicciardi2026-graph.md`
- **Role:** Formulated on a bounded domain $\Omega \subset \mathbb{R}^d$ with Neumann/entry boundary
  conditions rather than $\mathbb{T}^d$. Its uniqueness proof (Theorem 1.3, lines 441–444; proof lines
  2227–2333) uses strict convexity of the Lagrangian $H^*$ (`H1`) and strict coupling monotonicity
  $\int_0^T \int_\Omega (f(x, t, m_1) - f(x, t, m_2))(m_1 - m_2)\,dx\,dt \ge 0$ (`f1`, lines 618–632),
  which is the dual (Graber–Mészáros) form of the same Lasry–Lions identity.

---

### 1.3 Evans, *Partial Differential Equations* (2nd ed., 2010), Chapter 10 ("Hamilton–Jacobi Equations")

Once the Lasry–Lions monotonicity pairing establishes $m_1 = m_2 =: m$ for two classical MFG
solutions $(u_1, m_1)$ and $(u_2, m_2)$, both $u_1$ and $u_2$ solve the **same** HJB equation with
a fixed effective Hamiltonian $\tilde H(t, x, p) := H(t, x, p, m(t, x)) - F(t, x, m(t, x))$.
Uniqueness of $u$ (or of $(u, \lambda)$ modulo constants in the ergodic stationary case) is then a
pure HJB comparison/uniqueness theorem.

Relevant results in Evans (2010), Chapter 10 (printed pp. 579–606, PDF pp. 590–617):

1. **§10.1.1 Definitions (printed pp. 581–583, PDF pp. 592–594):**
   - Motivates viscosity solutions via vanishing viscosity
     $u^\varepsilon_t + H(Du^\varepsilon, x) - \varepsilon \Delta u^\varepsilon = 0$ (`(2)`, p. 580)
     and the classical calculus relations at a local maximum $(x_0, t_0)$ of $u^\varepsilon - v$:
     $$Du^\varepsilon(x_0, t_0) = Dv(x_0, t_0) \text{ `(8)`}, \quad
       u^\varepsilon_t(x_0, t_0) = v_t(x_0, t_0) \text{ `(9)`}, \quad
       -\Delta u^\varepsilon(x_0, t_0) \ge -\Delta v(x_0, t_0) \text{ `(10)`}.$$
   - Defines viscosity subsolutions (`(16)`, p. 582) and supersolutions (`(17)`, p. 582).
2. **§10.1.2 Consistency (printed pp. 583–586, PDF pp. 594–597):**
   - Shows that every classical $C^1$ solution of $u_t + H(Du, x) = 0$ is a viscosity solution
     (pp. 583–584).
   - **Lemma (Touching by a $C^1$ function, printed p. 584, eqs. `(18)`–`(19)`):** Characterizes
     differentiability of $u$ at $(x_0, t_0)$ by touching from above and below with $C^1$ functions.
   - **Theorem 1 (Consistency of viscosity solutions, printed p. 585, PDF p. 596):** If a viscosity
     solution $u$ is differentiable at $(x_0, t_0)$, then $u_t(x_0, t_0) + H(Du(x_0, t_0), x_0) = 0$.
3. **§10.2 Uniqueness (printed pp. 586–590, PDF pp. 597–601):**
   - **Lemma (Extrema at a terminal time, printed p. 586, eq. `(2)`, proved on p. 587):** Uses a
     strict time-barrier perturbation $\tilde v(x, t) := v(x, t) + \frac{\varepsilon}{T - t}$ (or the
     linear barrier $v(x, t) + \delta t$ for classical functions on $[0, T]$) so that an extremum on
     $t \in (0, T]$ gives $\tilde v_t > v_t$.
   - **Theorem 1 (Uniqueness of viscosity solution, printed p. 587, PDF p. 598):** Under the
     Lipschitz structure condition `(3)` on $H$ (`|H(p, x) - H(q, x)| \le C|p - q|` and
     `|H(p, x) - H(p, y)| \le C|x - y|(1 + |p|)`, p. 587), a bounded uniformly continuous viscosity
     solution on $\mathbb{R}^n \times [0, T]$ is unique.
4. **§10.3.3 Hamilton–Jacobi–Bellman Equation (printed pp. 595–597, PDF pp. 606–608):**
   - **Theorem 2 (A PDE for the value function, printed p. 596, eq. `(22)`):** Characterizes the
     optimal control value function via the terminal-value HJB problem
     $u_t + H(Du, x) = 0$ in $\mathbb{R}^n \times (0, T)$, $u = g$ on $\mathbb{R}^n \times \{t = T\}$.
   - **Remark (ii)–(iii) (printed p. 597, eqs. `(24)`–`(25)`):** Explains how the **terminal-value**
     problem reduces to the **initial-value** problem via time reversal $w(x, t) := u(x, T - t)$,
     reversing the sign of the time derivative (`-u_t + \tilde H(Du, x) = 0`, the exact MFG HJB
     convention), so uniqueness follows from §10.2 Theorem 1.
5. **§10.4 Problems (printed pp. 603–605, PDF pp. 614–616):**
   - **Problem 4 (printed p. 603):** Comparison / $L^\infty$-contraction
     $\sup |u^1(\cdot, t) - u^2(\cdot, t)| \le \sup |g^1 - g^2|$.
   - **Problems 10–11 (printed p. 605):** Stationary discounted Hamilton–Jacobi equation
     $\lambda u + H(Du, x) = 0$ ($\lambda > 0$).

> **Key simplification for classical solutions on the compact torus $\mathbb{T}^d$:**
> In Evans §10.2 Theorem 1, doubling of variables $\Phi(x, y, t, s)$ and the Lipschitz condition
> `(3)` on $H$ are needed only because viscosity solutions need not be differentiable at a maximum of
> $u_1 - u_2$ and because $\mathbb{R}^n$ is noncompact. For **classical** solutions on the **compact**
> torus $\mathbb{T}^d$ (or cylinder $[0, T] \times \mathbb{T}^d$), the difference $u_1 - u_2$ (minus
> the barrier $\delta(T - t)$ in the time-dependent case) is differentiable and attains its maximum at
> some point $x_0 \in \mathbb{T}^d$ (or $(t_0, x_0) \in [0, T] \times \mathbb{T}^d$). At that maximum,
> Fermat's theorem gives $Du_1 = Du_2$ directly, so $H(x_0, Du_1(x_0)) = H(x_0, Du_2(x_0))$ by
> congruence **with no continuity, convexity, or Lipschitz hypothesis on $H$ at all**, while the
> second-order term satisfies $\Delta(u_1 - u_2) \le 0$ whenever $\nu \ge 0$ ( handling first-order
> $\nu = 0$ and second-order $\nu > 0$ in a single proof).

---

## 2. What Mathlib, This Project's `lean/`, and the Sibling Repositories Already Have

### 2.1 Mathlib (`.lake/packages/mathlib`)

- **Convexity and first-order Taylor / subgradient inequalities:**
  - `ConvexOn`, `StrictConvexOn` (`Mathlib.Analysis.Convex.Basic`)
  - `MonotoneOn.convexOn_of_deriv`, `ConvexOn.monotoneOn_deriv`, `ConvexOn.deriv_le_slope`,
    `ConvexOn.slope_le_deriv`, `StrictConvexOn.deriv_lt_slope` (`Mathlib.Analysis.Convex.Deriv`)
  - `HasFDerivAt`, `fderiv`, `ContDiff` (`Mathlib.Analysis.Calculus.FDeriv.Basic`,
    `Mathlib.Analysis.Calculus.ContDiff.Basic`)
- **Extrema on compact sets and Fermat's theorem:**
  - `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn` (`Mathlib.Topology.Order.Compact`)
  - `IsMaxOn.isLocalMax`, `IsMinOn.isLocalMin` (`Mathlib.Topology.LocalExtr`)
  - `IsLocalMax.fderiv_eq_zero`, `IsLocalMin.fderiv_eq_zero`, `IsLocalExtr.fderiv_eq_zero`,
    `IsLocalMax.hasDerivAt_eq_zero`, `IsLocalMin.hasDerivAt_eq_zero`
    (`Mathlib.Analysis.Calculus.LocalExtr.Basic`)
- **Integration and vanishing of nonnegative integrals:**
  - `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_nonneg_of_ae`,
    `MeasureTheory.integral_add`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_const_mul`
    (`Mathlib.MeasureTheory.Integral.Bochner.Basic`)
  - `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae` (`Mathlib.MeasureTheory.Integral.Bochner.Basic`)
  - `intervalIntegral.integral_eq_sub_of_hasDerivAt`
    (`Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`)

### 2.2 This Project's `lean/` and `examples/`

- **`AnalysisBase.Domains.TorusModel` (`lean/AnalysisBase/Domains/TorusModel.lean`):**
  - `AnalysisBase.Domains.torusMeasure`
  - `AnalysisBase.Domains.IsPeriodic`
  - `AnalysisBase.Domains.partialDeriv`
  - `AnalysisBase.Domains.euclideanCell`
  - `AnalysisBase.Domains.torusQuotient`
  - `AnalysisBase.Domains.integral_lift`
  - `AnalysisBase.Domains.integral_partialDeriv_eq_zero`
  - `AnalysisBase.Domains.periodic_cell_integration_by_parts`
  - `AnalysisBase.Domains.IsPeriodic.partialDeriv`
  - `AnalysisBase.Domains.IsPeriodic.periodize`, `AnalysisBase.Domains.IsPeriodic.periodize_restrict`
- **`AnalysisBase.Domains.TorusWeakDerivative` (`lean/AnalysisBase/Domains/TorusWeakDerivative.lean`):**
  - `AnalysisBase.Domains.torusSection`
  - `AnalysisBase.Domains.SmoothPeriodic`, `AnalysisBase.Domains.SmoothPeriodic.toTorus`,
    `AnalysisBase.Domains.SmoothPeriodic.derivToTorus`
  - `AnalysisBase.Domains.HasWeakDeriv`, `AnalysisBase.Domains.HasWeakDerivLp`,
    `AnalysisBase.Domains.SmoothPeriodic.hasWeakDeriv`
- **`AnalysisBase.Sobolev.Cylinder` (`lean/AnalysisBase/Sobolev/Cylinder.lean`):**
  - `AnalysisBase.Sobolev.cylinderMeasure`, `AnalysisBase.Sobolev.CylinderLp`,
    `AnalysisBase.Sobolev.cylinder_fubini`
  - `AnalysisBase.Sobolev.C1PeriodicTest`, `AnalysisBase.Sobolev.cylinderSection`
  - `AnalysisBase.Sobolev.C1PeriodicTest.toCylinder`,
    `AnalysisBase.Sobolev.C1PeriodicTest.timeDeriv`,
    `AnalysisBase.Sobolev.C1PeriodicTest.spaceDeriv`,
    `AnalysisBase.Sobolev.C1PeriodicTest.VanishesAt`,
    `AnalysisBase.Sobolev.C1PeriodicTest.InteriorTime`
  - `AnalysisBase.Sobolev.HasWeakTimeDeriv`, `AnalysisBase.Sobolev.HasWeakSpaceDeriv`
- **`AnalysisBase.Sobolev.CylinderGreen` (`lean/AnalysisBase/Sobolev/CylinderGreen.lean`):**
  - `AnalysisBase.Sobolev.green_deriv`, `AnalysisBase.Sobolev.green`, `AnalysisBase.Sobolev.green_holder`
  - `AnalysisBase.Sobolev.green_c1`, `AnalysisBase.Sobolev.green_c1_zero_terminal`,
    `AnalysisBase.Sobolev.green_c1_zero_initial`
  - `AnalysisBase.Sobolev.hasWeakTimeDeriv_c1`, `AnalysisBase.Sobolev.hasWeakSpaceDeriv_c1`
  - `AnalysisBase.Sobolev.spatial_ibp_c1`, `AnalysisBase.Sobolev.integral_partialDeriv_eq_zero_c1`,
    `AnalysisBase.Sobolev.periodic_cell_integration_by_parts_c1`, `AnalysisBase.Sobolev.spatial_green_c1`
- **`AnalysisBase.Convex.Subgradient` (`lean/AnalysisBase/Convex/Subgradient.lean`):**
  - `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`
  - `AnalysisBase.Convex.contDiff_of_continuous_subgradient`
- **`AnalysisBase.Spec.Monotone.Basic` (`lean/AnalysisBase/Spec/Monotone/Basic.lean`):**
  - `AnalysisBase.Monotone.IsMonotoneOperator`
  - `AnalysisBase.Monotone.IsCoerciveOperator`
  - `AnalysisBase.Monotone.IsHemicontinuousOperator`
- **`PDEBase.Elliptic.WeakMaximumPrinciple` (`lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`, on `main`):**
  - `PDEBase.Elliptic.SecondOrderOp`, `PDEBase.Elliptic.evalOp`,
    `PDEBase.Elliptic.hasNonposSecondDeriv`
  - `PDEBase.Elliptic.weak_maximum_principle_nonneg`,
    `PDEBase.Elliptic.weak_maximum_principle_pos`,
    `PDEBase.Elliptic.comparison_principle`,
    `PDEBase.Elliptic.uniqueness_dirichlet`
- **`Papers.FerreiraGomesUcer2025.Spec` (`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/`):**
  - `Papers.FerreiraGomesUcer2025.RegularityH`, `Papers.FerreiraGomesUcer2025.HypothesisMonotone`
  - `Papers.FerreiraGomesUcer2025.IsStrongHJBCondition`,
    `Papers.FerreiraGomesUcer2025.IsStrongTransportCondition`,
    `Papers.FerreiraGomesUcer2025.IsStrongSolution`,
    `Papers.FerreiraGomesUcer2025.IsWeakSolution`

### 2.3 Read-Only Sibling Repositories (`<sibling folders>/`)

- **`StationaryMFG` (`StationaryMFG/Hamiltonian/Assumptions.lean` and `Monotone.lean`):**
  - `StationaryMFG.Hamiltonian.RegularityH`
  - `StationaryMFG.Hamiltonian.HypothesisMonotone`
  - `StationaryMFG.Hamiltonian.HypothesisMonotone.convex_at_zero`
  - `StationaryMFG.Hamiltonian.antitone_in_m` (proves $m \mapsto H(x, p, m)$ is antitone on $(0, \infty)$)
  - `StationaryMFG.Hamiltonian.dpH_monotone_in_p` (proves $p \mapsto D_p H(x, p, m)$ is monotone for $m > 0$)
  - `StationaryMFG.Hamiltonian.isLUB_Hext_pos`, `StationaryMFG.Hamiltonian.H_at_zero_eq_sup`,
    `StationaryMFG.Hamiltonian.lsc_H_at_zero`, `StationaryMFG.Hamiltonian.convex_H_at_zero`
- **`WeakStrongMFG` (`WeakStrongMFG/IntegrationByParts.lean`, `Stationary/Uniqueness.lean`, `TimeDependent/Uniqueness.lean`):**
  - `WeakStrongMFG.periodicLaplacian`
  - `WeakStrongMFG.integral_partialDeriv_mul`
  - `WeakStrongMFG.integral_mul_laplacian_eq_neg_inner`
  - `WeakStrongMFG.periodicIntegral_periodicLaplacian_eq_zero`
  - `WeakStrongMFG.periodicIntegral_mul_divergence_add_inner_eq_zero`
  - `WeakStrongMFG.integral_laplacian_mul_comm`
  - `WeakStrongMFG.periodicIntegral_mul_laplacian_antisymm`
  - `WeakStrongMFG.Stationary.hasWeakDerivPer_mul_contDiff2`,
    `WeakStrongMFG.Stationary.IsWeakSolution_S.E4`,
    `WeakStrongMFG.Stationary.uniqueness_stationary_core`,
    `WeakStrongMFG.Stationary.uniqueness_stationary`
  - `WeakStrongMFG.TimeDependent.e4_slice`, `WeakStrongMFG.TimeDependent.e5_slice`,
    `WeakStrongMFG.TimeDependent.chiEtaST`,
    `WeakStrongMFG.TimeDependent.chi_pair_moment_identity_T`

---

## 3. Proposed Exact Lean 4 Statements (Compiled in Scratch File)

All statements below were compiled with `sorry` (exit code `0`) against the pinned Mathlib and
`AnalysisBase` in
`~/.gemini/antigravity/brain/723ec7f0-6fc1-4aa4-a4ea-e9e9b8f0b8eb/scratch/LasryLionsScratch.lean`
using the project's hybrid torus/cylinder model (`plan.md` §14): periodic functions
`u : EuclideanSpace ℝ (Fin d) → ℝ` integrated over `euclideanCell d` in the stationary case, and
`C1PeriodicTest d` / `cylinderMeasure d T` in the time-dependent case.

### 3.1 Proposed Definitions (Flagged for Owner Approval)

Every theorem below can be stated with zero new definitions by expanding
`WithLp.toLp 2 (fun i => partialDeriv i u x)` and `∑ i, partialDeriv i (partialDeriv i u) x` inline.
However, three lightweight definitions make every PDE and MFG statement substantially more readable
and reusable across `PDEBase` and `MFG`:

1. **`spatialGrad`** (proposed for `AnalysisBase.Domains.TorusModel` or `PDEBase.HamiltonJacobi`):
   ```lean
   def spatialGrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
       (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
     WithLp.toLp 2 (fun i => partialDeriv i u x)
   ```
2. **`spatialLaplacian`** (proposed for `AnalysisBase.Domains.TorusModel` or `PDEBase.Elliptic`,
   matching `WeakStrongMFG.periodicLaplacian` in `EuclideanSpace ℝ (Fin d)` coordinates):
   ```lean
   def spatialLaplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
       (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
     ∑ i : Fin d, partialDeriv i (partialDeriv i u) x
   ```
3. **`IsLasryLionsMonotone`** (proposed for `MFG.Systems` or `MFG.Uniqueness`, capturing the
   non-separated Lasry–Lions condition `(hmon)` shared by `FerreiraGomesUcer2025`
   and `GomesUcer2026`):
   ```lean
   def IsLasryLionsMonotone {d : ℕ}
       (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
       (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
         EuclideanSpace ℝ (Fin d)) : Prop :=
     ∀ (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (m₁ m₂ : ℝ), 0 < m₁ → 0 < m₂ →
       (-H x p₁ m₁ + H x p₂ m₂) * (m₁ - m₂) +
         ∑ i : Fin d, (m₁ * DpH x p₁ m₁ i - m₂ * DpH x p₂ m₂ i) * (p₁ i - p₂ i) ≥ 0
   ```

### 3.2 Compiled Lean 4 Statements (Groups 1–5)

```lean
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.TorusWeakDerivative
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderGreen

noncomputable section

open MeasureTheory Set Filter Topology BigOperators
open AnalysisBase.Domains
open AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGreen

/-- First slice of `IsLasryLionsMonotone` (Remark 2.2 in FGU 2025 / Remark 2.1 in GU 2026):
taking `p₁ = p₂ = p` shows `m ↦ H x p m` is nonincreasing on `(0, ∞)`. -/
theorem lasryLions_antitone_in_m {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)}
    (hLL : IsLasryLionsMonotone H DpH)
    (x p : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hle : m₁ ≤ m₂) :
    H x p m₂ ≤ H x p m₁ := by
  sorry

/-- Second slice of `IsLasryLionsMonotone` (Remark 2.2 in FGU 2025 / Remark 2.1 in GU 2026):
taking `m₁ = m₂ = m > 0` shows `p ↦ DpH x p m` is a monotone map on `EuclideanSpace ℝ (Fin d)`. -/
theorem lasryLions_dpH_monotone_in_p {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)}
    (hLL : IsLasryLionsMonotone H DpH)
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) {m : ℝ} (hm : 0 < m) :
    0 ≤ ∑ i : Fin d, (DpH x p₁ m i - DpH x p₂ m i) * (p₁ i - p₂ i) := by
  sorry

/-- Exact algebraic Bregman identity unifying separated Hamiltonians with the Lasry–Lions
monotonicity pairing: for any `H₀(x, p)` and `DpH₀(x, p)`, the Lasry–Lions cross-term equals the
`m₁, m₂`-weighted sum of the two first-order Taylor remainders (Bregman divergences) of `H₀`. -/
theorem bregman_lasryLions_identity {d : ℕ}
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (m₁ m₂ : ℝ) :
    (-H₀ x p₁ + H₀ x p₂) * (m₁ - m₂) +
        ∑ i : Fin d, (m₁ * DpH₀ x p₁ i - m₂ * DpH₀ x p₂ i) * (p₁ i - p₂ i) =
      m₁ * (H₀ x p₂ - H₀ x p₁ - ∑ i : Fin d, DpH₀ x p₁ i * (p₂ i - p₁ i)) +
        m₂ * (H₀ x p₁ - H₀ x p₂ - ∑ i : Fin d, DpH₀ x p₂ i * (p₁ i - p₂ i)) := by
  sorry

/-- Consequently, when `m₁, m₂ ≥ 0` and `H₀(x, ·)` satisfies the supporting hyperplane inequality
with gradient `DpH₀(x, ·)`, the separated Lasry–Lions Hamiltonian term is nonnegative. -/
theorem bregman_lasryLions_nonneg {d : ℕ}
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (hconv : ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i))
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    0 ≤ (-H₀ x p₁ + H₀ x p₂) * (m₁ - m₂) +
        ∑ i : Fin d, (m₁ * DpH₀ x p₁ i - m₂ * DpH₀ x p₂ i) * (p₁ i - p₂ i) := by
  sorry

/-- Periodic integration by parts for the Laplacian of a `C²` periodic function against a `C¹`
periodic function on the unit cell `euclideanCell d`. -/
theorem periodic_cell_laplacian_ibp_c2 {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_per : IsPeriodic u) (hv_per : IsPeriodic v)
    (hu_reg : ContDiff ℝ 2 u) (hv_reg : ContDiff ℝ 1 v) :
    ∫ x in euclideanCell d, spatialLaplacian u x * v x =
      - ∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i u x * partialDeriv i v x := by
  sorry

/-- Stationary Lasry–Lions integral pairing identity for classical HJB + weak Fokker–Planck on
`euclideanCell d`: testing the weak Fokker–Planck equations for `m₁` and `m₂` with `φ = u₁ - u₂`
and substituting the pointwise HJB equations cancels the diffusion term `-ν Δ(u₁ - u₂)` and the
ergodic constants `lam₁, lam₂` (when `∫ m₁ = ∫ m₂`). -/
theorem stationary_lasryLions_pairing {d : ℕ}
    (ν : ℝ)
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      Continuous (fun x => H₀ x (spatialGrad u x)))
    (hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u →
      Continuous (fun x => DpH₀ x (spatialGrad u x) i))
    (hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m →
      Continuous (fun x => F x (m x)))
    (hm_mass : ∫ x in euclideanCell d, m₁ x = ∫ x in euclideanCell d, m₂ x)
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x))
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x))
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0) :
    ∫ x in euclideanCell d,
      ((F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x) +
        ((-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) * (m₁ x - m₂ x) +
          ∑ i : Fin d,
            (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
              (partialDeriv i u₁ x - partialDeriv i u₂ x))) = 0 := by
  sorry

/-- Representative MFG Target (`plan.md` §14, lines 1000–1012): uniqueness of the density `m`
for the stationary second-order MFG system on the torus under convexity of `H₀(x, ·)` and strict
monotonicity of the coupling `F`. -/
theorem stationary_mfg_unique_density {d : ℕ}
    (ν : ℝ)
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hm₁_nonneg : ∀ x, 0 ≤ m₁ x) (hm₂_nonneg : ∀ x, 0 ≤ m₂ x)
    (hm₁_mass : ∫ x in euclideanCell d, m₁ x = 1)
    (hm₂_mass : ∫ x in euclideanCell d, m₂ x = 1)
    (hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      Continuous (fun x => H₀ x (spatialGrad u x)))
    (hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u →
      Continuous (fun x => DpH₀ x (spatialGrad u x) i))
    (hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m →
      Continuous (fun x => F x (m x)))
    (hH₀_conv : ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i))
    (hF_strict : (∃ x, m₁ x ≠ m₂ x) →
      0 < ∫ x in euclideanCell d, (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x))
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x))
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x))
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0) :
    m₁ = m₂ := by
  sorry

/-- Comparison principle for classical solutions of the stationary discounted HJB equation
`γ u(x) - ν Δu(x) + H(x, Du(x)) = 0` on the periodic torus (`γ > 0`, `ν ≥ 0`). -/
theorem stationary_discounted_hjb_comparison {d : ℕ}
    {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hsub : ∀ x, γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) ≤
      γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x)) :
    ∀ x, u₁ x ≤ u₂ x := by
  sorry

/-- Uniqueness of the ergodic constant `lam` for classical solutions of the stationary ergodic HJB
equation `-ν Δu(x) + H(x, Du(x)) + lam = V(x)` on the periodic torus (`ν ≥ 0`). -/
theorem stationary_ergodic_hjb_unique_lambda {d : ℕ}
    {ν : ℝ} (hν : 0 ≤ ν)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) + lam₁ = V x)
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) + lam₂ = V x) :
    lam₁ = lam₂ := by
  sorry

/-- Classical comparison principle for first-order terminal-value Hamilton–Jacobi equations on the
periodic cylinder `[0, T] × UnitAddTorus (Fin d)` (Evans §10.2 Lemma p. 586 & §10.3.3 Remark (iii)
p. 597). -/
theorem cylinder_firstOrder_hjb_comparison {d : ℕ} {T : ℝ} (hT : 0 < T)
    (H : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (hsub : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₁.timeDeriv (t, x) + H (t, x) (fun i => u₁.spaceDeriv i (t, x)) ≤
        -u₂.timeDeriv (t, x) + H (t, x) (fun i => u₂.spaceDeriv i (t, x)))
    (hT_le : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) ≤ u₂.toCylinder (T, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      u₁.toCylinder (t, x) ≤ u₂.toCylinder (t, x) := by
  sorry

/-- Uniqueness of classical solutions to the first-order terminal-value Hamilton–Jacobi equation on
`[0, T] × UnitAddTorus (Fin d)` with fixed Hamiltonian `H` and terminal datum at `t = T`. -/
theorem cylinder_firstOrder_hjb_unique {d : ℕ} {T : ℝ} (hT : 0 < T)
    (H : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (heq₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₁.timeDeriv (t, x) + H (t, x) (fun i => u₁.spaceDeriv i (t, x)) = 0)
    (heq₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₂.timeDeriv (t, x) + H (t, x) (fun i => u₂.spaceDeriv i (t, x)) = 0)
    (hT_eq : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) = u₂.toCylinder (T, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      u₁.toCylinder (t, x) = u₂.toCylinder (t, x) := by
  sorry

/-- Time-dependent Lasry–Lions spacetime integral identity on `cylinderMeasure d T` for classical
HJB solutions `u₁, u₂ : C1PeriodicTest d` with matching terminal value `u₁(T, ·) = u₂(T, ·)` and
weak transport / Fokker–Planck solutions `m₁, m₂` with matching initial density `m₁(0, ·) = m₂(0, ·)`. -/
theorem cylinder_firstOrder_lasryLions_pairing {d : ℕ} {T : ℝ} (hT : 0 < T)
    (H₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (DpH₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (F : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (m₁ m₂ : ℝ × UnitAddTorus (Fin d) → ℝ) (m₀ : UnitAddTorus (Fin d) → ℝ)
    (hT_eq : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) = u₂.toCylinder (T, x))
    (hHJB₁ : ∀ z, -u₁.timeDeriv z + H₀ z (fun i => u₁.spaceDeriv i z) = F z (m₁ z))
    (hHJB₂ : ∀ z, -u₂.timeDeriv z + H₀ z (fun i => u₂.spaceDeriv i z) = F z (m₂ z))
    (hFP₁ : ∀ φ : C1PeriodicTest d,
      (∫ x, m₁ (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) =
      ∫ z, m₁ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₁.spaceDeriv j z) i * φ.spaceDeriv i z)
        ∂cylinderMeasure d T)
    (hFP₂ : ∀ φ : C1PeriodicTest d,
      (∫ x, m₂ (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) =
      ∫ z, m₂ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₂.spaceDeriv j z) i * φ.spaceDeriv i z)
        ∂cylinderMeasure d T) :
    ∫ z,
      ((F z (m₁ z) - F z (m₂ z)) * (m₁ z - m₂ z) +
        ((-H₀ z (fun i => u₁.spaceDeriv i z) + H₀ z (fun i => u₂.spaceDeriv i z)) *
            (m₁ z - m₂ z) +
          ∑ i : Fin d,
            (m₁ z * DpH₀ z (fun j => u₁.spaceDeriv j z) i -
                m₂ z * DpH₀ z (fun j => u₂.spaceDeriv j z) i) *
              (u₁.spaceDeriv i z - u₂.spaceDeriv i z))) ∂cylinderMeasure d T = 0 := by
  sorry
```

---

## 4. Deliverable Groups (Two to Six Results Each, Smallest Useful First)

Each group is mapped to its target chapter in `book/structure.toml`:
- `PDEBase/HamiltonJacobi` ("Hamilton–Jacobi Equations")
- `MFG/Systems` ("The Mean-Field Game System")
- `MFG/Uniqueness` ("Lasry–Lions Monotonicity and Uniqueness")

### Group 1 — Pointwise Lasry–Lions Monotonicity and Periodic Laplacian IBP (5 results)
- **Target chapter:** `MFG/Uniqueness` (items 1–4) and `MFG/Systems` or `AnalysisBase/Domains` (item 5)
- **Results:**
  1. `lasryLions_antitone_in_m`: From `IsLasryLionsMonotone H DpH`, setting $p_1 = p_2 = p$ shows
     $m \mapsto H(x, p, m)$ is antitone on $(0, \infty)$ (`FerreiraGomesUcer2025` Remark 2.2;
     `GomesUcer2026` Remark 2.1; `StationaryMFG.Hamiltonian.antitone_in_m`).
  2. `lasryLions_dpH_monotone_in_p`: From `IsLasryLionsMonotone H DpH`, setting $m_1 = m_2 = m > 0$
     shows $p \mapsto D_p H(x, p, m)$ is monotone on $\mathbb{R}^d$ (`FerreiraGomesUcer2025`
     Remark 2.2; `StationaryMFG.Hamiltonian.dpH_monotone_in_p`).
  3. `bregman_lasryLions_identity`: Pure algebraic identity expressing the separated Lasry–Lions
     cross-term $(-H_0(x, p_1) + H_0(x, p_2))(m_1 - m_2) + \langle m_1 D_p H_0(x, p_1) - m_2 D_p H_0(x, p_2), p_1 - p_2 \rangle$
     as the $m_1, m_2$-weighted sum of the two Bregman divergences of $H_0(x, \cdot)$.
  4. `bregman_lasryLions_nonneg`: Nonnegativity of the separated Lasry–Lions cross-term whenever
     $m_1, m_2 \ge 0$ and $H_0(x, \cdot)$ satisfies the first-order convexity inequality with
     gradient $D_p H_0(x, \cdot)$ (and consequently `IsLasryLionsMonotone` for
     $H(x, p, m) = H_0(x, p) - F(x, m)$ when $m \mapsto F(x, m)$ is nondecreasing).
  5. `periodic_cell_laplacian_ibp_c2`: For $u \in C^2_{\text{per}}(\mathbb{R}^d)$ and
     $v \in C^1_{\text{per}}(\mathbb{R}^d)$,
     $\int_{Q_d} \Delta u(x)\,v(x)\,dx = -\int_{Q_d} \langle Du(x), Dv(x)\rangle\,dx$
     (and symmetry $\int_{Q_d} \Delta u \cdot v = \int_{Q_d} u \cdot \Delta v$ for $u, v \in C^2_{\text{per}}$),
     proved directly by summing `AnalysisBase.Domains.periodic_cell_integration_by_parts` over
     $i : \text{Fin } d$.

### Group 2 — Stationary Lasry–Lions Pairing and Representative Density Uniqueness (4 results)
- **Target chapter:** `MFG/Uniqueness`
- **Results:**
  1. `stationary_weakFP_classical_equiv`: For $m \in C^2_{\text{per}}(\mathbb{R}^d)$ and
     $u \in C^2_{\text{per}}(\mathbb{R}^d)$, the classical Fokker–Planck equation
     $-\nu \Delta m - \operatorname{div}(m D_p H(x, Du)) = 0$ implies the weak Fokker–Planck identity
     against all $\varphi \in C^2_{\text{per}}(\mathbb{R}^d)$ via `periodic_cell_laplacian_ibp_c2`
     and `periodic_cell_integration_by_parts`.
  2. `stationary_lasryLions_pairing`: The stationary Lasry–Lions integral identity on
     `euclideanCell d` for any two solutions $(u_1, m_1, \lambda_1)$ and $(u_2, m_2, \lambda_2)$
     with $\int_{Q_d} m_1 = \int_{Q_d} m_2$, valid for any $\nu \in \mathbb{R}$ (covering both
     first-order $\nu = 0$ and second-order $\nu > 0$ simultaneously).
  3. `stationary_mfg_unique_density`: The exact **Representative MFG Target** of `plan.md` §14
     (lines 1000–1012), proving $m_1 = m_2$ from `stationary_lasryLions_pairing` and
     `bregman_lasryLions_nonneg`.
  4. `stationary_nonseparated_lasryLions_pairing`: The non-separated stationary discounted/ergodic
     pairing for general $H(x, p, m)$ (covering `FerreiraGomesUcer2025` lines 882–893) and uniqueness of $(m, Du)$ on
     $\{m > 0\}$ under strict Lasry–Lions monotonicity.

### Group 3 — Stationary Classical HJB Comparison and Uniqueness of $(u, \lambda)$ (4 results)
- **Target chapter:** `PDEBase/HamiltonJacobi` (items 1–3) and `MFG/Uniqueness` (item 4)
- **Results:**
  1. `periodic_max_grad_zero_laplacian_nonpos`: If $w \in C^2(\mathbb{R}^d)$ is $\mathbb{Z}^d$-periodic,
     then $w$ attains its global maximum on $\mathbb{R}^d$ at some $x_0 \in \text{euclideanCell } d$
     where `spatialGrad w x₀ = 0` and `spatialLaplacian w x₀ ≤ 0` (combining compactness of
     `Icc 0 1`, `IsPeriodic.periodize`, `IsLocalMax.fderiv_eq_zero`, and the 1D second-derivative
     test from `PDEBase.Elliptic.WeakMaximumPrinciple`).
  2. `stationary_discounted_hjb_comparison`: Classical comparison principle on $\mathbb{T}^d$ for
     $\gamma u - \nu \Delta u + H(x, Du) = 0$ with $\gamma > 0$ and $\nu \ge 0$ (Evans §10.4
     Problems 10–11, p. 605), yielding uniqueness of $u$ for both first-order ($\nu = 0$) and
     second-order ($\nu > 0$) discounted HJB equations.
  3. `stationary_ergodic_hjb_unique_lambda`: For $-\nu \Delta u_k + H(x, Du_k) + \lambda_k = V(x)$ on
     $\mathbb{T}^d$ with $\nu \ge 0$ and $u_1, u_2 \in C^2_{\text{per}}(\mathbb{R}^d)$, evaluation at a
     global maximum and minimum of $u_1 - u_2$ proves $\lambda_1 = \lambda_2$.
  4. `stationary_mfg_unique_grad_and_u_mod_const`: The companion statement to `plan.md` §14
     (lines 1011–1012): once $m_1 = m_2 = m > 0$ and $\lambda_1 = \lambda_2$, strict convexity of
     $H_0(x, \cdot)$ in the Bregman identity `bregman_lasryLions_identity` forces
     `spatialGrad u₁ = spatialGrad u₂` everywhere on $\mathbb{R}^d$, hence $u_1 - u_2$ is constant.
     (Note: using strict convexity of $H_0$ in the already-established Bregman identity avoids
     needing Hopf's strong elliptic maximum principle on $\mathbb{T}^d$ and works equally for
     first-order $\nu = 0$ and second-order $\nu > 0$ whenever $m > 0$.)

### Group 4 — Time-Dependent Classical HJB Comparison on the Cylinder (4 results)
- **Target chapter:** `PDEBase/HamiltonJacobi`
- **Results:**
  1. `cylinder_max_barrier_test_c1`: For $w \in C^1([0, T] \times \mathbb{R}^d)$ spatially periodic
     with $w(T, x) \le 0$ and $\delta > 0$, if $w_\delta(t, x) := w(t, x) - \delta(T - t)$ attains a
     positive maximum on $[0, T] \times \text{euclideanCell } d$ at $(t_0, x_0)$, then $t_0 < T$,
     $D_x w(t_0, x_0) = 0$, and $\partial_t w(t_0, x_0) \le -\delta < 0$ (classical counterpart of
     Evans §10.2 Lemma p. 586 and §10.3.3 Remark (iii) p. 597).
  2. `cylinder_firstOrder_hjb_comparison`: Classical comparison principle for first-order
     terminal-value HJB equations $-\partial_t u + H(t, x, Du) = 0$ on $[0, T] \times \mathbb{T}^d$
     for $u_1, u_2 : \text{C1PeriodicTest } d$.
  3. `cylinder_firstOrder_hjb_unique`: Uniqueness of classical solutions $u : \text{C1PeriodicTest } d$
     to $-\partial_t u + H(t, x, Du) = 0$ with prescribed terminal datum $u(T, \cdot) = u_T$.
  4. `cylinder_secondOrder_hjb_comparison` (and uniqueness corollary): Classical comparison
     principle for second-order terminal-value HJB equations
     $-\partial_t u - \nu \Delta u + H(t, x, Du) = 0$ ($\nu \ge 0$) on $[0, T] \times \mathbb{T}^d$
     (`GomesPimentelSanchezMorgado2015` Proposition 5.1, lines 826–839; `FerreiraGomesTada2021`
     Proposition 7.3, lines 2417–2422).

### Group 5 — Time-Dependent Lasry–Lions Pairing and Classical Uniqueness on the Cylinder (4 results)
- **Target chapter:** `MFG/Uniqueness`
- **Results:**
  1. `cylinder_weakFP_of_classical`: Classical solutions $m$ of the continuity/Fokker–Planck
     equation $\partial_t m - \nu \Delta m - \operatorname{div}(m D_p H(t, x, Du, m)) = 0$ on
     $[0, T] \times \mathbb{T}^d$ satisfy the weak spacetime formulation against all test functions
     $\varphi$ via `AnalysisBase.Sobolev.green_c1` and `spatial_ibp_c1` (matching `GomesUcer2026`
     Lemma 2.2, lines 563–593).
  2. `cylinder_firstOrder_lasryLions_pairing`: Spacetime Lasry–Lions integral identity on
     `cylinderSection d T` when $m_1(0, \cdot) = m_2(0, \cdot) = m_0$ and
     $u_1(T, \cdot) = u_2(T, \cdot) = u_T$.
  3. `cylinder_secondOrder_lasryLions_pairing`: Second-order spacetime Lasry–Lions integral identity
     with viscosity $\nu \ge 0$ (`FerreiraGomesTada2021` Proposition 7.3 lines 2401–2416).
  4. `cylinder_mfg_unique_classical`: Full classical uniqueness $(u_1, m_1) = (u_2, m_2)$ on
     $[0, T] \times \mathbb{T}^d$ for first- and second-order time-dependent MFG systems:
     strict coupling monotonicity (or Assumption $1^+$ of `GomesUcer2026`) gives $m_1 = m_2$ from
     the spacetime Lasry–Lions pairing, and Group 4's HJB comparison then gives $u_1 = u_2$
     (providing the formal uniqueness theorem cited in `GomesPimentelSanchezMorgado2015` Theorem 1.1
     line 279, `GomesPimentelSanchezMorgado2016` Theorem 1.1 line 271, and `FerreiraGomesTada2021`
     Proposition 7.3 lines 2388–2423).

---

## 5. Imprecisions, Vacuity Traps, and Subtle Points in the Sources (For Owner Review)

1. **Non-vacuity of `integral` and `partialDeriv` in Lean (`plan.md` §14 and `AGENTS.md`):**
   - In `plan.md` §14 (lines 1002–1009), the Representative MFG Target states $u \in C^2(\mathbb{T}^d)$,
     $m \in C(\mathbb{T}^d)$, $H \in C^1(\mathbb{T}^d \times \mathbb{R}^d)$, and uses
     $\int_{\mathbb{T}^d} (F(x, m_1) - F(x, m_2))(m_1 - m_2)\,dx > 0$ without explicitly stating a
     continuity/integrability hypothesis on $F$.
   - In Lean/Mathlib, `∫ x in euclideanCell d, g x` defaults to `0` if `g` is not `IntegrableOn`
     `euclideanCell d`. When `stationary_lasryLions_pairing` splits the integral of a sum into the
     sum of the coupling integral and the Hamiltonian Bregman integral via `integral_add`, Lean
     requires `IntegrableOn` for both summands. Assuming `Continuous F` (or
     `∀ m, Continuous m → Continuous (fun x => F x (m x))`) together with `Continuous H₀` and
     `Continuous DpH₀` guarantees integrability on the compact cell `euclideanCell d` with no
     extra measure-theoretic boilerplate and prevents any vacuous integral evaluation.
2. **Uniqueness of $(u, \lambda)$ modulo constants in the stationary ergodic case (`plan.md` lines 1011–1012):**
   - Once $m_1 = m_2 = m$ is proved in the stationary ergodic problem
     $-\nu \Delta u_k + H(x, Du_k) + \lambda_k = F(x, m)$, showing $\lambda_1 = \lambda_2$ requires
     only the weak maximum principle at a maximum and minimum of $u_1 - u_2$ on compact $\mathbb{T}^d$
     (Group 3, result 3).
   - However, showing that $u_1 - u_2$ is constant requires **either**:
     - **(Path A — Energy/Bregman route):** $m(x) > 0$ for all $x \in \mathbb{T}^d$ and **strict**
       convexity of $p \mapsto H(x, p)$: since the coupling integral vanishes when $m_1 = m_2$, the
       Lasry–Lions identity forces $\int_{\mathbb{T}^d} m(x) B_H(x, Du_1(x), Du_2(x))\,dx = 0$, so
       $m > 0$ and strict convexity of $H$ immediately imply $Du_1(x) = Du_2(x)$ everywhere (working
       for both $\nu = 0$ and $\nu > 0$ without Hopf's strong maximum principle); **or**
     - **(Path B — Elliptic strong maximum principle route):** $\nu > 0$ and the strong maximum
       principle (or periodic Poincaré inequality after linearizing $H(x, Du_1) - H(x, Du_2) = b(x) \cdot D(u_1 - u_2)$).
   - We recommend formalizing **Path A** first in Group 3 (`stationary_mfg_unique_grad_and_u_mod_const`),
     because every smooth stationary paper with $m > 0$ and every parabolic paper (`GomesPimentelSanchezMorgado2015`,
     `GomesPimentelSanchezMorgado2016`) has $m > 0$ and strictly convex $H$, and Path A avoids
     building Hopf's lemma / Harnack's inequality before it is needed elsewhere.
3. **Domain of `m` in `IsLasryLionsMonotone` (`m > 0` vs. `m ≥ 0`):**
   - In `FerreiraGomesUcer2025` Assumption 2.1 (`onH.monotone`, line 421) and `GomesUcer2026` Assumption 1 (line 540), `(hmon)` is stated
     for $m_1, m_2 \in \mathbb{R}^+ = (0, \infty)$ because congestion Hamiltonians such as
     $m^{-\alpha}|p|^\gamma$ are singular at $m = 0$.
   - In `Papers.FerreiraGomesUcer2025.Spec.Hamiltonian` (line 45) and `StationaryMFG.Hamiltonian.Assumptions`
     (line 50), `HypothesisMonotone` properly guards with `0 < m₁ → 0 < m₂ → ...`.
   - For classical solutions with $m > 0$ (e.g., `GomesPimentelSanchezMorgado2015`,
     `GomesPimentelSanchezMorgado2016`), $0 < m_k(x)$ holds
     everywhere; when $m_k \ge 0$ is only nonnegative (as in `plan.md` §14 line 1002 for separated
     Hamiltonians $H_0(x, p) - F(x, m)$), the separated Bregman lemma `bregman_lasryLions_nonneg`
     holds for all $m_1, m_2 \ge 0$ without needing $m_k > 0$. Keeping both `IsLasryLionsMonotone`
     (guarded by $0 < m_1, 0 < m_2$) and `bregman_lasryLions_nonneg` (guarded by $0 \le m_1, 0 \le m_2$)
     avoids any singularity or domain mismatch.
4. **Sign conventions on $H$ and $F$ across papers:**
   - In `plan.md` §14, `GomesPimentelSanchezMorgado2015/2016`, `FerreiraGomesTada2021`, and
     `GomesUcer2026`, the HJB equation has $+H(x, Du)$ on the left-hand side:
     $-\partial_t u - \nu \Delta u + H(x, Du, m) = F(x, m)$, where $p \mapsto H(x, p, m)$ is convex
     and $m \mapsto H(x, p, m)$ is nonincreasing (or $m \mapsto F(x, m)$ is nondecreasing).
   - In `FerreiraGomesUcer2025` Problem 1.1 (`-u - H(x, Du, m) + V = 0`, line 227), $H$ appears with
     a minus sign in `-u - H + V = 0`, whereas other stationary conventions multiply it by $-1$ into
     $+u + H - V = 0$; both use the **same** `(hmon)`
     inequality (`(-H(x, p_1, m_1) + H(x, p_2, m_2))(m_1 - m_2) + (m_1 D_p H_1 - m_2 D_p H_2)\cdot(p_1 - p_2) \ge 0`).
   - Standardizing the library (`MFG/Uniqueness`) on $+H(x, p, m)$ on the left-hand side of HJB and
     `IsLasryLionsMonotone` matches all four papers (`FGU 2025`, `GU 2026`, `GPM 2015/2016`,
     `FGT 2021`) and `plan.md` §14 without sign translation.
