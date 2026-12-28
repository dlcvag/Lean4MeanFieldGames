# Gomes–Pimentel–Sánchez-Morgado, subquadratic and superquadratic: formalization analysis

Read-only analysis. (a) is `GomesPimentelSanchezMorgado2015/cpde_final.tex`, (b) is `GomesPimentelSanchezMorgado2016/super-April2015.tex`. Both were read in full. Sibling statements were read from source, but nothing was elaborated at v4.35.0. Items marked **[mine]** are my own derivations, not in the papers and not attempted in Lean.

**Main finding.** (b) is the cheaper target, not the harder one. Its route to the Lipschitz bound uses no Calderón–Zygmund theory. Calderón–Zygmund enters (b) only through its citation of (a) for the post-Lipschitz bootstrap, and that bootstrap can be redone with heat-kernel bounds **[mine]**. (a)'s pre-Lipschitz step needs mixed-norm maximal regularity in an essential way, and its exponent range rests on a Mathematica computation in a thesis we don't have.

## (a) Subquadratic case

### 1. Main results

The setting is $\mathbb{T}^d\times[0,T]$, unit diffusion, $-u_t+H(x,Du)=\Delta u+g(m)$, $m_t-\operatorname{div}(D_pH\,m)=\Delta m$, $u(\cdot,T)=u_0$, $m(\cdot,0)=m_0$. The regularized system (`eq:smfg`) uses $g_\epsilon(m)=\eta_\epsilon*g(\eta_\epsilon*m)$ with $\eta_\epsilon$ symmetric.

| Label | Statement |
|---|---|
| `teo:intro1` | Under A1–A10, there is a unique classical solution. Uniqueness is attributed to [ll2, ll3] and not proved |
| `cpp2` | If $m^\epsilon\in L^\infty L^{\beta_0}$, $p>d/2$, $q=p'$, $r=1/\kappa$, $\kappa$ as in `bbkappa`, then $\int (m^\epsilon)^{\beta_n}(\tau)\le C+C\||D_pH|^2\|_{L^rL^p}^{r_n}$, with $\beta_n=\theta^n\beta_0$, $r_n=r(\theta^n-1)/(\theta-1)$ |
| `l8421` | A1–A7, $a,b>1$, $d/2<b(a-1)/a$: $\|u^\epsilon\|_\infty\le C+C\|g_\epsilon(m)\|_{L^aL^b}$ |
| `c92` | A1–A9, $1<p,r<\infty$: $\|D^2u^\epsilon\|_{L^rL^p}\le c\|g_\epsilon(m^\epsilon)\|_{L^rL^p}+c\|u^\epsilon\|_\infty^{\gamma/(2-\gamma)}+C$ |
| `teosec10`, `sec10final` | A1–A10: $m^\epsilon$ bounded in $L^\infty L^\beta$ for all $\beta$; $Du^\epsilon,D^2u^\epsilon$ bounded in $L^rL^p$ for all $p,r>1$ |
| `teo1sec13` | A1–A10: $Du^\epsilon\in L^\infty$ uniformly |
| `mLip` | A1–A10: $\ln m^\epsilon$ Lipschitz, so $m^\epsilon$ bounded above and below |

**Assumptions** (`\begin{Assumption}` counter order). A1 `ah`: $d>2$; $H$ smooth, strictly convex in $p$, superlinear, $H\ge1$; $u_0,m_0$ smooth, $m_0\ge0$, $\int m_0=1$. A2 `ag`: $g\ge0$ increasing. A3 `aele`: $\hat L=D_pH\cdot p-H\ge cH-C$. A4 `ag2`: $g=m^\alpha$, $\alpha>0$. A5 `strong`: $|D_xH|,|D^2_{xx}H|\le CH+C$; $\operatorname{tr}(D^2_{px}HM)\le\delta\operatorname{tr}(D^2_{pp}HM^2)+C_\delta H$. A6 `bcc`: $m_0\ge\kappa_0>0$. A7 `coerca`: $H\le C|p|^\gamma+C$, $1+\frac1{d+1}<\gamma<2$. A8 `dphs`: $|D_pH|\le C|p|^{\gamma-1}+C$. A9 `asbdpph`: $|D^2_{xp}H|^2\le CH$; $|D^2_{pp}HM|^2\le C\operatorname{tr}(D^2_{pp}HM^2)$. A10 `alphaimp`: $0<\alpha<\alpha_{\gamma,d}$.

**A10 is not explicit.** `techlemma` asserts that a value $\alpha_{\gamma,d}$ exists, exceeding a displayed rational function of $(\gamma,d)$, such that the parameter system `eq:1sec10`–`eq:eqG`, `eq:5sec10`–`eq:6sec10`, `eq:7sec10`–`eq:8sec10` is solvable. The proof is "symbolic software Mathematica", referring to [PIM], Pimentel's 2013 thesis, which is not in `literature/`. Commented-out lines 1938–1939 of the tex hold candidate formulas for $p$ and $\theta$.

### 2. Chain of estimates

1. **Lax–Hopf (`plb`).** A duality identity, proved by multiplying by a solution of the Fokker–Planck adjoint. Only $b=0$ and the optimal $b$ are used later. With $b=0$ it needs only $H\ge1$, not the Legendre transform. Feeds 2 and 8.
2. **First order (`pehm`, `capu`).** Lasry–Lions identity, convexity of $G$: $\iint Hm+(\eta_\epsilon*m)^{\alpha+1}\le C$. Feeds 3, 4, 5.
3. **Lower bound and $\iint H$ (`plest`, `P41`, `c4p1`).** Maximum principle, then integrate the HJ equation.
4. **Second order (`elsoe1`, `mhjr`, `ctpt`).** Apply $\Delta$ to HJ and test with $m$. With Sobolev: $\eta_\epsilon*m\in L^{\alpha+1}L^{2^*(\alpha+1)/2}$ and $\iint|\operatorname{div}D_pH|^2m\le C$.
5. **Fokker–Planck integrability (`em`, `DmaL2`).** Entropy identity `ent-prod`, finite iteration with $\beta_{n+1}=\frac2d(\beta_n+1)$: $m\in L^\infty L^r$ for $r<2^*/2$.
6. **Polynomial estimates (`lem-ent-prod` to `ppp2`, `cpp2`).** Hölder interpolation, Sobolev, Young: $\frac{d}{dt}\int m^{\beta_{n+1}}\le C+C\||D_pH|^2\|_{L^p}^r(\int m^{\beta_n})^\theta$.
7. **$L^\infty$ for $u$ (`imphc0`, `imphc`, `imphc2`, `l8421`).** Step 1 with heat-kernel $L^q$ bounds.
8. **Sobolev for HJ (`c91`, `lrsqc2`, `lrsqc3`, `c92`).** Gagliardo–Nirenberg, mixed-norm maximal regularity (the black box), Young absorption using $\gamma/2<1$.
9. **Closure (`lemma2sec10` to `lemma4sec10`, `teosec10`, `sec10final`).** A self-map inequality $\|Du\|_{L^FL^G}\le C+C\|Du\|_{L^FL^G}^{\text{exp}<1}$. The exponents below 1 are exactly `techlemma`.
10. **Lipschitz (`teo1sec13`).** Differentiate along the heat kernel, $\|\rho^{1-\nu/2}\|_{L^b}$ by Sobolev with $(d-1)/d<\nu<1$. No Hamiltonian appears, since $H(x,Du)\in L^a$ is now just a source term.
11. **Post-Lipschitz (`firstreg`, `freg`, `uregular`, `mregular`, `mholder`, `m+regular`).** Maximal regularity and energy.
12. **Hopf–Cole (`imphk`, `c8p`, `p8p3`, `prop:prop153`, `c8p14`, `mLip`).** Adjoint method on $w=\ln m$.
13. **Limit (`lemma01sec17`, `lemma1sec17`, `cor1sec17`, proof of `teo:intro1`).** Morrey, Arzelà–Ascoli, weak and viscosity limits, "a simple bootstrapping argument".

Existence for `eq:smfg` isn't proved. It's cited as "standard arguments using some of the ideas in [cardaliaguet]... discussed in [PIM]". It's a regularization and limit, not a continuation argument.

### Black boxes cited by (a)

| Black box | Where | Reference | Assessment |
|---|---|---|---|
| Existence of smooth solutions of `eq:smfg` | Intro | [cardaliaguet], [PIM] | Expensive unless built by Picard and Schauder fixed point; see section "Shared" |
| Maximal regularity in $L^rL^p$, $1<p,r<\infty$ | `lrsqc2` | [Lad] LSU 1967; [LiFM] Lions 1995 (year per `mfgv10_nn.bib`) | **The expensive one.** Mixed norm is truly used, since $a_\upsilon\ne b_\upsilon$ |
| Gagliardo–Nirenberg | `c91` | [Fr] Friedman 1969 | Avoidable, see below |
| Sobolev, Morrey | Throughout | "Sobolev's theorem" | Sobolev is available; Morrey in the elementary form is cheap |
| Heat-kernel $L^q$ decay | `imphc0` | "We recall" | Elementary, not yet in Lean |
| Existence for $\rho$ with $\delta$ data | `ADJ1`, `ADJw` | None | Implicit; for `ADJw` it's a linear equation with smooth coefficients |
| `techlemma` | A10 | Mathematica, [PIM] | Thesis not available locally |
| Uniqueness | `teo:intro1` | [ll2, ll3] | Elementary for smooth solutions |
| Bootstrap, viscosity limit | Final proof | Unreferenced | Sketch only; see section "Shared" |

The stochastic control formulas [FS] and $w$'s control representation are motivation. `plb` has a PDE proof. `lhw` is stated as a consequence of the control formula, but the case actually used ($b=0$) has a short duality proof.

### Issues noticed in (a)

- **`lrsqc2`** is stated with constant 1 and no terminal-data term. It should read $\le C(\ldots)+C\|u_T\|$. `c92` silently corrects this. Any formal statement must carry both.
- **`cor2sec10`, proof:** the display has exponent $(2+2\zeta-\zeta\gamma)$ where the statement and `eq:7sec10` have $(4\zeta-\gamma\zeta)$. I checked that $\zeta/(2-\gamma)+\zeta/2$ gives $4\zeta-\gamma\zeta$, so the proof display is the typo.
- **`mholder`** claims $m\in C^{0,1-d/\bar r}(\mathbb{T}^d\times[0,T])$ from $D_xm,m_t,D^2m\in L^{\bar r}$, $\bar r>d$, "by Morrey". On a $(d+1)$-dimensional cylinder plain Morrey needs $\bar r>d+1$, and the exponent would differ. The conclusion is reachable, by the parabolic embedding or by continuing the iteration, but not as written.
- **Iteration `mholder`:** the case $\beta_n=d$ has no Sobolev conjugate as written. Minor.

**Numerical check of A10.** A random search over my transcription of the parameter system (including `eq:3sec10`; `feas.py` in the scratchpad), stepping $\alpha$ by a factor of 1.15, found feasible $\alpha$ near the displayed bound: 2.66 against 2.56 at $(d,\gamma)=(3,1.5)$, 4.05 against 3.78 at $(3,1.3)$, 2.01 against 2.06 at $(3,1.8)$, 1.32 against 1.22 at $(4,1.5)$, 0.87 against 0.80 at $(5,1.5)$. The search is coarse, so falling short at $(3,1.8)$ isn't evidence against the bound. This shows the system is sensible; it doesn't verify `techlemma`.

## (b) Superquadratic case

### 1. Main results

| Label | Statement |
|---|---|
| `teo:intro2` | Under A1–A10, there is a $C^\infty$ solution with $m>0$. Uniqueness is attributed to [ll1, ll2] |
| `cor:cor2sec84` | A1–A9, $\theta>1$, $0\le\upsilon\le1$, $\beta_0\in[1,\frac{d(1+\mu)}{d(1+\mu)-2})$, $r_\theta=\frac{d(\theta-1)+2}2$, $p=\beta_{\upsilon,\theta}/\alpha>1$: $\|g_\epsilon(m^\epsilon)\|_{L^\infty L^p}\le C+C\|Du^\epsilon\|_\infty^{(2+2\mu)r\upsilon\alpha/(\theta\beta_0)}$ |
| `imphc0` | A1, $p>d/2$: $\|u^\epsilon\|_\infty\le C+C\|g_\epsilon(m^\epsilon)\|_{L^\infty L^p}$ |
| `uReg1` | A1–A9, $p>d$: $\|Du^\epsilon\|_\infty\le C+C\|u^\epsilon\|_\infty+C\|g_\epsilon\|_{L^\infty L^p}\|Du^\epsilon\|_\infty^\mu(1+\|u^\epsilon\|_\infty)$ |
| `uReg1c` | A1–A10, $p>d$: $\|Du^\epsilon\|_\infty\le C+C\|g_\epsilon\|^{1/(1-\mu)}_{L^\infty L^p}(1+\|u^\epsilon\|^{1/(1-\mu)}_\infty)$ |
| `teo:sec12` | A1–A10: $Du^\epsilon\in L^\infty$ uniformly |
| `emsupere` | A1–A6, A9, $d\ge2$: $m^\epsilon$ bounded in $L^\infty L^r$ for $r<\frac{d(1+\mu)}{d(1+\mu)-2}$ |
| `techlemma` | $0\le\mu<1$, $d>2$, $\alpha<\frac2{d(1+\mu)-2}$: parameters exist with $p>d$, $\tilde p>d/2$, `eq:eq1sec12` |

**Assumptions.** A1–A6 are as in (a), except that A1 has no $d>2$, and the $u,m$ data are moved to A2. A7 `superq`: $c_1|p|^{2+\mu}+C_1\le H\le c_2|p|^{2+\mu}+C_2$, $0<\mu<1$. A8 `adph`: $|D_pH|^2\le C|p|^\mu H+C$. A9 `aspdpph`: $|D^2_{xp}H|^2\le CH^{(2+2\mu)/(2+\mu)}$; $|D^2_{pp}HM|^2\le CH^{\mu/(2+\mu)}\operatorname{tr}(D^2_{pp}HM^2)$. A10 `alpha3`: $\alpha<\frac2{d(1+\mu)-2}$.

Here the exponent condition is **fully explicit and proved by hand**. I rechecked `techlemma`, including cases I–III (with one typo: "Fix $\nu$" in Case II means $\upsilon$). It holds, and it's elementary real arithmetic.

### 2. Chain of estimates

1. **Elementary estimates from (a), proofs omitted:** `plb`, `pehm`, `elsoe1`, `mhjr`.
2. **Integrability (`emsupere`).** As (a) step 5, with `magic` and a three-factor Hölder (`key-supere`); iteration $\beta_{n+1}=\frac{2}{d(1+\mu)}(\beta_n+1)$. I rechecked the exponent identity $\lambda_n((2+\mu)\beta_{n+1}+1)=1+\beta_{n+1}$ and the Hölder split.
3. **One-step polynomial estimate (`lpi1`–`lpi3`, `ppi1`, `ppi2`, `cpi1`)**, in terms of $\|D_pH\|_\infty$. Only one step of the iteration is used.
4. **Interpolation (`lem:lem1sec84`, `cor:cor2sec84`).** Gives `capa`.
5. **$L^\infty$ for $u$ (`imphc0`).** Gives `capb`.
6. **Adjoint method (`uReg1`).** Linear adjoint `ADJ2` with $\delta$ data. `cram11`/`cram12` give $\iint H\rho\le C+C\|u\|_\infty$. `pram1` gives $\iint|D\rho^{\nu/2}|^2\le C+C\|Du\|^\mu_\infty(1+\|u\|_\infty)$. Differentiating HJ along $\rho$ and integrating $(g_\epsilon)_\xi$ by parts closes it, with $\kappa=\nu/(2-\nu)$. I rechecked the exponents $a,b$ and `eq:k1`.
7. **Closure (`lem:lem1sec12`, `teo:teo1sec12`, `techlemma`, `teo:sec12`).** Self-map inequality with exponent $<1$.
8. **Conclusion (proof of `teo:intro2`).** "See [GPM2]": all the post-Lipschitz estimates, Hölder limit, weak and viscosity identification, bootstrap.

### Black boxes cited by (b)

Existence of smooth solutions of `eq:smfg` ([cardaliaguet], [PIM]), everything post-Lipschitz (by reference to (a)), and uniqueness. The method credits are [E3] (Evans) and [GM] (Gomes–Morgado); no theorem from either is used. **No maximal regularity and no Gagliardo–Nirenberg appear before the Lipschitz bound.** The introduction says those techniques fail here.

### Issues noticed in (b)

- **$d>2$ isn't in A1–A10**, but Step 4 of `uReg1` uses $2^*$, and `techlemma` assumes $d>2$. As written the theorem is proved for $d>2$ only. `emsupere` handles $d=2$ but nothing later does.
- **`pram1`** cites `pehm` for $\iint H\,dx\,dt$, which isn't what `pehm` bounds. It needs (a)'s `P41`/`c4p1`, which (b)'s Section 3 doesn't list.
- **The reference to (a) isn't literal.** (a)'s post-Lipschitz results are stated under (a)'s A1–A10, including $\gamma<2$. The claim that "the growth of the Hamiltonian plays no role" looks right from reading those proofs, but it has to be restated as a theorem with $\|Du\|_\infty\le K$ as hypothesis.
- **The lower bound in A7 seems unused.** I found no use of $c_1|p|^{2+\mu}\le H$ in the chain; `capa` needs only the upper bound with A8. I'm fairly confident, not certain, since I didn't trace (a)'s post-Lipschitz part for it.
- **Cosmetic:** `cpi1` integrates over "$(\tau,T)$" but displays $(0,\tau)$; its norm should be $L^\infty$ on the cylinder. The weak form in the main proof takes $\phi\in C_c^\infty(\mathbb{T}^d)$ where it means the cylinder.

## 3. Infrastructure needed

"Book" is the `book.md` folder; the GPV reference is the corresponding book section where one exists. Mathlib absences are "not found by searches" of `Mathlib/` at the pin, using the patterns in parentheses. Line numbers refer to the source file. Porting cost at v4.35.0 is unmeasured.

| Prerequisite | Used by | Book | State |
|---|---|---|---|
| Torus encoding, smooth periodic functions, integral | Both | IA `Domains` | **Sibling:** `StationaryMFG/Periodic/TestFunctions.lean:33` `SmoothPeriodic`, `Integral.lean:42` `periodicIntegral`. Uses `Fin d → ℝ`; the trial in plan §14 is undecided. Not yet in Lean4MFG, whose `lean/` holds only `Lp/Holder`, `Tails` |
| Space-time smooth periodic functions | Both | IA `Domains` | **Sibling:** `WeakStrongMFG/TimeDependent/Defs.lean:199` `SmoothPeriodicST`, `:83` `spacetimeIntegral`. `Defs.lean` is reused only in part; REUSE.md calls it ad hoc |
| Periodic integration by parts | Both | IA `Domains` | **Sibling:** `WeakDerivative.lean:349` `integral_partialDeriv_eq_zero`; `WeakStrongMFG/IntegrationByParts.lean:82` `integral_partialDeriv_mul`, `:199` `integral_mul_laplacian_eq_neg_inner` |
| Time derivative under the integral | Both | IA `TimeSpaces` | **Mathlib:** `hasDerivAt_integral_of_dominated_loc_of_deriv_le` |
| Powers of positive smooth functions | Both | IA | **Mathlib:** `ContDiff.rpow_const_of_ne` |
| Hölder, multi-factor Hölder, interpolation | Both | IA `Lp` | **Mathlib:** `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Real.inner_le_Lp_mul_Lq`. **Sibling:** `LpSpaces/LpInterpolation.lean:73` `eLpNorm_lyapunov`, `MultilinearHolder.multilinear_holder_eLpNorm` (inventory line 90). **Partly Lean4MFG:** `AnalysisBase/Lp/Holder` |
| Weighted Young, absorption, polynomial self-map closure | Both | IA | Mostly elementary. **Missing** as a lemma: $x\le C+Cx^\zeta$, $\zeta<1$ implies $x\le C'$ |
| Sobolev $H^1(\mathbb{T}^d)\subset L^{2^*}$, $d>2$ | Both | IA `Sobolev` | **Sibling, directly usable:** `WeakStrongMFG/Quadratic/SobolevEmbedding.lean:722` `sobolev_embedding_per_two_star`, `:617` `sobolev_embedding_per_of_two_lt`, `:401` `exists_const_eLpNormPer_le` (smooth periodic, cuts off to Mathlib). **Mathlib base:** `eLpNorm_le_eLpNorm_fderiv_of_eq`, `eLpNorm_le_eLpNorm_fderiv_of_le` |
| Mollifier, symmetric, $L^p$ contraction | Both | IA `Domains` | **Sibling:** `Periodic/Mollifier.lean:678` `eLpNormPer_convolution_bumpKernel_le`. Symmetry and Hölder contraction to check |
| Gagliardo–Nirenberg, $\|Du\|_{2p}\le C\|D^2u\|_p^{1/2}\|u\|_\infty^{1/2}$ | (a) `c91` | IA `Sobolev` | **Missing.** Mathlib's "Gagliardo–Nirenberg" (`SobolevInequality.lean`) is only the Sobolev inequality. No periodic form in siblings (`gagliardo\|nirenberg`). **Avoidable,** see section 4 |
| Periodic heat kernel, $\|\theta(t)\|_q\le Ct^{-d/(2p)}$ | Both | IB `Parabolic` | **Missing** (`heat.?kernel`, none in Mathlib). Partial **sibling:** `NavierStokes/R3/HeatKernel.lean:21` has only $\mathbb{R}^3$ Gaussian derivatives. **Mathlib:** `integral_gaussian`, `Real.tsum_exp_neg_mul_int_sq`. Elementary |
| Gaussian derivative bounds $\|D^k\theta(t)\|_{L^1}\le Ct^{-k/2}$, moment bounds | Post-Lipschitz **[mine]** | IB `Parabolic` | **Missing.** `NavierStokes/R3/GaussianMoments.lean` exists, dimension 3, not read in detail |
| Duhamel for smooth periodic solutions | Both | IB `Parabolic` | **Missing** in usable form. `Euler/DuhamelEquation.lean`, `LinearDuhamel.lean` are for a Hilbert-scale semigroup on a period-$P$ cylinder lift, or a bounded generator; not directly portable |
| Maximum principle, smooth periodic functions | Both (`plest`, $m>0$, $\rho>0$) | IB `Parabolic` | **Missing** (`maximum principle`). First-order part: `IsLocalMin.hasFDerivAt_eq_zero`. Second-order necessary condition at a minimum **not found** (`deriv_deriv_nonneg` and similar); `isLocalMin_of_deriv_deriv_pos` is the converse. Short to prove along lines |
| Linear Fokker–Planck solver, smooth drift, positive data | (b) `ADJ2`; (a) `ADJw` | IB `FokkerPlanck` | **Missing.** Can be built by Picard iteration in $C([0,T];C^k)$ with `ContractingWith`; **[mine]** |
| $\delta$ initial data | Both | IB `FokkerPlanck` | **Avoidable [mine]:** every bound depends only on the mass, so take smooth positive $\zeta_0$ of mass 1, then let it concentrate using continuity of $u$ |
| Maximal regularity $L^rL^p$ | (a) `lrsqc2`, `c92`; (a) post-Lipschitz | IB `Parabolic` | **Missing.** No Calderón–Zygmund in Mathlib (`calder[oó]n\|zygmund\|mikhlin`). LpSpaces has `marcinkiewicz_diagonal_finite` (`MarcinkiewiczMain.lean:1964`) and `maximalFunction_hasStrongType_pp` (`HardyLittlewood.lean:955`), both deferred in plan §14; its `ROADMAP.md` lists Calderón–Zygmund decomposition and singular integrals as unchecked items 4.9, 4.10. The Fourier $L^2$ case exists only for a different setting: `Euler/HeatMaximalRegularity.lean`. Mixed norm needs more, in vector-valued form |
| $L^2$ energy estimates, differentiated equations | (a) `uregular`, `mregular`, `m+regular` | IB `Parabolic` | **Missing,** elementary given IBP and Gronwall (`le_gronwallBound_of_liminf_deriv_right_le`) |
| Singular Gronwall | **[mine]** | IB `Parabolic` | **Missing,** elementary via Gamma integrals. `Euler/VolterraUniqueness.lean` not read |
| Parabolic Schauder, or its $D^2$ bound | **[mine]** | IB `Parabolic`, IA `Holder` | **Missing.** REUSE.md lists `willmfeldman/parabolic-basic-theory` (Schauder on bounded $C^2$ domains), not checked by me; it would need a port and isn't periodic. The $L^\infty$ bound I need is a short kernel computation |
| Morrey, parabolic embedding | (a) `mholder`, limit | IA `Sobolev` | **Missing** (`morrey` hits only `Rademacher`). Bypassed by uniform $C^k$ bounds **[mine]** |
| Arzelà–Ascoli | Both | IA | **Mathlib:** `BoundedContinuousFunction.arzela_ascoli` (`Topology/ContinuousMap/Bounded/ArzelaAscoli.lean:110`) |
| Bochner $L^rL^p$ | Statements only | IA `TimeSpaces` | Not needed for smooth functions: iterated integrals serve. **Sibling** for later: `TimeDependent/Defs.lean:157` `MemLST`. Mathlib's `Lp` allows Banach values, and has no dedicated mixed-norm API found |
| Aubin–Lions, Rellich | (a) `cor1sec17` | IA `TimeSpaces`, `Sobolev` | **Sibling:** `Quadratic/Rellich.lean:1074` `rellichKondrachovPer` ($p=2$). Aubin–Lions not found (`aubin`). Bypassed with $C^k$ bounds |
| Schauder fixed point | Regularized existence | IA `FixedPoints` | **Missing** (Mathlib "Schauder" hits are bases; `brouwer` hits are order theory). REUSE.md lists `harfe/fixed-point-theorems-lean4` (Brouwer) and `danlyng/Econlib` (`schauderFixedPoint`), not checked by me. Not found in DeGiorgi, LpSpaces, StationaryMFG, WeakStrongMFG (`brouwer|kakutani|schauder.s fixed`); the StationaryMFG hits sampled are comments saying its monotone methods avoid Brouwer |
| Semilinear HJ existence | Regularized existence | IB `HamiltonJacobi` | **Missing.** Picard for truncated $H$ plus the Lipschitz bound **[mine]**; LSU otherwise |
| Implicit function theorem (alternative route) | GPV §11.4 | IA | **Mathlib:** `ImplicitFunctionData`. Linearized invertibility missing |
| Viscosity theory | Limit identification | IB `HamiltonJacobi` | Not needed if limit is classical |
| Lasry–Lions uniqueness, classical | Both | II `Uniqueness` | **Not in Lean4MFG.** Sibling `Stationary/Uniqueness.lean:20039` `uniqueness_stationary` is weak-strong. `TimeDependent/Uniqueness.lean` ends at `chi_pair_moment_identity_T:8550`, and `uniqueness_time` appears only in comments. For smooth pairs, a direct proof is short |
| Hamiltonian assumption structures | Both | II `Systems` | **Sibling:** `StationaryMFG/Hamiltonian/Assumptions.lean`, stationary and different; only as a pattern. Hypotheses here are new `Spec/` definitions |

From `docs/LP_INVENTORY.md`, the a priori chain needs only the inequalities layer: Hölder variants, Lyapunov, Young in convolution form, Minkowski. It doesn't need duality, reflexivity, uniform convexity or Kolmogorov–Riesz, because all functions are smooth and the limit can be taken in $C^k$.

## 4. Assessment

### Shared between (a) and (b)

The regularized system and its existence; the steps through second-order estimates (`plb`, `pehm`, `plest`, `P41`, `c4p1`, `elsoe1`, `mhjr`), identical in both and using only $H\ge1$, A3, A5, A6; the entropy identity and iteration template (`em`, `emsupere`), where (a) is in effect $\mu=0$; one step of the polynomial estimates ($L^rL^p$ in (a), $L^\infty$ in (b)); the heat-kernel upper bound for $u$; the whole post-Lipschitz part and the limit. They differ in the closure: (a) uses Gagliardo–Nirenberg and maximal regularity, (b) the adjoint equation.

### Black boxes that can be avoided **[mine]**

1. **Gagliardo–Nirenberg in (a).** The only case used is the endpoint $\|Du\|_{2p}^2\le C\|u\|_\infty\|D^2u\|_p$. For smooth periodic $u$ it follows by parts: $\int|Du|^{2p}=-\int u\operatorname{div}(|Du|^{2p-2}Du)\le C\|u\|_\infty\|Du\|_{2p}^{2p-2}\|D^2u\|_p$. So no general theorem is needed.
2. **The post-Lipschitz part.** Given $\|Du\|_\infty\le K$:
   - $m\in L^\infty L^\beta$ for all $\beta$ by Gronwall, as in `firstreg`.
   - $m\in L^\infty$ by Duhamel, with $\|D\theta(t)\|_{\beta'}\le Ct^{-1/2-d/(2\beta)}$, $\beta>d$.
   - $Du$ and $m$ are uniformly Hölder by Duhamel, using $L^1$ kernel bounds.
   - $g_\epsilon(m)$ is uniformly Hölder, *without* a lower bound on $m$, since $z\mapsto z^\alpha$ is Hölder on bounded sets and convolution doesn't increase Hölder seminorms.
   - $D^2u\in L^\infty$ from the cancellation $\iint|D^2\theta(s,y)||y|^a\,dy\,ds<\infty$.
   - $m\ge\kappa_0e^{-T\|\operatorname{div}b\|_\infty}$ by the maximum principle, with no Harnack inequality or Hopf–Cole.
   - All higher derivatives follow, one level at a time, by singular Gronwall on Duhamel, uniformly in $\epsilon$.
   - Limit in $C^k$ by Arzelà–Ascoli, so the limit is classical.

   This replaces (a)'s sections on improved Fokker–Planck regularity, Hopf–Cole and the limit, with no Calderón–Zygmund, Morrey, Hopf–Cole, viscosity or weak limit. A cost remains: the Faà di Bruno bookkeeping for high derivatives. I'd bound only finitely many levels per statement, or set it up as an induction on polynomials in derivatives.
3. **Regularized existence.** For fixed $\epsilon$ and $m$, $f=g_\epsilon(m)$ has all $x$-derivatives bounded in terms of $\epsilon$ alone. Truncate $H$ at $|p|\le R$ and solve by Picard for the mild form. Get the Lipschitz bound from (b) Steps 1–3, which need only $\|Df\|_\infty$, $\|f\|_\infty$ and no $d>2$. A continuation in time shows the truncation stays inactive once $R$ exceeds that bound. Then apply a Schauder fixed point in $m$. GPV Thm 10.2 does this for $H=|p|^2/2$ only, and asserts the HJ solvability without proof.
   The time regularity of the fixed point needs care: Picard in $x$ is clean, while $C^\infty$ in $t$ comes from the equations once $m$ is smooth in $x$.
4. **Legendre transform.** Unused beyond $b=0$, where $H\ge1$ suffices. Convex analysis is needed only to verify A3 for examples.
5. **Stochastic control.** Unused.

### A subquadratic variant by (b)'s route **[mine]**

(a)'s hypotheses imply (b)'s estimates with $\mu=0$. A9(a) is A9(b) at $\mu=0$; $D^2_{pp}H$ is bounded (take $M$ an eigenprojector in A9); a convex function with bounded Hessian, bounded below, has $|D_pH|^2\le C(H+1)$, which is A8(b) at $\mu=0$; and $H\le C|p|^2+C$. (b)'s `techlemma` includes $\mu=0$. So (b)'s chain should give the Lipschitz bound for (a)'s class of Hamiltonians, with $\alpha<2/(d-2)$, with no Calderón–Zygmund. That range is the one (a)'s introduction attributes to [LIMA], so it's below (a)'s contribution, but it's a real theorem with small cost. Using $|D_pH|^2\le C|p|^{2\gamma-2}+C$ in `capa` may enlarge the range. I haven't computed that.

So one parametrized theorem, with $0\le\mu<1$, $H\le C|p|^{2+\mu}+C$, A8, A9, would cover (b) and this variant. $\mu=0$ with a quadratic $H$ falls under it too.

### Conditional results

Conditional formalizations are honest here because the a priori estimates are for a *given smooth solution*.

| Statement | Hypotheses left explicit | Black boxes left |
|---|---|---|
| **C1.** (b) `teo:sec12` for smooth solutions of `eq:smfg`, $d>2$ | Smooth solution exists; linear FP solver | None for the estimate itself once the solver is proved or taken as a hypothesis |
| **C2.** (a) `teo1sec13` for smooth solutions | Mixed-norm maximal regularity as a hypothesis; $\alpha$ given by `FeasibleExponents γ d α`, the parameter system as a predicate | Maximal regularity, feasibility |
| **C3.** Post-Lipschitz: `‖Du‖∞ ≤ K` implies uniform $C^k$ bounds | Smooth solution | None **[mine]** |
| **C4.** `teo:intro2`, `teo:intro1` | Regularized existence as a hypothesis, plus C1 or C2, C3 | Regularized existence |

For (a), `FeasibleExponents` separates the analysis from `techlemma` and from the unavailable thesis. Specific witnesses can then be proved by `norm_num` at chosen $(d,\gamma,\alpha)$. GPV Thm 8.1 gives a simpler explicit range, $\alpha<\frac{2-\gamma}{2d(\gamma-1)}$, also with maximal regularity. A closed-form statement of $\alpha_{\gamma,d}$ isn't in the paper at all, so the book should state the feasibility form rather than the paper's bare "$\alpha<\alpha_{\gamma,d}$", or state the theorem under the displayed bound only if it's proved.

### Suggested milestones

1. **Prerequisites.** Torus trial, $L^p$ inequalities, ported Sobolev $2^*$, ported IBP. (Already planned or nearly so.)
2. **M1: elementary MFG estimates.** Spec for `eq:smfg` and the assumptions, then `pehm`, `plest`, `P41`, `c4p1`, `elsoe1`, `mhjr`, classical Lasry–Lions uniqueness. Requires a small maximum principle. No heat kernel. This is also a natural test of the time-dependent `Spec/`.
3. **M2: Fokker–Planck.** `ent-prod`, positivity, `em`/`emsupere`, one step of the polynomial estimates, and (b) `techlemma`.
4. **M3: heat kernel and adjoint.** Periodized Gaussian, $L^q$ bounds, Duhamel, linear FP solver, `imphc0`, `uReg1`, `teo:sec12`. **This is the first headline: (b)'s Lipschitz theorem, and the $\mu=0$ variant.**
5. **M4: post-Lipschitz** (C3).
6. **M5: regularized existence.** Brouwer and Schauder ported, semilinear Picard, fixed point. This completes (b)'s `teo:intro2` existence and the variant, unconditionally.
7. **M6: (a) proper.** Mixed-norm maximal regularity, either proved (a major analysis project) or left as an explicit hypothesis in `Papers/`, with `FeasibleExponents` witnesses.

I can't give reliable line estimates, since nothing has been elaborated.

### Hardest parts

- **Mixed-norm $L^rL^p$ maximal regularity on the torus,** for (a) only. It needs Calderón–Zygmund or a multiplier theorem, in vector-valued form for $r\ne p$. Nothing usable exists locally. The likely path, transference or kernel estimates from $\mathbb{R}^d$ with Marcinkiewicz, isn't short.
- **`techlemma` in (a).** A 12-parameter algebraic feasibility statement, with a proof that's not available here.
- **Regularized existence with superquadratic $H$.** Conceptually routine but long: Picard, truncation, time regularity, compactness, continuity of the map, Schauder.
- **Derivative bookkeeping.** High-order chain rule with `fderiv` on `Fin d → ℝ`, for second-order estimates (applying $\Delta$ to $H(x,Du)$, which is already painful) and for the bootstrap.
- **`elsoe1` in Lean.** Hypotheses like $\operatorname{tr}(D^2_{px}HM)\le\ldots$ for all symmetric $M$ need a clean matrix form, chosen once.

### Relation to the project's targets

- **Representative MFG target (plan §14).** It's stationary: $\nu>0$, weak Fokker–Planck, $H$ only $C^1$, strictly monotone $F$, conclusion $m_1=m_2$. Plan §14 says a time-dependent version would be a later target. That version, restricted to smooth solutions, is the uniqueness half of `teo:intro1` and of the remark after `teo:intro2`, and is the short Lasry–Lions computation in M1. It tests the same torus calculus and the same `Spec/` shape. The system in (a) and (b) is a special case in coupling ($g(m)=m^\alpha$, with no $x$-dependence) and normalization ($\nu=1$), so the `Spec/` should allow general $F(x,m)$ and $\nu$, with these papers as instances. $m^\alpha$ is strictly monotone in the sense required. Papers go in Part III, and `elsoe1`-type estimates may belong to II `Systems` or `TimeDependentExistence` if stated without A7–A10.
- **Earlier existence routes.** Several results could come before (a) and (b):
  - *Stationary weak solutions* by monotonicity: StationaryMFG, already formalized, needing no regularity. It's a different type of solution, and it doesn't feed this chain.
  - *Non-local time-dependent existence* (GPV §10.2, Thm 10.2, generalized to these $H$): this is M5, and it's a theorem in its own right, in II `TimeDependentExistence`. **I'd treat it as the natural earlier existence result**, since it's needed anyway, and doesn't depend on the $\epsilon$-uniform estimates.
  - *Quadratic case by Hopf–Cole* (GPV §2.2, §8.2; [CLLP]): cheap for $H=|p|^2/2$ but specific, and the papers note it doesn't extend. Might serve only as an example.
  - *The $\mu=0$ variant,* the first local-coupling classical existence theorem from this chain.
  - *Continuation* (GPV §11.4, Thm 11.13): needs the same a priori bounds plus linearized solvability in Sobolev spaces, so it replaces only Schauder and is likely no cheaper. Not recommended first.

### Uncertain

- Everything marked **[mine]**. In particular, the post-Lipschitz route and the $\mu=0$ variant have been checked on paper by reading only, with no written proof beyond the outline above.
- Whether the A7 lower bound is really unused throughout.
- Porting costs, and the external projects, which I didn't open. The `SobolevEmbedding` file imports the vendored `StationaryMFG` layer, so its port depends on the torus trial's outcome.
- `NavierStokesAndEuler` (v4.34.0-rc2, Apache 2.0 `LICENSE`) is closest in version, but plan §14's list of sources cleared for reuse doesn't name it. Its heat material is for a dimension-3 whole space or a four-coordinate cylinder lift. I read only headers and a few statements across its 2,659 files, so useful Gaussian lemmas may exist that I've missed.
- [PIM] isn't in `literature/`, so I couldn't see its proof of regularized existence or of `techlemma`.
- Coverage of background: I read `docs/LP_INVENTORY.md` through line 359 of 478 (the later lines are more classification tables), and of the GPV book only its contents, §3.5, §8, §10.2, §11.1–11.2 and the start of §11.4.
