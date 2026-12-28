# Proof Dependency Graph: Gomes, Pimentel, Sánchez-Morgado (2015) — Subquadratic Time-Dependent MFG

## 1. Source Metadata & Summary Counts

- **Paper**: Diogo A. Gomes, Edgard A. Pimentel, Héctor Sánchez-Morgado, *Time-dependent mean-field games in the subquadratic case*, Communications in Partial Differential Equations **40** (2015), no. 1, 40–76.
- **Canonical TeX Source**: `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`
  - **Lines**: `2,670`
  - **SHA-256**: `1d3a05fe183ffbbf91cf6dd1075aeb1a48363e535f016a8296d4944e26ecf8c8`
- **Companion Superquadratic TeX Source**: `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex` (`1,392` lines)
- **Active LaTeX `\label{...}` Declarations**: `154` (`136` mathematical/equation/theorem labels + `18` section/subsection headers; `100%` present in the node table below at their exact declaration lines)
- **Commented-Out LaTeX `\label{...}` Declarations**: `17` (excluded from active nodes, documented in §8 below: `eq:eq0sec1` (254), `uconvex` (457), `alpha` (510), `capuu` (780), `eme` (814), `eq:ent-prod` (1047), `emi` (1227), `l91` (1560), `eq:e91` (1562), `l92` (1575), `eq:eq2` (1618), `eq:4sec10` (1683), duplicate commented `eq:7sec10` (1898), duplicate commented `eq:8sec10` (1901), `ADJini1` (1967), `eq:dmdiv` (2320), `eq:laxw` (2347))
- **Active `\cite{...}` Keys**: `51` (`100%` represented as `cite:*` nodes)
- **Total Graph Nodes**: `229` (`154` active labels + `6` unlabelled proof steps + `11` existing/external evidence nodes + `7` `SOURCE_GAP` nodes + `51` citation nodes)
- **Total Directed Edges**: `380` (stored in `paper_registry/analysis/GomesPimentelSanchezMorgado2015-graph.csv`; verified acyclic with all endpoints declared)

### Node Counts by Disposition

| Disposition | Count | Meaning |
|---|---:|---|
| `PROVED_HERE` | 108 | Proved in `cpde_final.tex` (theorems, propositions, lemmas, corollaries, and intermediate equations) |
| `HYPOTHESIS` | 31 | Problem equations, assumptions A1–A10, and parameter constraint equations |
| `CONTEXT_ONLY` | 58 | Section headers and introductory/background citations not used in proofs |
| `EXTERNAL_PROVE` | 10 | External PDE/analysis inputs or citations planned to be proved in `AnalysisBase`/`PDEBase`/`MFG` |
| `EXTERNAL_ADMIT` | 8 | Deep external PDE theorems (mixed-norm maximal regularity, parabolic $W^{2,1}_r$ Calderon–Zygmund) or deferred parameter script `[PIM]` |
| `SOURCE_GAP` | 7 | Unproved steps, missing hypotheses, or algebraic gaps in `cpde_final.tex` |
| `EXISTING_PROJECT` | 4 | Already formalized in `Lean4MFG` (`Torus.lean`, `Cylinder.lean`, `Lp/`, `Convex/`, `WeakMaxPrinciple.lean`) |
| `EXISTING_MATHLIB` | 1 | Already in Mathlib (measure theory, convolution, Arzelà–Ascoli) |
| `SIBLING_PAPER` | 2 | Shared with companion paper `GomesPimentelSanchezMorgado2016` or `FerreiraGomesUcer2025` |

### Node Counts by Sharing with `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`)

| Sharing Tag | Count | Meaning |
|---|---:|---|
| `SHARED_IDENTICAL` | 85 | Identical statement/proof in both papers (or common background/evidence) |
| `SHARED_IMPORTED_BY_2016` | 61 | Proved in full in `cpde_final.tex` and imported wholesale by `super-April2015.tex` via `\cite{GPM2}` |
| `SHARED_MU0_ANALOG` | 23 | `super-April2015.tex` proves a $\mu$-parameterized version (`emsupere`, `ppp2`/`cpi1`, `imphc0`, `teo1sec13`/`teo:sec12`) that specializes to this node at $\mu = 0$ |
| `SUBQUAD_ONLY` | 60 | Specific to the 2015 subquadratic Hopf–Cole + mixed-norm maximal-regularity + polynomial Sobolev bootstrap track (Sections 7–10) |

### Node Counts by Mixed-Norm Maximal-Regularity Dependency

| Maximal-Regularity Tag | Count | Meaning |
|---|---:|---|
| `NONE` | 149 | Independent of parabolic $W^{2,1}_{p,r}$ maximal regularity |
| `MIXED_MAX_REG_CORE` | 6 | Directly states or invokes mixed-norm $L^r(0,T;L^p(\mathbb{T}^d))$ maximal regularity ($r \ne p$): `lrsqc2`, `c92`, `cite:Lad`, `cite:LiFM` |
| `MIXED_MAX_REG_DOWNSTREAM` | 35 | In the Section 9–10 polynomial bootstrap cone downstream of `c92` before closing $\|Du^\epsilon\|_{L^\infty} \le C$ (`teo1sec13`) |
| `POST_LIP_ISOTROPIC` | 39 | Downstream of `teo1sec13` (Sections 11–13); depends on `teo1sec13` only through $\|Du^\epsilon\|_{L^\infty} \le C$, and uses isotropic parabolic $W^{2,1}_r([0,T]\times\mathbb{T}^d)$ regularity in the higher-order bootstrap |

---

## 2. Verification of the $\mu = 0$ Superquadratic Hypothesis Suggestion (`paper_registry/ROADMAP.md`)

`paper_registry/ROADMAP.md` and `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` (§4) ask whether subquadratic Hamiltonians ($1 < \gamma < 2$) satisfy the superquadratic paper's assumptions (`super-April2015.tex`) at $\mu = 0$, and for which coupling exponents $\alpha$ the superquadratic adjoint-method proof (`uReg1`–`teo:sec12`) yields the subquadratic main theorem without mixed-norm maximal regularity (`lrsqc2`, `c92`) or the unavailable `[PIM]` Mathematica script (`techlemma`).

### 2.1 Assumption-by-Assumption Comparison at $\mu = 0$

| Assumption | Subquadratic (`cpde_final.tex`) | Superquadratic (`super-April2015.tex`) at $\mu = 0$ | Holds under Subquadratic A1–A9? |
|---|---|---|---|
| **A1–A6** (`ah`, `ag`, `aele`, `ag2`, `strong`, `bcc`) | Lines 367–473 ($d > 2$ in `ah`) | Lines 287–367 ($d > 2$ used in `uReg1`, `techlemma`) | **Yes, identical** verbatim. |
| **A7** (`coerca` vs. `superq`) | `coerca` (line 479): $H(x,p) \le C|p|^\gamma + C$ with $1 + \frac{1}{d+1} < \gamma < 2$. | `superq` (line 377) at $\mu = 0$: $c_1 |p|^2 + C_1 \le H(x,p) \le c_2 |p|^2 + C_2$, where line 381 states $c_1 \ge 0$ ("non-negative"). | **Upper bound holds** ($H \le C|p|^\gamma + C \le C|p|^2 + 2C$ by Young's inequality). **Lower bound fails for $c_1 > 0$**, **but `superq` is never cited anywhere in `super-April2015.tex`** (verified across all 1,392 lines; see §2.2 below). |
| **A8** (`dphs` vs. `adph`) | `dphs` (line 487): $|D_pH(x,p)| \le C|p|^{\gamma - 1} + C$. | `adph` (line 385) at $\mu = 0$: $|D_pH(x,p)|^2 \le C H(x,p) + C$. | **Yes, holds for every $H$ satisfying subquadratic A1 + A9** (see proof below), and furthermore `dphs` gives the strictly stronger bound $|D_pH|^2 \le C|p|^{2(\gamma-1)} + C \le C|p|^2 + 2C$. |
| **A9** (`asbdpph` vs. `aspdpph`) | `asbdpph` (line 497): $|D^2_{xp}H|^2 \le C H$ and $|D^2_{pp}H M|^2 \le C \operatorname{tr}(D^2_{pp}H M^2)$. | `aspdpph` (line 395) at $\mu = 0$: $|D^2_{xp}H|^2 \le C H^{(2+2\mu)/(2+\mu)} = C H$ and $|D^2_{pp}H M|^2 \le C H^{\mu/(2+\mu)} \operatorname{tr}(D^2_{pp}H M^2) = C \operatorname{tr}(D^2_{pp}H M^2)$. | **Yes, literally identical** at $\mu = 0$. |
| **A10** (`alphaimp` vs. `alpha3`) | `alphaimp` (line 535): $g(m) \le C + C m^\alpha$ with $0 < \alpha < \frac{\gamma}{d(\gamma - 1)}$. | `alpha3` (line 407) at $\mu = 0$: $g(m) \le C + C m^\alpha$ with $0 < \alpha < \frac{2}{d - 2}$. | Exponent comparison detailed in §2.3 below. |

### 2.2 Proof that Subquadratic A1 + A9 Implies Superquadratic A8 (`adph`) at $\mu = 0$, and that `superq` Is Unused

1. **Why A1 (`ah`) + A9 (`asbdpph`) implies $|D_pH(x,p)|^2 \le 2C H(x,p)$**:
   - Evaluating the second inequality of A9 (`|D^2_{pp}H(x,p) M|^2 \le C \operatorname{tr}(D^2_{pp}H(x,p) M^2)`) on rank-one symmetric matrices $M = \xi \otimes \xi$ with $|\xi| = 1$ yields
     $$\langle D^2_{pp}H(x,p)\xi, \xi \rangle^2 \le |D^2_{pp}H(x,p)(\xi \otimes \xi)|^2 \le C \langle D^2_{pp}H(x,p)\xi, \xi \rangle,$$
     so $0 \le D^2_{pp}H(x,p) \le C I$ uniformly on $\mathbb{T}^d \times \mathbb{R}^d$ (as explicitly noted in `cpde_final.tex:506`).
   - By A1 (`ah`), $H(x,\cdot)$ is convex and $H(x,q) \ge 1 > 0$ for all $(x,q) \in \mathbb{T}^d \times \mathbb{R}^d$.
   - For any $C^2$ convex function $f: \mathbb{R}^d \to [1, \infty)$ with $D^2 f \le C I$, Taylor's theorem at $p - \frac{1}{C} Df(p)$ gives
     $$1 \le f\!\left(p - \frac{1}{C} Df(p)\right) \le f(p) - \frac{1}{C}|Df(p)|^2 + \frac{1}{2C}|Df(p)|^2 = f(p) - \frac{1}{2C}|Df(p)|^2,$$
     hence $|D_pH(x,p)|^2 \le 2C (H(x,p) - 1) \le 2C H(x,p)$.
   - Therefore, superquadratic A8 (`adph` at $\mu = 0$: $|D_pH(x,p)|^2 \le C H(x,p) + C$) holds **automatically** for every Hamiltonian satisfying subquadratic A1 and A9.

2. **Where `superq` and `adph` are used in `super-April2015.tex`**:
   - Across all 1,392 lines of `super-April2015.tex`, the label `superq` is **never referenced** in any proof (only in assumption range headers `A\ref{ah}-\ref{alpha3}`).
   - `adph` is referenced in exactly two proofs in `super-April2015.tex`:
     1. **Proposition `pram1` (`super-April2015.tex:1121`)**: bounds $\int_\tau^T\int_{\mathbb{T}^d} |D_pH(x,Du^\epsilon)|^2 \rho^\nu \le C + C_\delta \int_\tau^T\int |Du^\epsilon|^\mu H(x,Du^\epsilon) + \delta \int_\tau^T\int |Du^\epsilon|^\mu H(x,Du^\epsilon)\rho$. At $\mu = 0$, this requires only $|D_pH(x,p)|^2 \le C H(x,p) + C$ (proved in item 1 above) together with $\int_0^T\int H(x,Du^\epsilon)\,dx\,dt \le C + C\int_0^T\int g_\epsilon(m^\epsilon)$ (`c4p1`, which under $\alpha < 1 + 2/d$ is uniformly bounded by `lemma1sec10`) and $\int_\tau^T\int H(x,Du^\epsilon)\rho \le C + C\|u^\epsilon\|_{L^\infty}$ (`cram12`).
        *(Note: `super-April2015.tex:1121` cites `pehm` ($\iint Hm^\epsilon \le C$) where $\iint H\,dx\,dt$ is needed; at $\mu = 0$, $\iint |D_pH|^2 \,dx\,dt \le C\iint H\,dx\,dt + C \le C + C\iint g_\epsilon(m^\epsilon)\,dx\,dt$ is bounded directly by Corollary `c4p1` + Theorem `cpp2` whenever $\alpha < 1 + 2/d$, or bounded by $C T \|Du^\epsilon\|_{L^\infty}^{2(\gamma-1)} + C$ via A8 `dphs`.)*
     2. **Theorem `cor:cor2sec84` (`super-April2015.tex:919`)**: replaces $\||D_pH(x,Du^\epsilon)|^2\|_{L^\infty}$ in Lemma `lem:lem1sec84` by $C\|Du^\epsilon\|_{L^\infty}^{2(1+\mu)} + C$. At $\mu = 0$, subquadratic A8 (`dphs`: $|D_pH(x,p)| \le C|p|^{\gamma-1} + C$) gives both the direct $\mu = 0$ bound $\||D_pH|^2\|_{L^\infty} \le C\|Du^\epsilon\|_{L^\infty}^2 + C$ and the sharper subquadratic bound $\||D_pH|^2\|_{L^\infty} \le C\|Du^\epsilon\|_{L^\infty}^{2(\gamma-1)} + C$.

### 2.3 Exact Exponent Ranges Obtained by the $\mu = 0$ Superquadratic Proof

1. **Direct $\mu = 0$ substitution (`super-April2015.tex` verbatim)**:
   - Lemma `techlemma` of `super-April2015.tex` (line 1306) explicitly includes $0 \le \mu < 1$ and $d > 2$. Setting $\mu = 0$ yields the Lipschitz bound $\|Du^\epsilon\|_{L^\infty} \le C$ (and hence Main Theorem 1.1) for
     $$0 < \alpha < \frac{2}{d - 2} \qquad (\text{for all } 1 < \gamma < 2,\ d > 2).$$
   - Compare with the subquadratic paper's Assumption A10 (`alphaimp`): $0 < \alpha < \frac{\gamma}{d(\gamma - 1)}$.
   - We have $\frac{2}{d - 2} \ge \frac{\gamma}{d(\gamma - 1)} \iff \gamma \ge \frac{2d}{d + 2}$. For example, in dimension $d = 3$, $\frac{2}{d - 2} = 2$, which covers `alphaimp` for all $\gamma \in [6/5, 2)$ (the entire subquadratic regime $1 + \frac{1}{d+1} = 5/4 < \gamma < 2$ in $d = 3$!).

2. **Subquadratic-sharpened $\mu = 0$ substitution (using A8 `dphs`: $\||D_pH|^2\|_{L^\infty} \le C\|Du^\epsilon\|_{L^\infty}^{2(\gamma-1)} + C$ in `cor:cor2sec84`)**:
   - Replacing the exponent $2(1+\mu) = 2$ by $2(\gamma - 1)$ in `cor:cor2sec84` and `lem:lem1sec12` gives
     $$\|Du^\epsilon\|_{L^\infty} \le C + C\|Du^\epsilon\|_{L^\infty}^{\frac{2(\gamma-1)\alpha}{\beta_0}\left(\frac{r\upsilon}{\theta} + \frac{\tilde{r}\tilde{\upsilon}}{\tilde{\theta}}\right)}.$$
   - With $\beta_0 = \frac{d\lambda}{d-2}$ ($\lambda \uparrow 1$) and $w = \alpha(d-2)$, admissibility $p > d$ and $\tilde{p} > d/2$ as $\theta, \tilde{\theta} \to \infty$ requires $(1-\upsilon)w < 1$ and $(1-\tilde{\upsilon})w < 2$, allowing $\upsilon w \downarrow \max(0, w-1)$ and $\tilde{\upsilon} w \downarrow \max(0, w-2)$. Since $\frac{r}{\theta} \to \frac{d}{2}$, the closing exponent infimum is $(\gamma - 1)\big(\max(0, w-1) + \max(0, w-2)\big) < 1$, which holds iff $w < \frac{3\gamma - 2}{2(\gamma - 1)}$, i.e.,
     $$0 < \alpha < \frac{3\gamma - 2}{2(d - 2)(\gamma - 1)}.$$
   - Comparing with $\frac{\gamma}{d(\gamma - 1)}$:
     $$\frac{3\gamma - 2}{2(d - 2)(\gamma - 1)} \ge \frac{\gamma}{d(\gamma - 1)} \iff (d + 4)\gamma \ge 2d \iff \gamma \ge \frac{2d}{d + 4}.$$
   - For $d = 3$ ($\frac{2d}{d+4} = \frac{6}{7} < 1$) and $d = 4$ ($\frac{2d}{d+4} = 1$), this **strictly exceeds the subquadratic paper's range $\alpha < \frac{\gamma}{d(\gamma-1)}$ for all $\gamma \in (1, 2)$**; for $d \ge 5$, it covers all $\gamma \in [\frac{2d}{d+4}, 2)$, while only the narrow window $1 + \frac{1}{d+1} < \gamma < \frac{2d}{d+4}$ in $d \ge 5$ requires the Section 8–9 mixed-norm maximal-regularity route.

---

## 3. Refinement of `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md`

Cross-checking `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` against both `cpde_final.tex` and `super-April2015.tex` confirms its structural split (Stages 1 and 3 shared; Stage 2 bifurcated) and refines the following technical points:

1. **Label Inventory Precision**: `cpde_final.tex` has `154` active `\label{...}` declarations (`136` mathematical/equation/theorem labels and `18` section/subsection headers) and `17` commented-out labels.
2. **Exact Role of A1 + A9 in the $\mu = 0$ Bridge**: `GomesPimentelSanchezMorgado2015-2016.md` (§4) noted that `adph` at $\mu = 0$ is $|D_pH|^2 \le CH + C$; our check in §2.2 above supplies the exact mathematical bridge showing that subquadratic A1 (`ah`, convexity + $H \ge 1$) + A9 (`asbdpph`, $D^2_{pp}H \le CI$) implies $|D_pH|^2 \le 2CH$ for **every** abstract Hamiltonian satisfying A1–A9, without needing an extra lower bound on $H$.
3. **Adjoint Heat-Kernel vs. Drift-Diffusion Adjoint**: In Section 10 of `cpde_final.tex` (`teo1sec13`), the adjoint equation `ADJ1` is the **pure forward heat equation** $\rho_t - \Delta\rho = 0$ (treating $D_pH \cdot Du^\epsilon_\xi$ as a perturbation controlled via mixed-norm $W^{2,1}_{p,r}$ estimates from `sec10final`), whereas in Section 8 of `super-April2015.tex` (`uReg1`) and Section 12 of `cpde_final.tex` (`mLip`), the adjoint equations `ADJ2` and `ADJw` include the drift term $-\operatorname{div}(D_pH\,\rho)$ or $-\operatorname{div}((2D_xw + D_pH)\rho)$.
4. **Sharpened $\mu = 0$ Exponent Bound**: Using subquadratic A8 (`dphs`) in `cor:cor2sec84` extends the $\mu = 0$ superquadratic adjoint range from $\alpha < \frac{2}{d-2}$ to $\alpha < \frac{3\gamma - 2}{2(d-2)(\gamma - 1)}$, covering all $1 < \gamma < 2$ in $d \in \{3, 4\}$ and $\gamma \in [\frac{2d}{d+4}, 2)$ in $d \ge 5$.

---

## 4. High-Level Proof Dependency DAG

```mermaid
flowchart TD
  subgraph S1["Stage 1: Shared Pre-Closure Estimates (Sections 2-6, 7.1)"]
    A["Assumptions A1-A10 (ah..alphaimp)"]
    PLB["Lax-Hopf Duality (plb)"]
    LL["First-Order Lasry-Lions (pehm, capu)"]
    HJ1["HJ Lower & L1 Bounds (plest, P41, ilb, c4p1)"]
    SOE["Second-Order Bochner Estimate (elsoe1)"]
    ENT["Entropy Integrability Gain (ent-prod, em, cpp2)"]
    LP["Polynomial Lp Gain (lpp1..ppp2, bbkappa)"]
    HK["Heat-Kernel L-infty Bound (imphc0, l8421)"]
  end

  subgraph S2["Stage 2: Subquadratic Mixed-Norm Maximal-Regularity Track (Sections 8-10)"]
    HC1["Exponential Hopf-Cole (c91, lrsqc3)"]
    MR["Mixed-Norm Maximal Regularity (lrsqc2) [EXTERNAL_ADMIT]"]
    C92["Sobolev Bound (c92)"]
    S9["Polynomial Sobolev Bootstrap (lem:newint..teosec10)"]
    TECH["Parameter Feasibility (techlemma) [PIM / SOURCE_GAP]"]
    S10F["Sublinear W2,1_{p,r} Closure (sec10final)"]
    LIP["HJ Lipschitz Bound (teo1sec13)"]
  end

  subgraph S3["Stage 3: Shared Post-Lipschitz Bootstrap & Limit (Sections 11-13)"]
    FP1["FP L-infty & H1 Bootstrap (ent-prod2, firstreg, freg)"]
    BOOT["Parabolic C^{0,alpha} Bootstrap (uregular, mregular, mholder, m+regular)"]
    HCLOG["Logarithmic Hopf-Cole w = -ln m^eps (eq:logm..mLip)"]
    LIM["Uniform Convergence eps -> 0 (lemma01sec17..cor1sec17, teo:intro1)"]
  end

  A --> PLB & LL & HJ1 & SOE & ENT & LP
  PLB --> LL & HK
  HJ1 --> HK & C92 & S9
  LL & SOE --> ENT
  ENT --> LP
  LP & HK --> S9
  HC1 & MR --> C92
  C92 --> S9
  S9 & TECH --> S10F
  S10F --> LIP
  LIP --> FP1 & BOOT & HCLOG
  SOE --> FP1
  FP1 --> BOOT
  BOOT --> HCLOG & LIM
  HCLOG --> LIM
```

---

## 5. Partition of Nodes: Shared with 2016 vs. Mixed-Norm Maximal Regularity

### 5.1 Nodes Requiring Mixed-Norm Maximal Regularity (`MIXED_MAX_REG_CORE` and `MIXED_MAX_REG_DOWNSTREAM`)

- **Core Mixed-Norm Maximal-Regularity Nodes (`MIXED_MAX_REG_CORE`, 5 nodes)**:
  - `lrsqc2` (line 1598): $W^{2,1}_{p,r}(\mathbb{T}^d \times [0,T])$ maximal regularity for $v_t + \Delta v = f$ with $r \ne p$.
  - `c92` (line 332 / proof 1621–1656): applies `lrsqc2` to the Hopf–Cole transform $\psi^\epsilon = e^{-(u^\epsilon - \inf u^\epsilon)/\sigma}$.
  - `rsbqc` (line 1556), `cite:Lad` (line 1607), `cite:LiFM` (line 1607).
- **Downstream Mixed-Norm Polynomial Bootstrap Cone (`MIXED_MAX_REG_DOWNSTREAM`, 32 nodes)**:
  - Section 2.1: `techlemma` (line 516), `gap:techlemma-pim` (line 524), `cite:PIM` (line 298).
  - Section 9: `sec10`, `eq:1sec10`, `eq:2sec10`, `eq:c4`, `lem:newint`, `eq:eq1ni`, `eq:eq2ni`, `eq:eq3ni`, `lemma03sec10`, `eq:eqF`, `eq:eqG`, `eq:eq88plus`, `lemma3sec10`, `eq:5sec10`, `eq:6sec10`, `eq:lrf4`, `eq:eq3sec10`, `cor1sec10`, `cor2sec10`, `lemma4sec10`, `eq:7sec10`, `eq:8sec10`, `teosec10`, `sec10final`, `gap:lemma3sec10-algebra`, `gap:cor2sec10-exponent-typo`.
  - Section 10: `lrsbh`, `teo1sec13`, `eq:heatf`, `7A1`, `step:sec10-step2`, `step:sec10-step3`.
  *(Note: In Section 9, only `lemma2sec10`, `lemma1sec10`, and `eq:3sec10`—which bound $\int_0^T\int_{\mathbb{T}^d} |Du^\epsilon|^\gamma \le C$ from $\iint H \le C$—are independent of `lrsqc2`, and in Section 10, `ADJ1`, `blabla`, and `step:sec10-step1` are pure heat-kernel properties.)*

### 5.2 Nodes Shared with the Superquadratic Paper (`GomesPimentelSanchezMorgado2016`)

1. **Identical in Both Papers (`SHARED_IDENTICAL`, 80 nodes)**:
   - Problem equations (`eq:smfg0`, `itvp`, `eq:smfg`), Assumptions A1–A6 (`ah`, `ag`, `hatele`, `ele`, `aele`, `ag2`, `strong`, `bcc`), entropy identity (`ent-prod`, `lem-ent-prod`), polynomial $L^p$ lemmas (`lpp1`, `elpp1`, `lpp3`, `eq:eq06`, `eq:eq21`, `lpp4`, `ppp1`, `eq:eq17`, `eq:eq18`), heat-kernel $L^\infty(L^p)$ bound (`l8421`), and shared project/Mathlib/external evidence nodes.
2. **Proved Here and Imported Wholesale by `GomesPimentelSanchezMorgado2016` via `\cite{GPM2}` (`SHARED_IMPORTED_BY_2016`, 59 nodes)**:
   - Section 3 (`plb`, `diflaw2`, `lhe2`, `etreze`, `ecatorze`, `pehm`, `ihm`, `capu`), Section 4 (`plest`, `lest`, `P41`, `hest`, `eq:qh1`, `ilb`, `c4p1`), Section 5 (`elsoe1`, `eq:elsoe1`, `mhjr`, `ctpt`), Section 11 (`ent-prod2` through `ddiv`), Section 12 (`eq:logm` through `eq:dw`), and Section 13 (`lemma01sec17` through `cor1sec17`, `rem:uniqueness-sec17`).
3. **Parameterized $\mu = 0$ Analogs in `GomesPimentelSanchezMorgado2016` (`SHARED_MU0_ANALOG`, 23 nodes)**:
   - `asbdpph` ($\leftrightarrow$ `aspdpph` at $\mu = 0$), `alphaimp` ($\leftrightarrow$ `alpha3`), `em` ($\leftrightarrow$ `key-supere` at $\mu = 0$), `cpp2` and `eq:exponent`–`igm-eq3a` ($\leftrightarrow$ `emsupere` at $\mu = 0$), `bbkappa` and `ppp2` ($\leftrightarrow$ `cpi1` at $\mu = 0$), `imphc0`, `teo1sec13` ($\leftrightarrow$ `teo:sec12`), and `teo:intro1` ($\leftrightarrow$ `teo:intro2`).

---

## 6. Complete Node Catalogue (229 Nodes)

| Node ID | Kind | Sec | Line | Disposition | Shared with 2016 | Max-Reg Status | Description |
|---|---|---|---:|---|---|---|---|
| `eq:smfg0` | `definition` | `1` | 220 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Unregularized time-dependent MFG system on $\mathbb{T}^d \times [0,T]$ ($-u_t + H(x,Du) = \Delta u + g(m)$, $m_t - \Delta m - \operatorname{div}(D_pH\,m) = 0$) |
| `itvp` | `definition` | `1` | 230 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Initial-terminal conditions $m(x,0) = m_0(x)$ and $u(x,T) = u_0(x)$ |
| `teo:intro1` | `theorem` | `1` | 272 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `POST_LIP_ISOTROPIC` | Main Theorem 1.1: under A1--A10 ($\text{ah}$--$\text{alphaimp}$), smooth classical solution $(u,m)$ to $\text{eq:smfg0}$--$\text{itvp}$ exists via $\epsilon \to 0$ limit |
| `eq:smfg` | `definition` | `1` | 292 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Regularized MFG system with $g_\epsilon(m^\epsilon) = \eta_\epsilon * g(\eta_\epsilon * m^\epsilon)$ |
| `cpp2` | `theorem` | `1` | 302 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Theorem 1.2 (restated/proved in Section 6): for $d>2$, $1 \le r < \frac{d}{d-2}$, $\|m^\epsilon\|_{L^\infty(0,T;L^r(\mathbb{T}^d))} \le C$; for $d=2$, any $r>1$ |
| `bbkappa` | `theorem` | `1` | 308 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Theorem 1.3 (restated as $\text{ppp2}$ / Corollary in Section 6.2): $\int_{\mathbb{T}^d} (m^\epsilon)^{\beta_1} \le C + C\||D_pH|^2\|_{L^\infty}^r$ for $\beta_1 = \theta\beta_0$, $r = 1/\kappa$ |
| `eq:eq221` | `equation` | `1` | 315 | `HYPOTHESIS` | `SHARED_MU0_ANALOG` | `NONE` | Interpolation exponent formula $\kappa = \frac{2}{d(\theta-1)+2}$ in Theorem $\text{bbkappa}$ |
| `l8421` | `lemma` | `1` | 320 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Lemma 1.4 (special case $r=\infty$ of $\text{imphc0}$): if $p > d/2$, $\|u^\epsilon\|_{L^\infty(0,T;L^\infty(\mathbb{T}^d))} \le C + C\|g_\epsilon(m^\epsilon)\|_{L^\infty(0,T;L^p(\mathbb{T}^d))}$ |
| `c92` | `theorem` | `1` | 332 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_CORE` | Theorem 1.5 (proved in Section 8): mixed-norm Sobolev bound $\|u^\epsilon\|_{W^{2,1}_{p,r}} \le C + C\|(1+|u^\epsilon|^{(2-\gamma)/2})^{-1}|Du^\epsilon|^\gamma\|_{L^{p,r}} + C\|g_\epsilon(m^\epsilon)\|_{L^{p,r}}$ |
| `ma` | `section` | `2` | 353 | `CONTEXT_ONLY` | `SHARED_MU0_ANALOG` | `NONE` | Section 2 header: Main assumptions |
| `subsec:assumptions` | `section` | `2.1` | 362 | `CONTEXT_ONLY` | `SHARED_MU0_ANALOG` | `NONE` | Subsection 2.1 header: Assumptions |
| `ah` | `assumption` | `2.1` | 367 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Assumption A1: $d > 2$; $H \in C^\infty(\mathbb{T}^d \times \mathbb{R}^d)$, $H \ge 1$, $D^2_{pp}H > 0$ (strictly convex in $p$), $g_\epsilon$ doubly mollified |
| `ag` | `assumption` | `2.1` | 383 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Assumption A2: $g: \mathbb{R}^+_0 \to \mathbb{R}^+_0$ smooth, non-decreasing; $u_0, m_0 \in C^\infty(\mathbb{T}^d)$, $m_0 > 0$, $\int_{\mathbb{T}^d} m_0 = 1$ |
| `hatele` | `equation` | `2.1` | 394 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Definition of action integrand $\hat{L}(x,p) = D_pH(x,p)\cdot p - H(x,p)$ |
| `ele` | `equation` | `2.1` | 399 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Legendre transform $L(x,q) = \sup_p (-p\cdot q - H(x,p))$, equalling $\hat{L}(x,p)$ at $q = -D_pH(x,p)$ |
| `aele` | `assumption` | `2.1` | 408 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Assumption A3: $\hat{L}(x,p) \ge c H(x,p) - C$ for $c, C > 0$ |
| `ag2` | `assumption` | `2.1` | 422 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Assumption A4: $G'(w) = g(w)$ and $(w - 1)g(w) \ge c G(w) - C$ |
| `strong` | `assumption` | `2.1` | 433 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Assumption A5: $|D_xH|, |D^2_{xx}H| \le C H + C$ |
| `bcc` | `assumption` | `2.1` | 466 | `HYPOTHESIS` | `SHARED_IDENTICAL` | `NONE` | Assumption A6: for any symmetric $M$, $\operatorname{tr}(D^2_{pp}H M^2) \ge \frac{1}{2}(D^2_{xp}H M + (D^2_{xp}H M)^T) - C(H+1)I$ in the sense of forms |
| `coerca` | `assumption` | `2.1` | 479 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `NONE` | Assumption A7: subquadratic upper bound $H(x,p) \le C|p|^\gamma + C$ with $1 + \frac{1}{d+1} < \gamma < 2$ |
| `dphs` | `assumption` | `2.1` | 487 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `NONE` | Assumption A8: subquadratic gradient growth $|D_pH(x,p)| \le C|p|^{\gamma - 1} + C$ with $\gamma$ from $\text{coerca}$ |
| `asbdpph` | `assumption` | `2.1` | 497 | `HYPOTHESIS` | `SHARED_MU0_ANALOG` | `NONE` | Assumption A9: $|D^2_{xp}H|^2 \le C H$ and $|D^2_{pp}H M|^2 \le C \operatorname{tr}(D^2_{pp}H M^2)$ for symmetric $M$ (identical to 2016 $\text{aspdpph}$ at $\mu=0$) |
| `techlemma` | `lemma` | `2.1` | 516 | `EXTERNAL_ADMIT` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Lemma 2.1: parameter feasibility for $\text{eq:1sec10}$, $\text{eq:2sec10}$, $\text{eq:c4}$, $\text{eq:5sec10}$, $\text{eq:6sec10}$, $\text{eq:7sec10}$, $\text{eq:8sec10}$ when $\alpha < \frac{\gamma}{d(\gamma-1)}$ (proof deferred to unavailable preprint [PIM]) |
| `alphaimp` | `assumption` | `2.1` | 535 | `HYPOTHESIS` | `SHARED_MU0_ANALOG` | `NONE` | Assumption A10: $g(m) \le C + C m^\alpha$ with $0 < \alpha < \frac{\gamma}{d(\gamma - 1)}$ |
| `subsec:sec22` | `section` | `2.2` | 540 | `CONTEXT_ONLY` | `SUBQUAD_ONLY` | `NONE` | Subsection 2.2 header: A model Hamiltonian $H_s(x,p) = a(x)(1+|p|^2)^{\gamma/2} + V(x)$ |
| `apes` | `section` | `3` | 610 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Section 3 header: Preliminary estimates |
| `soc` | `section` | `3.1` | 623 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Subsection 3.1 header: The terminal value problem from the stochastic optimal control point of view |
| `plb` | `proposition` | `3.1` | 635 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Proposition 3.1: Lax--Hopf upper inequality $\int_{\mathbb{T}^d} u^\epsilon(x,t)\zeta(x,t)\,dx \le \int_t^T\int_{\mathbb{T}^d}(L(x,b)+g_\epsilon(m^\epsilon))\zeta + \int_{\mathbb{T}^d} u^\epsilon(x,T)\zeta(x,T)\,dx$ |
| `diflaw2` | `equation` | `3.1` | 641 | `HYPOTHESIS` | `SHARED_IMPORTED_BY_2016` | `NONE` | controlled Fokker--Planck test equation $\zeta_s - \Delta\zeta + \operatorname{div}(b\zeta) = 0$ on $(t,T)$ with $\zeta(\cdot,t) = \zeta_0$ |
| `lhe2` | `equation` | `3.1` | 648 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Inequality display in Proposition $\text{plb}$ |
| `etreze` | `equation` | `3.1` | 683 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Fenchel--Young inequality $-b(x,s)\cdot D_xu^\epsilon(x,s) - L(x,b(x,s)) \le H(x,D_xu^\epsilon(x,s))$ |
| `ecatorze` | `equation` | `3.1` | 691 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Subsolution differential inequality $-u^\epsilon_t - \Delta u^\epsilon - b\cdot D_xu^\epsilon \le L(x,b) + g_\epsilon(m^\epsilon)$ |
| `lle` | `section` | `3.2` | 703 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Subsection 3.2 header: First-order Lasry--Lions estimates |
| `pehm` | `proposition` | `3.2` | 713 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Proposition 3.2: energy bound $\int_0^T\int_{\mathbb{T}^d} G(\eta_\epsilon * m^\epsilon) + \int_0^T\int_{\mathbb{T}^d} H(x,D_xu^\epsilon)m^\epsilon \le C$ |
| `ihm` | `equation` | `3.2` | 717 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Equation display for Proposition $\text{pehm}$ |
| `capu` | `corollary` | `3.2` | 791 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Corollary 3.3: $\int_{\mathbb{T}^d} u^\epsilon(x,0)m^\epsilon(x,0)\,dx \le C$ |
| `best` | `section` | `4` | 801 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Section 4 header: Bounds for the Hamilton-Jacobi equation |
| `plest` | `proposition` | `4` | 810 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Proposition 4.1: lower bound $u^\epsilon(x,t) \ge -(T-t)\max_{y} H(y,0) + \min_{y} u^\epsilon(y,T)$ |
| `lest` | `equation` | `4` | 819 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Inequality display for Proposition $\text{plest}$ |
| `P41` | `proposition` | `4` | 846 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Proposition 4.2: $\int_t^T\int_{\mathbb{T}^d} H(x,D_xu^\epsilon) \le \int_{\mathbb{T}^d} u^\epsilon(x,T) - \int_{\mathbb{T}^d} u^\epsilon(x,t) + \int_t^T\int_{\mathbb{T}^d} g_\epsilon(m^\epsilon)$ |
| `hest` | `equation` | `4` | 851 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Inequality display for Proposition $\text{P41}$ |
| `eq:qh1` | `equation` | `4` | 860 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Integrated HJ identity before using $g_\epsilon \ge 0$ in proof of $\text{P41}$ |
| `ilb` | `corollary` | `4` | 870 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Corollary 4.3: $\|u^\epsilon(\cdot,t)\|_{L^1(\mathbb{T}^d)} \le C + \int_t^T\int_{\mathbb{T}^d} g_\epsilon(m^\epsilon)$ |
| `c4p1` | `corollary` | `4` | 877 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Corollary 4.4: $\int_t^T\int_{\mathbb{T}^d} H(x,D_xu^\epsilon) \le C + C\int_t^T\int_{\mathbb{T}^d} g_\epsilon(m^\epsilon)$ |
| `elsoe` | `section` | `5` | 903 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Section 5 header: Second order estimate |
| `elsoe1` | `proposition` | `5` | 911 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Proposition 5.1: $\int_0^T\int_{\mathbb{T}^d} \operatorname{tr}(D^2_{pp}H(D^2u^\epsilon)^2)m^\epsilon + \int_0^T\int_{\mathbb{T}^d} g'(\eta_\epsilon * m^\epsilon)|D_x(\eta_\epsilon * m^\epsilon)|^2 \le C$ |
| `eq:elsoe1` | `equation` | `5` | 946 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Differentiated-in-$x$ HJ equation $\Delta(-u^\epsilon_t + H(x,D_xu^\epsilon) - \Delta u^\epsilon) = \Delta(g_\epsilon(m^\epsilon))$ |
| `mhjr` | `equation` | `5` | 973 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Bochner-type identity tested against $m^\epsilon$ before applying Assumption $\text{bcc}$ |
| `ctpt` | `equation` | `5` | 989 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Convexity positivity $\int_{\mathbb{T}^d} g'(\eta_\epsilon * m^\epsilon)|D_x(\eta_\epsilon * m^\epsilon)|^2 \ge 0$ |
| `igain` | `section` | `6` | 1011 | `CONTEXT_ONLY` | `SHARED_MU0_ANALOG` | `NONE` | Section 6 header: Integrability gain for the Fokker-Planck equation |
| `rele` | `section` | `6.1` | 1028 | `CONTEXT_ONLY` | `SHARED_MU0_ANALOG` | `NONE` | Subsection 6.1 header: Regularity by the entropy method |
| `ent-prod` | `proposition` | `6.1` | 1033 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Proposition 6.1: entropy dissipation identity for $(m^\epsilon)^{\beta+1}$ ($\beta \ge 0$) |
| `em` | `proposition` | `6.1` | 1056 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Proposition 6.2: $\operatorname{div}(D_pH)$ absorption into $\int Hm^\epsilon + \int \operatorname{tr}(D^2_{pp}H(D^2u^\epsilon)^2)m^\epsilon + \delta\int (m^\epsilon)^{2\beta+1}$ using A9 ($\text{asbdpph}$) |
| `eq:exponent` | `equation` | `6.1` | 1089 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Interpolation weight $\lambda_n = \frac{q_n}{q_n - \beta_n - 1}\frac{2\beta_{n+1} - \beta_n}{1 + 2\beta_{n+1}}$ in proof of Theorem $\text{cpp2}$ |
| `igm-eq5a` | `equation` | `6.1` | 1095 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | H\"older interpolation $\|m\|_{L^{2\beta_{n+1}+1}} \le \|m\|_{L^{1+\beta_n}}^{1-\lambda_n}\|m\|_{L^{q_n}}^{\lambda_n}$ |
| `igm-eq2` | `equation` | `6.1` | 1115 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Time-slice bound $\int_{\mathbb{T}^d} m^{2\beta_{n+1}+1} \le C\|m\|_{L^{q_n}}^{\lambda_n(2\beta_{n+1}+1)}$ |
| `igm-eq4` | `equation` | `6.1` | 1123 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Time-integrated bound $\int_0^T\int_{\mathbb{T}^d} m^{2\beta_{n+1}+1} \le C\int_0^T\|m\|_{L^{q_n}}^{\lambda_n(2\beta_{n+1}+1)}\,dt$ |
| `igm-eq6a` | `equation` | `6.1` | 1135 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Combined entropy + $\operatorname{div}(D_pH)$ inequality at step $n+1$ for $d > 2$ |
| `igm-eq3a` | `equation` | `6.1` | 1146 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Sobolev embedding bound $\|m^{(\beta_{n+1}+1)/2}\|_{L^{2^*}}^2 \le C + C(\int |D_x m^{(\beta_{n+1}+1)/2}|^2 + \int m^{\beta_{n+1}+1})$ |
| `DmaL2` | `corollary` | `6.1` | 1176 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Corollary 6.3 ($d=2$ case): for any $0 < \alpha < 1$, $\|D_x((m^\epsilon)^{\alpha/2})\|_{L^2(0,T;L^2(\mathbb{T}^2))} \le C$ |
| `elep` | `section` | `6.2` | 1210 | `CONTEXT_ONLY` | `SHARED_MU0_ANALOG` | `NONE` | Subsection 6.2 header: Regularity by $L^p$ estimates |
| `lem-ent-prod` | `lemma` | `6.2` | 1216 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Lemma 6.4 (differential form of $\text{ent-prod}$): $\frac{d}{dt}\int (m^\epsilon)^{\beta+1} + \frac{4(\beta+1)}{\beta}\int |D_x(m^\epsilon)^{(\beta+1)/2}|^2 = \beta\int \operatorname{div}(D_pH)(m^\epsilon)^{\beta+1}$ |
| `lpp1` | `lemma` | `6.2` | 1231 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Lemma 6.5 (same as 2016 $\text{lpi1}$): $\frac{d}{dt}\int (m^\epsilon)^\beta \le C\||D_pH|^2\|_{L^\infty}\int (m^\epsilon)^\beta - c\int |D_x(m^\epsilon)^{\beta/2}|^2$ |
| `elpp1` | `equation` | `6.2` | 1235 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Differential inequality display for Lemma $\text{lpp1}$ |
| `def:def1` | `definition` | `6.2` | 1247 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `NONE` | Definition 6.1: for $\theta > 1$, $\beta_0 \in [1, \frac{d}{d-2})$ and $\kappa$ in $\text{eq:eq221}$, define $q = \frac{\theta\beta_0}{\kappa(\theta-1)+1}$ and $\tilde{q} = \frac{2q}{\theta\beta_0}$ |
| `lpp2` | `lemma` | `6.2` | 1254 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Lemma 6.6: $\int (m^\epsilon)^q(\tau,x)\,dx \le (\int (m^\epsilon)^{\beta_0})^{(1-\lambda)q/\beta_0}(\int (m^\epsilon)^{2^*\beta_1/2})^{2\lambda q/(2^*\beta_1)}$ with $\lambda = \frac{\kappa(\theta-1)}{1+(2\kappa-1)(\theta-1)}$ |
| `eq:eq16` | `equation` | `6.2` | 1271 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Algebraic verification $1 - \lambda = \kappa$ and $\lambda = 1 - \kappa$ in proof of Lemma $\text{lpp2}$ |
| `lpp3` | `lemma` | `6.2` | 1285 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Lemma 6.7 (same as 2016 $\text{lpi2}$): $\int (m^\epsilon)^{\beta_1} \le (\int (m^\epsilon)^{\beta_0})^{\theta\kappa}(\int (m^\epsilon)^{2^*\beta_1/2})^{2(1-\kappa)/2^*}$ |
| `eq:eq06` | `equation` | `6.2` | 1295 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | H\"older exponent identity $\frac{1}{\theta\beta_0} = \frac{\kappa}{\beta_0} + \frac{2(1-\kappa)}{2^*\theta\beta_0}$ in proof of Lemma $\text{lpp3}$ |
| `eq:eq21` | `equation` | `6.2` | 1301 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Rearranged H\"older inequality in proof of Lemma $\text{lpp3}$ |
| `lpp4` | `lemma` | `6.2` | 1307 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Lemma 6.8 (same as 2016 $\text{lpi3}$): $(\int (m^\epsilon)^{\beta_1})^{1-\kappa} \le C_\delta + \delta\|(m^\epsilon)^{\beta_1/2}\|_{L^{2^*}}^{2(1-\kappa)}$ |
| `ppp1` | `proposition` | `6.2` | 1329 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Proposition 6.9 (same as 2016 $\text{ppi1}$): $\int (m^\epsilon)^{\beta_1} \le [\int (m^\epsilon)^{\beta_0}]^{\theta\kappa}[C + C(\int |D_x(m^\epsilon)^{\beta_1/2}|^2)^{1-\kappa}]$ |
| `eq:eq17` | `equation` | `6.2` | 1344 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | Sobolev + Lemma $\text{lpp4}$ bound $\|m^{\beta_1/2}\|_{L^{2^*}}^{2(1-\kappa)} \le C(\int |D_x m^{\beta_1/2}|^2)^{1-\kappa} + C$ |
| `ppp2` | `proposition` | `6.2` | 1351 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Proposition 6.10: $\frac{d}{dt}\int (m^\epsilon)^{\beta_1} \le C + C\||D_pH|^2\|_{L^\infty}^r(\int (m^\epsilon)^{\beta_0})^\theta$ and $\|m^\epsilon\|_{L^{\tilde q}(0,T;L^q(\mathbb{T}^d))}^q \le C + C\||D_pH|^2\|_{L^\infty}^{r_1}$ |
| `eq:eq18` | `equation` | `6.2` | 1356 | `PROVED_HERE` | `SHARED_IDENTICAL` | `NONE` | ODE inequality $\frac{d}{dt}\int (m^\epsilon)^{\beta_1} \le C + C\||D_pH|^2\|_{L^\infty}^r(\int (m^\epsilon)^{\beta_0})^\theta$ (same as 2016 $\text{eq:eq08}$) |
| `eq:der` | `equation` | `6.2` | 1419 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Integrated dissipation bound $\int_0^T\int_{\mathbb{T}^d} |D_x(m^{\beta_1/2})|^2\,dx\,dt \le C + C\||D_pH|^2\|_{L^\infty}^r$ |
| `pub` | `section` | `7` | 1438 | `CONTEXT_ONLY` | `SHARED_MU0_ANALOG` | `NONE` | Section 7 header: Power-like bounds for the Hamilton-Jacobi equation |
| `imphc0` | `lemma` | `7` | 1455 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `NONE` | Lemma 7.1: heat-kernel $L^\infty$ bound for $u^\epsilon$ from $g_\epsilon(m^\epsilon) \in L^r(0,T;L^p(\mathbb{T}^d))$ when $\frac{ds}{2p} < 1$ ($\frac{1}{r}+\frac{1}{s}=1$; 2016 proves $r=\infty$ case) |
| `imphc` | `lemma` | `7` | 1520 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Lemma 7.2: polynomial bound $\|u^\epsilon\|_{L^\infty} \le C + C\|Du^\epsilon\|_{L^\infty}^{2(\gamma-1)\theta r_1/\tilde q}$ when $\alpha = \frac{q}{p}$, $p > \frac{ds}{2}$ |
| `imphc2` | `lemma` | `7` | 1539 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Lemma 7.3: polynomial bound $\|u^\epsilon\|_{L^\infty} \le C + C\|Du^\epsilon\|_{L^\infty}^{2(\gamma-1)\alpha r/(\theta\beta_0)}$ when $p > d/2$ and $\alpha = \theta\beta_0/p$ |
| `rsbqc` | `section` | `8` | 1556 | `CONTEXT_ONLY` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_CORE` | Section 8 header: Sobolev regularity for the Hamilton-Jacobi equation |
| `c91` | `lemma` | `8` | 1588 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Lemma 8.1: Hopf--Cole transform $\psi^\epsilon = e^{-(u^\epsilon - \inf u^\epsilon)/\sigma}$ satisfies $-\psi^\epsilon_t - \Delta\psi^\epsilon = [\frac{1}{\sigma}H - \frac{1}{\sigma^2}|Du^\epsilon|^2 - \frac{1}{\sigma}g_\epsilon(m^\epsilon)]\psi^\epsilon$ |
| `eq:e91a` | `equation` | `8` | 1590 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Backward parabolic PDE for $\psi^\epsilon$ in Lemma $\text{c91}$ |
| `lrsqc2` | `lemma` | `8` | 1598 | `EXTERNAL_ADMIT` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_CORE` | Lemma 8.2: mixed-norm maximal regularity $\|v\|_{W^{2,1}_{p,r}(\mathbb{T}^d\times[0,T])} \le C(\|f\|_{L^r(0,T;L^p(\mathbb{T}^d))} + \|v(\cdot,T)\|_{W^{2,p}(\mathbb{T}^d)})$ for $v_t + \Delta v = f$ ($1 < p, r < \infty$), citing [Lad, LiFM] |
| `lrsqc3` | `lemma` | `8` | 1610 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Lemma 8.3: algebraic identity $|D_xu^\epsilon|^2 = \frac{\sigma^2}{(\psi^\epsilon)^2}|D_x\psi^\epsilon|^2 = (-\sigma\Delta u^\epsilon + \frac{\sigma^2}{\psi^\epsilon}\Delta\psi^\epsilon)$ |
| `sec10` | `section` | `9` | 1663 | `CONTEXT_ONLY` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Section 9 header: Polynomial bounds for the derivatives in Sobolev spaces |
| `eq:1sec10` | `equation` | `9` | 1665 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Parameter relation $\kappa = \frac{2}{d(\theta-1)+2}$, $r = \frac{1}{\kappa}$ |
| `eq:2sec10` | `equation` | `9` | 1668 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Parameter definitions $q_\theta = \frac{\theta\beta_0}{\kappa(\theta-1)+1}$ and $\tilde{q}_\theta = \frac{2q_\theta}{\theta\beta_0}$ |
| `lemma2sec10` | `lemma` | `9` | 1672 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Lemma 9.1: $L^1$ space-time bound $\int_0^T\int_{\mathbb{T}^d} |D_xu^\epsilon|^\gamma\,dx\,dt \le C + C\int_0^T\int_{\mathbb{T}^d} g_\epsilon(m^\epsilon)\,dx\,dt$ |
| `eq:c4` | `equation` | `9` | 1682 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Exponent constraint $\alpha < 1 + \frac{2}{d}$ for $\|g_\epsilon(m^\epsilon)\|_{L^1(\mathbb{T}^d\times(0,T))} \le C$ |
| `lemma1sec10` | `lemma` | `9` | 1713 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Lemma 9.2: uniform bound $\int_0^T\int_{\mathbb{T}^d} |D_xu^\epsilon|^\gamma\,dx\,dt \le C$ under $\text{eq:c4}$ |
| `eq:3sec10` | `equation` | `9` | 1717 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Inequality display $\int_0^T\int_{\mathbb{T}^d} |D_xu^\epsilon|^\gamma \le C$ in Lemma $\text{lemma1sec10}$ |
| `lem:newint` | `lemma` | `9` | 1729 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Lemma 9.3: mixed-norm interpolation $\|m^\epsilon\|_{L^{a_\upsilon}(0,T;L^{b_\upsilon}(\mathbb{T}^d))} \le C + C\||D_pH|^2\|_{L^\infty}^{r\upsilon(1-1/\theta)/(\beta_0(\theta-1))}$ |
| `eq:eq1ni` | `equation` | `9` | 1732 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Reciprocal interpolation $\frac{1}{a_\upsilon} = \frac{1-\upsilon}{\tilde{q}_\theta}$ and $\frac{1}{b_\upsilon} = \frac{1-\upsilon}{q_\theta} + \frac{\upsilon}{\theta\beta_0}$ |
| `eq:eq2ni` | `equation` | `9` | 1735 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Closed form $a_\upsilon = \frac{2}{(1-\upsilon)[\kappa(\theta-1)+1]}$ |
| `eq:eq3ni` | `equation` | `9` | 1738 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Closed form $b_\upsilon = \frac{\theta\beta_0}{(1-\upsilon)\kappa(\theta-1)+1}$ |
| `lemma03sec10` | `lemma` | `9` | 1749 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Lemma 9.4: polynomial bound $\|g_\epsilon(m^\epsilon)\|_{L^F(0,T;L^G(\mathbb{T}^d))} \le C + C\|Du^\epsilon\|_{L^\infty}^{2(\gamma-1)\alpha r\upsilon(1-1/\theta)/(\beta_0(\theta-1))}$ for $F = a_\upsilon/\alpha$, $G = b_\upsilon/\alpha$ |
| `eq:eqF` | `equation` | `9` | 1755 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Definition $F = \frac{a_\upsilon}{\alpha} = \frac{2}{\alpha(1-\upsilon)[\kappa(\theta-1)+1]}$ |
| `eq:eqG` | `equation` | `9` | 1759 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Definition $G = \frac{b_\upsilon}{\alpha} = \frac{\theta\beta_0}{\alpha[(1-\upsilon)\kappa(\theta-1)+1]}$ |
| `eq:eq88plus` | `equation` | `9` | 1769 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Substitution of A8 ($\text{dphs}$) into $\text{lem:newint}$ in proof of Lemma $\text{lemma03sec10}$ |
| `lemma3sec10` | `lemma` | `9` | 1776 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Lemma 9.5: mixed-norm $W^{2,1}_{G/\gamma, F/\gamma}$ bound for $u^\epsilon$ in terms of $\|Du^\epsilon\|_{L^\infty}$ and $\|g_\epsilon(m^\epsilon)\|_{L^{	ilde r, 	ilde p}}$ |
| `eq:5sec10` | `equation` | `9` | 1779 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Admissibility conditions $\gamma < F = a_\upsilon/\alpha$ and $\gamma < G = b_\upsilon/\alpha$ (so $r = F/\gamma > 1$, $p = G/\gamma > 1$) |
| `eq:6sec10` | `equation` | `9` | 1783 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Heat-kernel $L^\infty$ admissibility $\frac{d\tilde{s}}{2\tilde{p}} < 1$ for $\tilde{r} = a_{\tilde\upsilon,\tilde\theta}/\alpha$, $\tilde{p} = b_{\tilde\upsilon,\tilde\theta}/\alpha$ |
| `eq:lrf4` | `equation` | `9` | 1798 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Intermediate mixed-norm bound $\|u^\epsilon\|_{W^{2,1}_{p,r}} \le C + C\|u^\epsilon\|_{L^\infty}^{(2-\gamma)/2}\|Du^\epsilon\|_{L^\infty}^{\gamma-1} + C\|g_\epsilon(m^\epsilon)\|_{L^{r,p}}$ |
| `eq:eq3sec10` | `equation` | `9` | 1811 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Combined bound after substituting $\|u^\epsilon\|_{L^\infty} \le C + C\|g_\epsilon(m^\epsilon)\|_{L^{\tilde r, \tilde p}}$ from Lemma $\text{imphc0}$ |
| `cor1sec10` | `corollary` | `9` | 1830 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Corollary 9.6: single-parameter specialization $(\tilde\theta,\tilde\upsilon) = (\theta,\upsilon)$ of Lemma $\text{lemma3sec10}$ |
| `cor2sec10` | `corollary` | `9` | 1850 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Corollary 9.7: interpolation of $\|Du^\epsilon\|_{L^{\gamma r, \gamma p}}$ between $L^\gamma$ ($\text{lemma1sec10}$) and $L^\infty$, yielding exponent $\zeta = \frac{1}{1-\lambda}$ |
| `lemma4sec10` | `lemma` | `9` | 1876 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Lemma 9.8: substitution of $\text{lemma03sec10}$ into $\text{cor2sec10}$ yielding polynomial exponents of $\|Du^\epsilon\|_{L^\infty}$ |
| `eq:7sec10` | `equation` | `9` | 1891 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | First sublinear closing inequality $\frac{(1-\lambda)(\gamma-1)(4\zeta-\gamma\zeta)}{2-\gamma}\frac{r\upsilon\alpha(1-1/\theta)}{\beta_0(\theta-1)} < 1$ |
| `eq:8sec10` | `equation` | `9` | 1892 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Second sublinear closing inequality $\frac{(1-\lambda)(\gamma-1)(2+\gamma\zeta)}{\gamma}\frac{r\upsilon\alpha(1-1/\theta)}{\beta_0(\theta-1)} < 1$ |
| `teosec10` | `theorem` | `9` | 1907 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Theorem 9.9: under parameter constraints $\text{eq:1sec10}$--$\text{eq:8sec10}$, $\|u^\epsilon\|_{W^{2,1}_{G/\gamma, F/\gamma}} \le C + C\|Du^\epsilon\|_{L^\infty}^\delta$ with $\delta < 1$ |
| `sec10final` | `corollary` | `9` | 1924 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Corollary 9.10: existence of $r, p > d+2$ and $\delta < 1$ with $\|u^\epsilon\|_{W^{2,1}_{p,r}} \le C + C\|Du^\epsilon\|_{L^\infty}^\delta$ under A1--A10 (using Lemma $\text{techlemma}$) |
| `lrsbh` | `section` | `10` | 1941 | `CONTEXT_ONLY` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Section 10 header: Lipschitz regularity |
| `teo1sec13` | `theorem` | `10` | 1946 | `PROVED_HERE` | `SHARED_MU0_ANALOG` | `MIXED_MAX_REG_DOWNSTREAM` | Theorem 10.1: uniform Lipschitz bound $\|D_xu^\epsilon\|_{L^\infty(0,T;L^\infty(\mathbb{T}^d))} \le C$ independent of $\epsilon$ |
| `eq:heatf` | `equation` | `10` | 1953 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Rewriting HJ equation as $-u^\epsilon_t + H(x,Du^\epsilon) - \Delta u^\epsilon = f^\epsilon$ with $f^\epsilon = g_\epsilon(m^\epsilon)$ |
| `ADJ1` | `equation` | `10` | 1962 | `HYPOTHESIS` | `SUBQUAD_ONLY` | `NONE` | Forward heat equation $\rho_t - \Delta\rho = 0$ on $(\tau,T)$ with $\rho(\cdot,\tau) = \delta_{x_0}$ |
| `blabla` | `equation` | `10` | 1973 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Test identity $\frac{\partial\rho^\nu}{\partial t} = \nu\rho^{\nu-1}\Delta\rho$ for $0 < \nu < 1$ |
| `7A1` | `equation` | `10` | 1991 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Differentiated-in-$x$ representation $u^\epsilon_\xi(x_0,\tau) = \int_\tau^T\int_{\mathbb{T}^d} (-D_{x_i}H - D_pH\cdot Du^\epsilon_\xi + f^\epsilon_\xi)\rho + \int_{\mathbb{T}^d} u^\epsilon_\xi(x,T)\rho(x,T)$ |
| `irfp` | `section` | `11` | 2048 | `CONTEXT_ONLY` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Section 11 header: Improved regularity for the Fokker-Planck equation |
| `ent-prod2` | `proposition` | `11` | 2058 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Proposition 11.1: $\int_{\mathbb{T}^d} (m^\epsilon)^2(x,t)\,dx + 2\int_0^t\int_{\mathbb{T}^d} |D_xm^\epsilon|^2 \le \int_{\mathbb{T}^d} (m^\epsilon)^2(x,0)\,dx + \int_0^t\int_{\mathbb{T}^d} |D_pH|^2(m^\epsilon)^2$ |
| `firstreg` | `proposition` | `11` | 2078 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Proposition 11.2: $\|m^\epsilon\|_{L^\infty(0,T;L^r(\mathbb{T}^d))} \le C$ for all $1 < r < \infty$, and $\|D_xm^\epsilon\|_{L^2(0,T;L^2(\mathbb{T}^d))} \le C$ |
| `est` | `equation` | `11` | 2099 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Mollified $L^2$ gradient bound $\int_0^T\int_{\mathbb{T}^d} (1 + g'(\eta_\epsilon * m^\epsilon))|D_x(\eta_\epsilon * m^\epsilon)|^2 \le C$ |
| `eq:simple` | `equation` | `11` | 2106 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Time-slice inequality $\int (m^\epsilon)^{\beta_{n+1}+1}(\tau) + c_n\int_0^\tau\int |D_x(m^\epsilon)^{(\beta_{n+1}+1)/2}|^2 \le C + C\int_0^\tau\int (m^\epsilon)^{\beta_{n+1}+1}$ |
| `gg0` | `equation` | `11` | 2145 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Iterated $L^{\beta_{n+1}+1}$ bound $\int_{\mathbb{T}^d} (m^\epsilon)^{\beta_{n+1}+1}(x,\tau)\,dx \le C$ for $\beta_{n+1}+1 = \frac{2^*}{2}(\beta_n+1)$ |
| `freg` | `corollary` | `11` | 2161 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 11.3: $m^\epsilon \in L^\infty([0,T]\times\mathbb{T}^d)$ uniformly in $\epsilon$ |
| `uregular` | `corollary` | `11` | 2177 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 11.4: $u^\epsilon \in W^{2,1}_r([0,T]\times\mathbb{T}^d)$ and $D_xu^\epsilon \in C^{0,\alpha}([0,T]\times\mathbb{T}^d)$ for any $r > 1$ |
| `mregular` | `corollary` | `11` | 2202 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 11.5: $D_xm^\epsilon \in L^r([0,T]\times\mathbb{T}^d)$ for some $r > 2$ (and by iteration for all $r > 1$) |
| `eq:div` | `equation` | `11` | 2215 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Fokker--Planck rewrite $m^\epsilon_t - \Delta m^\epsilon = \operatorname{div}(D_pH\,m^\epsilon)$ |
| `divexp` | `equation` | `11` | 2220 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Expanded divergence $\operatorname{div}(D_pH\,m^\epsilon) = (D^2_{x_ip_i}H + D^2_{p_ip_j}H u^\epsilon_{x_ix_j})m^\epsilon + D_pH\cdot D_xm^\epsilon$ |
| `mholder` | `corollary` | `11` | 2239 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 11.6: $m^\epsilon \in W^{2,1}_r([0,T]\times\mathbb{T}^d)$ ($r>1$) and $m^\epsilon, D_xm^\epsilon \in C^{0,\alpha}$, $D_xu^\epsilon \in W^{2,1}_r$, $D^2_{xx}u^\epsilon, u^\epsilon_t \in C^{0,\alpha}$ |
| `m+regular` | `corollary` | `11` | 2275 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 11.7: higher-order Sobolev and H\"older bootstrap ($D^2_{xx}m^\epsilon, m^\epsilon_t, D^3_{xxx}u^\epsilon, D_xu^\epsilon_t \in C^{0,\alpha}$) |
| `eq:dd(mdiv)` | `equation` | `11` | 2295 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Differentiated divergence $(\operatorname{div}(D_pH\,m^\epsilon))_{x_k}$ expansion |
| `ddiv` | `equation` | `11` | 2301 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Full third-order derivative expansion of $(\operatorname{div}(D_pH\,m^\epsilon))_{x_k}$ |
| `frhct` | `section` | `12` | 2337 | `CONTEXT_ONLY` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Section 12 header: Further regularity Through the Hopf-Cole transformation |
| `eq:logm` | `equation` | `12` | 2341 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Logarithmic Fokker--Planck PDE $-w_t + |D_xw|^2 + D_pH\cdot D_xw = \Delta w - \operatorname{div}(D_pH)$ for $w = -\ln m^\epsilon$ |
| `lhw` | `equation` | `12` | 2363 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Forward Lax--Hopf inequality for $w$: $\int_{\mathbb{T}^d} w(y,\tau)\zeta(y,\tau)\,dy \le \int_{\mathbb{T}^d} w(y,0)\zeta(y,0)\,dy + \int_0^\tau\int_{\mathbb{T}^d} (\frac{|b-D_pH|^2}{4} + \operatorname{div}(D_pH))\zeta$ |
| `dlaw` | `equation` | `12` | 2370 | `HYPOTHESIS` | `SHARED_IMPORTED_BY_2016` | `NONE` | Backward test equation $\zeta_t + \Delta\zeta + \operatorname{div}(b\zeta) = 0$ on $(0,\tau)$ |
| `imphk` | `lemma` | `12` | 2376 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Lemma 12.1: heat-kernel upper bound $w(x,\tau) \le C$ ($m^\epsilon \ge c > 0$) using $b=0$ in $\text{lhw}$ and $D^2_{xx}u^\epsilon \in L^\infty(L^p)$ ($p>d/2$) |
| `atron` | `equation` | `12` | 2380 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Inequality $w(x,\tau) \le \int w(y,0)\theta(y,\tau) + \int_0^\tau\int (\frac{|D_pH|^2}{4} + \operatorname{div}(D_pH))\theta(y,t)$ in proof of Lemma $\text{imphk}$ |
| `ADJw` | `equation` | `12` | 2405 | `HYPOTHESIS` | `SHARED_IMPORTED_BY_2016` | `NONE` | Backward adjoint equation $\rho_t + \Delta\rho - \operatorname{div}((2D_xw + D_pH)\rho) = 0$ on $(0,\tau)$ with $\rho(\cdot,\tau) = \delta_{x_0}$ |
| `7z` | `equation` | `12` | 2410 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Adjoint representation $\int_0^\tau\int |D_xw|^2\rho + w(x_0,\tau) = \int w(x,0)\rho(x,0) + \int_0^\tau\int \operatorname{div}(D_pH)\rho$ |
| `c8p` | `corollary` | `12` | 2420 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 12.2: $\int_0^\tau\int |D_xw|^2\rho \le C + C\int_0^\tau\int |D^2_{xx}u^\epsilon|(\rho + \theta)$ |
| `pqr1` | `equation` | `12` | 2426 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Inequality display for Corollary $\text{c8p}$ |
| `p8p3` | `proposition` | `12` | 2440 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Proposition 12.3: for $\frac{d-1}{d} < \nu < 1$, $\int_0^\tau\int |D\rho^{\nu/2}|^2 \le C + C\int_0^\tau\int |D_xw|^2\rho$ |
| `cor:cor153` | `corollary` | `12` | 2456 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 12.4: combined bound $\int_0^\tau\int |D\rho^{\nu/2}|^2 \le C + C\int_0^\tau\int |D^2_{xx}u^\epsilon|(\rho + \theta)$ |
| `prop:prop153` | `proposition` | `12` | 2469 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Proposition 12.5: for $p > d$ and $\nu$ close to $1$, $\int_0^\tau\int |D\rho^{\nu/2}|^2 \le C + C\|D^2_{xx}u^\epsilon\|_{L^\infty(0,T;L^p(\mathbb{T}^d))}^2$ |
| `nubound` | `equation` | `12` | 2527 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Inequality display $\int_0^T\int_{\mathbb{T}^d} |D\rho^{\nu/2}|^2 \le C$ in Corollary $\text{c8p14}$ |
| `c8p14` | `corollary` | `12` | 2532 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 12.6: uniform bound $\int_0^T\int |D\rho^{\nu/2}|^2 \le C$ and $\int_0^\tau\int |D_xw|^2\rho \le C$ |
| `mLip` | `theorem` | `12` | 2550 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Theorem 12.7: uniform Lipschitz bound $\|D_xw\|_{L^\infty(0,T;L^\infty(\mathbb{T}^d))} \le C$ (and $m^\epsilon \ge c > 0$) |
| `eq:dw` | `equation` | `12` | 2561 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Differentiated-in-$\xi$ representation for $w_\xi(x_0,\tau)$ tested against $\rho$ |
| `sec17` | `section` | `13` | 2601 | `CONTEXT_ONLY` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Section 13 header: Limit as $\epsilon \to 0$ |
| `lemma01sec17` | `lemma` | `13` | 2605 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Lemma 13.1: for $v \in C^{0,\alpha}(\mathbb{T}^d)$, $\|\eta_\epsilon * v - v\|_{L^\infty(\mathbb{T}^d)} \le C\epsilon^\alpha\|v\|_{C^{0,\alpha}(\mathbb{T}^d)}$ |
| `lemma1sec17` | `lemma` | `13` | 2619 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Lemma 13.2: for uniformly bounded $C^{0,\alpha}$ family $v^\epsilon \to v$ in $L^\infty$, $\eta_\epsilon * v^\epsilon \to v$ uniformly |
| `cor1sec17` | `corollary` | `13` | 2628 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollary 13.3: $g_\epsilon(m^\epsilon) \to g(m)$ uniformly on $\mathbb{T}^d \times [0,T]$ along the converging subsequence |
| `prop:model-ham` | `proposition` | `2.2` | 545 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Verification that the model Hamiltonian $H_s(x,p) = a(x)(1+|p|^2)^{\gamma/2} + V(x)$ ($a, V \in C^\infty(\mathbb{T}^d)$, $a > 0$, $V \ge 1$, $1+\frac{1}{d+1} < \gamma < 2$) satisfies Assumptions A1, A3, A5--A9 |
| `step:sec10-step1` | `lemma` | `10` | 1968 | `PROVED_HERE` | `SUBQUAD_ONLY` | `NONE` | Section 10 Step 1: for the fundamental solution $\rho$ of $\rho_t - \Delta\rho = 0$ ($\text{ADJ1}$) and $0 < \nu < 1$, $\int_\tau^T\int_{\mathbb{T}^d} |D_x(\rho^{\nu/2})|^2\,dx\,dt \le C_\nu$ |
| `step:sec10-step2` | `lemma` | `10` | 1986 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Section 10 Step 2: directional differentiation of $\text{eq:heatf}$ along $\xi$ tested against $\rho$ gives $\text{7A1}$ and $|u^\epsilon_\xi(x_0,\tau)| \le C + C\int_\tau^T\int_{\mathbb{T}^d}(|Du^\epsilon|^\gamma + |D_pH||Du^\epsilon_\xi| + |f^\epsilon_\xi|)\rho$ |
| `step:sec10-step3` | `lemma` | `10` | 2004 | `PROVED_HERE` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Section 10 Step 3: H\"older + Sobolev bound on $\int_\tau^T\int (|Du^\epsilon|^\gamma + |D_pH||Du^\epsilon_\xi| + |f^\epsilon_\xi|)\rho$ using Corollary $\text{sec10final}$ ($p, r > d+2$, $\delta < 1$) and Young's inequality to close $\|Du^\epsilon\|_{L^\infty} \le C$ |
| `prop:lhw-unlabelled` | `proposition` | `12` | 2360 | `PROVED_HERE` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Unlabelled Proposition (lines 2360--2374): forward Lax--Hopf inequality $\text{lhw}$ for $w = -\ln m^\epsilon$ tested against backward controlled Fokker--Planck solution $\zeta$ of $\text{dlaw}$ |
| `rem:uniqueness-sec17` | `remark` | `13` | 2663 | `EXTERNAL_ADMIT` | `SHARED_IMPORTED_BY_2016` | `NONE` | Uniqueness of classical solutions to $\text{eq:smfg0}$--$\text{itvp}$ under monotonicity of $g$, cited from Lasry--Lions [ll2, ll3] |
| `P.TorusSobolev` | `evidence` | `ext` | 1 | `EXISTING_PROJECT` | `SHARED_IDENTICAL` | `NONE` | Periodic torus $W^{k,p}(\mathbb{T}^d)$ and cylinder Sobolev spaces (`lean/AnalysisBase/Sobolev/Torus.lean`, `Cylinder.lean`) |
| `P.LpInterpolation` | `evidence` | `ext` | 1 | `EXISTING_PROJECT` | `SHARED_IDENTICAL` | `NONE` | Riesz--Thorin / H\"older $L^p$ interpolation and Young's inequality (`lean/AnalysisBase/Lp/`) |
| `P.ConvexFenchel` | `evidence` | `ext` | 1 | `EXISTING_PROJECT` | `SHARED_IDENTICAL` | `NONE` | Legendre--Fenchel conjugacy and convex subdifferential inequalities (`lean/AnalysisBase/Convex/`) |
| `P.WeakMaxPrinciple` | `evidence` | `ext` | 1 | `EXISTING_PROJECT` | `SHARED_IDENTICAL` | `NONE` | Classical weak maximum / comparison principle (`lean/PDEBase/Elliptic/WeakMaxPrinciple.lean`) |
| `P.MathlibMeasure` | `evidence` | `ext` | 1 | `EXISTING_MATHLIB` | `SHARED_IDENTICAL` | `NONE` | Mathlib Bochner / Lebesgue integration, H\"older's inequality, convolution, and Arzel\`a--Ascoli compactness |
| `S.GPS2016` | `evidence` | `ext` | 1 | `SIBLING_PAPER` | `SHARED_MU0_ANALOG` | `NONE` | Companion superquadratic paper `GomesPimentelSanchezMorgado2016/super-April2015.tex`: shares A1--A6, A9 at $\mu=0$, Sections 3--6, 7 ($r=\infty$), and imports Sections 11--13 wholesale |
| `S.FGU2025` | `evidence` | `ext` | 1 | `SIBLING_PAPER` | `SHARED_IDENTICAL` | `NONE` | Sibling stationary paper `examples/FerreiraGomesUcer2025`: shares torus Bochner trace algebra (`elsoe1`) and Moser/De Giorgi-type iteration templates |
| `ext:heat-kernel-torus` | `evidence` | `ext` | 1468 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Periodic heat kernel $\theta(x,t)$ on $\mathbb{T}^d$: positivity, unit mass, semigroup convolution, and $\|\theta(\cdot,t)\|_{L^q(\mathbb{T}^d)} \le C t^{-d/(2p)}$ ($\frac{1}{p}+\frac{1}{q}=1$), citing Friedman [Fr] |
| `ext:sobolev-embedding-torus` | `evidence` | `ext` | 1079 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Sobolev embedding $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ ($2^* = \frac{2d}{d-2}$ for $d>2$, any $q < \infty$ for $d=2$) and $W^{1,r} \hookrightarrow C^{0,\alpha}$ ($r > d$) |
| `ext:parabolic-cz-isotropic` | `evidence` | `ext` | 2167 | `EXTERNAL_ADMIT` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Isotropic parabolic Calder\'on--Zygmund / $W^{2,1}_r(\mathbb{T}^d \times [0,T])$ regularity and parabolic Sobolev/Morrey embeddings ($r > (d+2)/2 \implies L^\infty$, $r > d+2 \implies Du \in C^{0,\alpha}$), citing [Lad] |
| `ext:lasry-lions-uniqueness` | `evidence` | `ext` | 2663 | `EXTERNAL_PROVE` | `SHARED_IMPORTED_BY_2016` | `NONE` | Lasry--Lions duality uniqueness argument for smooth solutions of $\text{eq:smfg0}$ when $H$ is convex in $p$ and $g$ is non-decreasing [ll2, ll3] |
| `gap:reg-existence` | `gap` | `1` | 296 | `SOURCE_GAP` | `SHARED_IDENTICAL` | `NONE` | Existence, smoothness, and strict positivity $m^\epsilon > 0$ of solutions $(u^\epsilon, m^\epsilon)$ to the doubly-mollified system $\text{eq:smfg}$ (asserted at line 296 as known from standard parabolic theory / [cardaliaguet], without citing a theorem matching the non-monotone doubly-mollified operator) |
| `gap:techlemma-pim` | `gap` | `2.1` | 524 | `SOURCE_GAP` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Proof of Lemma $\text{techlemma}$ (simultaneous solvability of $\text{eq:1sec10}$, $\text{eq:2sec10}$, $\text{eq:c4}$, $\text{eq:5sec10}$, $\text{eq:6sec10}$, $\text{eq:7sec10}$, $\text{eq:8sec10}$ for $0 < \alpha < \frac{\gamma}{d(\gamma-1)}$): deferred at line 524 to an unavailable Mathematica calculation in preprint [PIM] |
| `gap:lrsqc2-statement` | `gap` | `8` | 1601 | `SOURCE_GAP` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_CORE` | Lemma $\text{lrsqc2}$ writes $\|v\|_{W^{2,1}_{p,r}(\mathbb{T}^d\times[0,T])} \le \|f\|_{L^r(0,T;L^p(\mathbb{T}^d))}$ with constant $1$ and omits the terminal datum term $\|v(\cdot,T)\|_{W^{2,p}(\mathbb{T}^d)}$ (and requires $1 < p, r < \infty$, though stated for $p, r \ge 1$) |
| `gap:lemma3sec10-algebra` | `gap` | `9` | 1798 | `SOURCE_GAP` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | In the proof of Lemma $\text{lemma3sec10}$ (lines 1798--1811), $\|(1+|u^\epsilon|^{(2-\gamma)/2})^{-1}|Du^\epsilon|^\gamma\|_{L^{r,p}}$ is bounded above using an upper bound on $|u^\epsilon|$ in the denominator (instead of $\ge 1$), the exponent on $\|u^\epsilon\|_{L^\infty}^{2-\gamma}$ is written as $1/\gamma$ at line 1799 then $1/2$ in $\text{eq:lrf4}$, and lines 1817--1821 substitute $G = 2(\gamma-1)p$ instead of $G = \gamma p$ |
| `gap:cor2sec10-exponent-typo` | `gap` | `9` | 1871 | `SOURCE_GAP` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | In the proof of Corollary $\text{cor2sec10}$ (line 1871), the exponent of $\|g_\epsilon(m^\epsilon)\|_{L^{\tilde r, \tilde p}}$ after raising to $\zeta = \frac{1}{1-\lambda}$ is written as $\frac{2+2\zeta-\zeta\gamma}{2}$, whereas the statement (line 1859) and Lemma $\text{lemma4sec10}$ (line 1891) use $\frac{(4-\gamma)\zeta}{2}$ |
| `gap:mholder-parabolic-embedding` | `gap` | `11` | 2167 | `SOURCE_GAP` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | Corollaries $\text{freg}$ (line 2167), $\text{mregular}$ (line 2227), and $\text{mholder}$ (line 2258) invoke isotropic Sobolev/Morrey embeddings on $[0,T]\times\mathbb{T}^d$ with spatial thresholds ($\beta_n = d$ at line 2152, $r > d$ at line 2258) rather than $(d+1)$-dimensional or parabolic $(d+2)$-dimensional thresholds |
| `gap:c8p-initial-datum-sign` | `gap` | `12` | 2436 | `SOURCE_GAP` | `SHARED_IMPORTED_BY_2016` | `POST_LIP_ISOTROPIC` | In the proof of Corollary $\text{c8p}$ (line 2436), subtracting $\text{atron}$ from $\text{7z}$ leaves $\int_{\mathbb{T}^d} w(x,0)(\rho(x,0) - \theta(x,\tau))\,dx$; the text drops $\int w(x,0)\rho(x,0)\,dx$ as if $w(x,0) \le 0$, whereas $w(\cdot,0) = -\ln m_0$ changes sign and requires $\|\ln m_0\|_{L^\infty} \le C$ (guaranteed by A2 $m_0 > 0$ smooth on $\mathbb{T}^d$) |
| `cite:C1` | `citation` | `bib` | 203 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{C1}` (lines 203) |
| `cite:C2` | `citation` | `bib` | 203 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{C2}` (lines 203) |
| `cite:ll1` | `citation` | `bib` | 203 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{ll1}` (lines 203, 261) |
| `cite:ll2` | `citation` | `bib` | 203 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{ll2}` (lines 203, 246, 279, 706, 769, 772) |
| `cite:ll3` | `citation` | `bib` | 203 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{ll3}` (lines 203, 279, 706, 770) |
| `cite:ll4` | `citation` | `bib` | 203 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{ll4}` (lines 203) |
| `cite:llg2` | `citation` | `bib` | 204 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{llg2}` (lines 204) |
| `cite:cardaliaguet` | `citation` | `bib` | 204 | `EXTERNAL_ADMIT` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{cardaliaguet}` (lines 204, 298) |
| `cite:achdou2013finite` | `citation` | `bib` | 204 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{achdou2013finite}` (lines 204) |
| `cite:GS` | `citation` | `bib` | 204 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GS}` (lines 204) |
| `cite:LCDF` | `citation` | `bib` | 204 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{LCDF}` (lines 204) |
| `cite:LIMA` | `citation` | `bib` | 204 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{LIMA}` (lines 204, 252, 257, 263, 474, 906) |
| `cite:lst` | `citation` | `bib` | 207 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{lst}` (lines 207, 210) |
| `cite:DY` | `citation` | `bib` | 207 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{DY}` (lines 207) |
| `cite:CDY` | `citation` | `bib` | 207 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{CDY}` (lines 207) |
| `cite:llg1` | `citation` | `bib` | 209 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{llg1}` (lines 209) |
| `cite:GueantT` | `citation` | `bib` | 209 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GueantT}` (lines 209) |
| `cite:GMS` | `citation` | `bib` | 210 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GMS}` (lines 210) |
| `cite:GMS2` | `citation` | `bib` | 210 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GMS2}` (lines 210) |
| `cite:GF` | `citation` | `bib` | 210 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GF}` (lines 210) |
| `cite:Ge` | `citation` | `bib` | 211 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{Ge}` (lines 211) |
| `cite:NguyenHuang` | `citation` | `bib` | 211 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{NguyenHuang}` (lines 211) |
| `cite:GPat` | `citation` | `bib` | 212 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GPat}` (lines 212) |
| `cite:GPatVrt` | `citation` | `bib` | 212 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GPatVrt}` (lines 212, 261) |
| `cite:GVrt` | `citation` | `bib` | 213 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GVrt}` (lines 213) |
| `cite:Carmona1` | `citation` | `bib` | 213 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{Carmona1}` (lines 213) |
| `cite:Carmona2` | `citation` | `bib` | 213 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{Carmona2}` (lines 213) |
| `cite:CLLP` | `citation` | `bib` | 214 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{CLLP}` (lines 214, 247, 706, 843) |
| `cite:Cd1` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{Cd1}` (lines 214) |
| `cite:porretta` | `citation` | `bib` | 215 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{porretta}` (lines 215, 246) |
| `cite:Cd2` | `citation` | `bib` | 215 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{Cd2}` (lines 215) |
| `cite:BFl` | `citation` | `bib` | 215 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{BFl}` (lines 215) |
| `cite:KLY` | `citation` | `bib` | 215 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{KLY}` (lines 215) |
| `cite:CrAm` | `citation` | `bib` | 252 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{CrAm}` (lines 252) |
| `cite:GM` | `citation` | `bib` | 261 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GM}` (lines 261) |
| `cite:GIMY` | `citation` | `bib` | 261 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GIMY}` (lines 261) |
| `cite:GPM1` | `citation` | `bib` | 261 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GPM1}` (lines 261) |
| `cite:e` | `citation` | `bib` | 261 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{e}` (lines 261) |
| `cite:GPM3` | `citation` | `bib` | 266 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{GPM3}` (lines 266) |
| `cite:PIM` | `citation` | `bib` | 298 | `EXTERNAL_ADMIT` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_DOWNSTREAM` | Bibliography citation `\cite{PIM}` (lines 298, 524) |
| `cite:E3` | `citation` | `bib` | 344 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{E3}` (lines 344, 1943) |
| `cite:FS` | `citation` | `bib` | 620 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{FS}` (lines 620) |
| `cite:E2` | `citation` | `bib` | 906 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{E2}` (lines 906) |
| `cite:Fr` | `citation` | `bib` | 1595 | `EXTERNAL_PROVE` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{Fr}` (lines 1595) |
| `cite:Lad` | `citation` | `bib` | 1607 | `EXTERNAL_ADMIT` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_CORE` | Bibliography citation `\cite{Lad}` (lines 1607) |
| `cite:LiFM` | `citation` | `bib` | 1607 | `EXTERNAL_ADMIT` | `SUBQUAD_ONLY` | `MIXED_MAX_REG_CORE` | Bibliography citation `\cite{LiFM}` (lines 1607) |
| `cite:T1` | `citation` | `bib` | 1944 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{T1}` (lines 1944) |
| `cite:ES` | `citation` | `bib` | 1944 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{ES}` (lines 1944) |
| `cite:CGMT` | `citation` | `bib` | 1944 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{CGMT}` (lines 1944) |
| `cite:CGT1` | `citation` | `bib` | 1944 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{CGT1}` (lines 1944) |
| `cite:CGT2` | `citation` | `bib` | 1944 | `CONTEXT_ONLY` | `SHARED_IDENTICAL` | `NONE` | Bibliography citation `\cite{CGT2}` (lines 1944) |

---

## 7. `SOURCE_GAP` Inventory & Neutral Author-Review Observations

The following items document steps used without proof (`SOURCE_GAP`) and minor mathematical or typographical discrepancies in `cpde_final.tex`, stated neutrally for author review.

### 7.1 `SOURCE_GAP` Nodes

1. **`gap:reg-existence` (Section 1, lines 292–299, `eq:smfg`)**:
   - **Observation**: The paper states that existence of smooth solutions $(u^\epsilon, m^\epsilon)$ with $m^\epsilon > 0$ for the doubly-mollified problem `eq:smfg` is known from standard parabolic theory (citing `[cardaliaguet]`). Because $g_\epsilon(m^\epsilon) = \eta_\epsilon * g(\eta_\epsilon * m^\epsilon)$ is smooth and bounded for each fixed $\epsilon > 0$ once $m^\epsilon \in C([0,T]; \mathcal{P}(\mathbb{T}^d))$, existence follows from Leray–Schauder / Schauder fixed-point theory on the compact torus, but no self-contained proof is given in the paper.
   - **Formalization impact**: Either axiomatize regularized existence as an interface hypothesis or prove it via Schauder fixed point in `PDEBase`.

2. **`gap:techlemma-pim` (Section 2.1, lines 516–525, `techlemma`)**:
   - **Observation**: The proof of Lemma `techlemma` (asserting the existence of parameters satisfying `eq:1sec10`, `eq:2sec10`, `eq:c4`, `eq:5sec10`, `eq:6sec10`, `eq:7sec10`, `eq:8sec10` with $F/\gamma > d+2$ and $G/\gamma > d+2$ whenever $0 < \alpha < \frac{\gamma}{d(\gamma-1)}$) is omitted and deferred to a Mathematica calculation in the unpublished preprint `[PIM]`.
   - **Formalization impact**: As shown in §2.3 above, for all $1 < \gamma < 2$ in $d \in \{3, 4\}$ and for $\gamma \in [\frac{2d}{d+4}, 2)$ in $d \ge 5$, the $\mu = 0$ superquadratic `techlemma` (`super-April2015.tex:1304–1379`, which has a 50-line elementary 3-case algebraic proof) completely replaces this lemma. If the mixed-norm track is formalized directly, `techlemma` can be proved by exhibiting an explicit rational witness $(\beta_0, \theta, \upsilon, \tilde{\theta}, \tilde{\upsilon}, \lambda)$ as $\theta \to \infty$, $\upsilon \to 0$, $\beta_0 \uparrow \frac{d}{d-2}$.

3. **`gap:lrsqc2-statement` (Section 8, lines 1598–1608, `lrsqc2`)**:
   - **Observation**: Lemma `lrsqc2` writes $\|v\|_{W^{2,1}_{p,r}(\mathbb{T}^d \times [0,T])} \le \|f\|_{L^r(0,T;L^p(\mathbb{T}^d))}$ for $v_t + \Delta v = f$ with $p, r \ge 1$. Three minor points for author review:
     1. A multiplicative constant $C = C(d, p, r, T) > 0$ is omitted on the right-hand side.
     2. The inhomogeneous terminal datum term $+ C\|v(\cdot,T)\|_{W^{2,p}(\mathbb{T}^d)}$ is omitted (in the application to $\psi^\epsilon$ in `c92` at line 1641, $\psi^\epsilon(\cdot,T) = e^{-(u_0 - \inf u^\epsilon)/\sigma}$ has uniformly bounded $C^2(\mathbb{T}^d)$ norm because $u_0$ is smooth and $0 < \psi^\epsilon \le 1$, which is why $+ C$ appears in `c92`).
     3. Mixed-norm $L^r_t L^p_x$ maximal regularity holds in the reflexive range $1 < p, r < \infty$ (Krylov / Ladyženskaja–Solonnikov–Ural'ceva `[Lad]`), not at the endpoints $p = 1$ or $r = 1$.

4. **`gap:lemma3sec10-algebra` (Section 9, lines 1796–1823, `lemma3sec10`)**:
   - **Observation**: Three algebraic steps in the proof of Lemma `lemma3sec10` merit neutral review:
     1. **Denominator direction (lines 1796–1800)**: Theorem `c92` bounds $\|u^\epsilon\|_{W^{2,1}_{p,r}}$ by $\|(1 + |u^\epsilon|^{(2-\gamma)/2})^{-1} |Du^\epsilon|^\gamma\|_{L^{r,p}}$. Since $1 + |u^\epsilon|^{(2-\gamma)/2} \ge 1$, the denominator is bounded below by $1$, giving $\|(1 + |u^\epsilon|^{(2-\gamma)/2})^{-1} |Du^\epsilon|^\gamma\|_{L^{r,p}} \le \||Du^\epsilon|^\gamma\|_{L^{r,p}}$ with **no** factor of $\|u^\epsilon\|_{L^\infty}^{(2-\gamma)/2}$. Instead, lines 1798–1800 multiply by $\|u^\epsilon\|_{L^\infty}^{(2-\gamma)/2}$ (and write the exponent first as $(2-\gamma)/\gamma$ at line 1799 and then $(2-\gamma)/2$ in `eq:lrf4` at line 1798). Because $\|u^\epsilon\|_{L^\infty} \ge 0$, the stated inequality in `eq:lrf4` and `eq:eq3sec10` remains valid (it simply adds a non-negative extra factor $(1 + \|u^\epsilon\|_{L^\infty}^{(2-\gamma)/2}) \ge 1$), while dropping that factor simplifies the exponent of $\|g_\epsilon(m^\epsilon)\|_{L^{\tilde{r}, \tilde{p}}}$ to $0$!
     2. **Substitution of $F, G$ (lines 1817–1821)**: When bounding $\|Du^\epsilon\|_{L^{2(\gamma-1)r, 2(\gamma-1)p}}^{2(\gamma-1)}$, line 1817 writes $\left(\int_0^T (\int |Du^\epsilon|^G)^{F/G}\right)^{\gamma/F}$ as if $2(\gamma-1)p = G$ and $2(\gamma-1)r = F$, whereas line 1785 defined $p = G/\gamma$ and $r = F/\gamma$ (and since $\gamma < 2$, $2(\gamma-1) < \gamma$, so $L^{2(\gamma-1)r, 2(\gamma-1)p}$ is bounded by $L^{\gamma r, \gamma p} = L^{F, G}$ via H\"older's inequality on the finite measure space $\mathbb{T}^d \times [0,T]$).

5. **`gap:cor2sec10-exponent-typo` (Section 9, line 1871, `cor2sec10`)**:
   - **Observation**: In the proof of Corollary `cor2sec10`, raising $\|g_\epsilon(m^\epsilon)\|_{L^{\tilde{r}, \tilde{p}}}^{(2-\gamma)/2}$ and $\|g_\epsilon(m^\epsilon)\|_{L^{\tilde{r}, \tilde{p}}}$ to the power $\zeta = \frac{1}{1-\lambda}$ yields total exponent $\left(\frac{2-\gamma}{2} + 1\right)\zeta = \frac{(4-\gamma)\zeta}{2}$. The statement of Corollary `cor2sec10` (line 1859) and Lemma `lemma4sec10` (line 1891) use the correct expression $\frac{(4-\gamma)\zeta}{2}$, whereas the last line of the proof (line 1871) has the typographical slip $\frac{2+2\zeta-\zeta\gamma}{2}$ (missing $\zeta$ on the first $2$).

6. **`gap:mholder-parabolic-embedding` (Section 11, lines 2152, 2167, 2227, 2258, `freg`, `mregular`, `mholder`)**:
   - **Observation**:
     1. In the proof of Proposition `firstreg` (line 2152), the iteration $\beta_{n+1} + 1 = \frac{2^*}{2}(\beta_n + 1)$ notes "if $\beta_n < d$ (for $\beta_n = d$ the modify slightly the argument)". Here $\frac{2^*}{2} = \frac{d}{d-2} > 1$ is a fixed geometric ratio on $\mathbb{T}^d$ ($d > 2$) independent of $\beta_n$, so $(\beta_n + 1)_{n \ge 0}$ grows geometrically to $+\infty$ without hitting a critical threshold at $\beta_n = d$.
     2. In Corollary `freg` (line 2167), $m^\epsilon \in L^\infty([0,T]\times\mathbb{T}^d)$ is deduced from $(m^\epsilon)^{(\beta_n+1)/2} \in L^2(0,T;H^1(\mathbb{T}^d)) \cap L^\infty(0,T;L^2(\mathbb{T}^d))$ by citing Morrey's theorem on $[0,T]\times\mathbb{T}^d$; since there is no time derivative in that norm, the standard justification is either one step of Moser iteration on $[0,T]\times\mathbb{T}^d$ or parabolic $L^r$ regularity ($m^\epsilon_t - \Delta m^\epsilon = \operatorname{div}(D_pH\,m^\epsilon)$ with bounded drift $D_pH$ and $m^\epsilon \in L^\infty_t L^r_x$ for all $r < \infty$).
     3. In Corollary `mholder` (line 2258), H\"older continuity of $D_xm^\epsilon$ and $D^2_{xx}u^\epsilon, u^\epsilon_t$ on $[0,T]\times\mathbb{T}^d$ is stated for $r > d$; on $(d+1)$-dimensional space-time with parabolic scaling, the standard anisotropic parabolic Sobolev/Morrey threshold is $r > d + 2$ (which holds here because $r > 1$ is arbitrary).

7. **`gap:c8p-initial-datum-sign` (Section 12, line 2436, `c8p`)**:
   - **Observation**: In the proof of Corollary `c8p`, subtracting `atron` ($w(x_0,\tau) \le \int w(y,0)\theta(y,\tau)\,dy + \dots$) from `7z` ($\int_0^\tau\int |D_xw|^2\rho + w(x_0,\tau) = \int w(x,0)\rho(x,0)\,dx + \dots$) gives initial-data term $\int_{\mathbb{T}^d} w(x,0)(\rho(x,0) - \theta(x,\tau))\,dx$. Line 2436 drops $\int_{\mathbb{T}^d} w(x,0)\rho(x,0)\,dx$ and keeps only $-\int_{\mathbb{T}^d} w(y,0)\theta(y,\tau)\,dy$. Since $w(x,0) = -\ln m_0(x)$ and $\int_{\mathbb{T}^d} m_0 = 1$, $w(\cdot,0)$ is not signed, but by Assumption A2 (`ag`), $m_0 > 0$ is smooth on compact $\mathbb{T}^d$, so $\|w(\cdot,0)\|_{L^\infty(\mathbb{T}^d)} = \|\ln m_0\|_{L^\infty(\mathbb{T}^d)} \le C$ and both $\left|\int w(x,0)\rho(x,0)\,dx\right| \le C$ and $\left|\int w(y,0)\theta(y,\tau)\,dy\right| \le C$ hold immediately because $\rho(\cdot,0)$ and $\theta(\cdot,\tau)$ are probability densities.

### 7.2 Minor Typographical Observations (No Effect on Proofs)

- **`imphc0` proof (Section 7, line 1513)**: writes $\left(\int_\tau^T \frac{C}{t^{ds/(2p)}}\right)^{1/s}$ where the heat-kernel time shift is $(t - \tau)^{-ds/(2p)}$; the integral over $t \in (\tau, T)$ is identical after $t - \tau \mapsto t$.
- **`p8p3` proof (Section 12, line 2454)**: the final displayed inequality in the proof omits the exponent $2$ on $|D(\rho^{\nu/2})|^2$ on both sides, whereas the statement of Proposition `p8p3` (line 2445) and line 2450 have the correct square $|D(\rho^{\nu/2})|^2$.
- **Commented-out labels (17 occurrences)**: `cpde_final.tex` contains 17 commented-out `\label{...}` lines (`eq:eq0sec1`, `uconvex`, `alpha`, `capuu`, `eme`, `eq:ent-prod`, `emi`, `l91`, `eq:e91`, `l92`, `eq:eq2`, `eq:4sec10`, duplicate `eq:7sec10`, duplicate `eq:8sec10`, `ADJini1`, `eq:dmdiv`, `eq:laxw`), none of which are referenced by any active `\ref` or `\eqref`.
