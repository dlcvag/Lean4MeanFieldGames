# Proof Dependency Graph: Gomes, Pimentel, Sánchez-Morgado (2016) — Superquadratic Time-Dependent MFG

## 1. Source Metadata & Summary Counts

- **Paper**: Diogo A. Gomes, Edgard A. Pimentel, Héctor Sánchez-Morgado, *Time-dependent mean-field games in the superquadratic case*, ESAIM: Control, Optimisation and Calculus of Variations **22** (2016), no. 2, 562–580.
- **Canonical TeX Source**: `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`
  - **Lines**: `1,392`
  - **SHA-256**: `0e38ea1a400aede6b5f95868b1a29fb696491c1d9c001abb29c596dc58b345fa`
- **Companion Subquadratic TeX Source (`[GPM2]`)**: `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex` (`2,670` lines)
- **Active LaTeX `\label{...}` Declarations**: `87` (`75` mathematical/equation/theorem labels + `12` section/subsection headers; `100%` present in the node table below at their exact declaration lines)
- **Commented-Out LaTeX `\label{...}` Declarations**: `3` (excluded from active nodes, documented in §8 below: `lpubspq` (975), `ubspqrp` (979), `eq:eq9sec8` (983))
- **Active `\cite{...}` Keys**: `48` (`100%` represented as `cite:*` nodes)
- **Total Graph Nodes**: `159` (`87` active labels + `3` unlabelled proof steps + `14` existing/sibling/external evidence nodes + `7` `SOURCE_GAP` nodes + `48` citation nodes)
- **Total Directed Edges**: `269` (stored in `paper_registry/analysis/GomesPimentelSanchezMorgado2016-graph.csv`; verified acyclic with all endpoints declared)

### Node Counts by Disposition

| Disposition | Count | Meaning |
|---|---:|---|
| `PROVED_HERE` | 47 | Proved in `super-April2015.tex` (Sections 4–7: entropy gain, polynomial $L^p$ gain, heat-kernel $L^\infty$ bound, nonlinear adjoint Lipschitz bound, parameter feasibility `techlemma`, and main closures) |
| `HYPOTHESIS` | 22 | Problem equations (`eq:smfg0`, `itvp`, `eq:smfg`), assumptions A1–A10 (`ah`–`alpha3`), and parameter equations |
| `SIBLING_PAPER` | 13 | Proved in companion subquadratic paper `[GPM2]` (`cpde_final.tex`) and imported here (`plb`, `pehm`, `elsoe1`, `lpi1`, `S.GPM2-plest-c4p1`, `S.GPM2-ent-prod`, `S.GPM2-post-lip-bootstrap`), or shared with `FerreiraGomesUcer2025` |
| `EXTERNAL_PROVE` | 13 | Foundational PDE/analysis pillars (`ext:sobolev-embedding-torus`, `ext:heat-kernel-torus`, `ext:linear-fp-solver`, `ext:adjoint-duality-pairing`) and proof citations planned for `AnalysisBase`/`PDEBase` |
| `EXTERNAL_ADMIT` | 3 | Deep isotropic parabolic $W^{2,1}_r$ Calderón–Zygmund regularity and regularized existence citations (`cardaliaguet`, `PIM`) needed only for `teo:intro2` |
| `SOURCE_GAP` | 7 | Steps imported without proof, mis-citations (`pram1` citing `pehm` instead of unweighted $\iint H$), or omitted dimension hypotheses |
| `EXISTING_PROJECT` | 4 | Already formalized in `Lean4MFG` (`Torus.lean`, `Cylinder.lean`, `Lp/`, `Convex/`, `WeakMaxPrinciple.lean`) |
| `EXISTING_MATHLIB` | 1 | Already in Mathlib (measure theory, H\"older, convolution, Arzelà–Ascoli) |
| `CONTEXT_ONLY` | 49 | Section headers and introductory/background citations |

### Node Counts by Closure Target (`teo:sec12` vs. `teo:intro2`)

| Closure Target Tag | Count | Meaning |
|---|---:|---|
| `CLOSURE_TEO_SEC12` | 95 | In the dependency cone of Theorem `teo:sec12` (uniform a priori Lipschitz bound $\|Du^\epsilon\|_{L^\infty(\mathbb{T}^d\times[0,T])} \le C$) |
| `CLOSURE_TEO_INTRO2_ONLY` | 14 | Needed **only** to pass from `teo:sec12` to Main Theorem `teo:intro2` (or the unused $d=2$ branch of `emsupere`) |
| `CONTEXT_OR_UNUSED` | 50 | Section headers, introductory citations, and unused equation `magic` |

---

## 2. Separate Closure Analysis: `teo:sec12` vs. `teo:intro2`

The roadmap identifies `GomesPimentelSanchezMorgado2016` as the cheapest route to a genuine time-dependent MFG theorem because its core regularity loop (`teo:sec12`) avoids both mixed-norm $L^r_t L^p_x$ maximal regularity (`lrsqc2` in the 2015 paper) and the unavailable `[PIM]` Mathematica script (replacing it with the 50-line elementary proof of Lemma `techlemma` at lines 1304–1379).

Separating the dependency cone of **`teo:sec12`** from that of **`teo:intro2`** makes this advantage even sharper:

### 2.1 Closure of Theorem `teo:sec12` (A Priori HJ Lipschitz Bound, `94` Active Nodes)

- **Statement**: Let $(u^\epsilon, m^\epsilon)$ be a smooth positive solution of the regularized MFG system `eq:smfg`–`itvp` on $\mathbb{T}^d \times [0,T]$ ($d > 2$). Under Assumptions A1–A10 (`ah`–`alpha3`, with $0 \le \mu < 1$ and $0 < \alpha < \frac{2}{d(1+\mu)-2}$), there exists a constant $C > 0$ independent of $\epsilon$ such that
  $$\|Du^\epsilon\|_{L^\infty(0,T;L^\infty(\mathbb{T}^d))} \le C.$$
- **Why `teo:sec12` is self-contained and avoids heavy PDE machinery**:
  1. **No Calderón–Zygmund / Schauder parabolic $W^{2,1}_r$ regularity**: Every step in the cone of `teo:sec12` uses only integration by parts, H\"older/Young inequalities, the spatial Sobolev embedding $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$, the explicit $L^q(\mathbb{T}^d)$ norm of the periodic heat kernel, and duality pairing with the linear adjoint equation `ADJ2`.
  2. **No regularized existence fixed-point theorem**: Because `teo:sec12` is an *a priori* estimate for a given smooth solution $(u^\epsilon, m^\epsilon)$ of `eq:smfg`, it does not depend on `gap:reg-existence`.
  3. **Covers both superquadratic ($0 < \mu < 1$) and subquadratic ($\mu = 0$) regimes**: Because Lemma `techlemma` (line 1306) explicitly includes $0 \le \mu < 1$, formalizing `teo:sec12` simultaneously gives the subquadratic Lipschitz theorem (`teo1sec13` of `cpde_final.tex`) for $0 < \alpha < \frac{2}{d-2}$ (and up to $\alpha < \frac{3\gamma-2}{2(d-2)(\gamma-1)}$ when using subquadratic A8 `dphs`).

- **Exact Node Layers in `CLOSURE_TEO_SEC12`**:
  1. **Hypotheses (`16` nodes)**: `itvp`, `gep`, `eq:smfg`, `ah`, `ag`, `ele`, `aele`, `ag2`, `strong`, `bcc`, `superq` (upper bound only), `adph`, `aspdpph`, `alpha3`, `alfacond`, `eq:eq3sec84`, `eq:eq4sec84`, `eq:eqkappa`, `diflaw2`, `ADJ2`.
  2. **Elementary MFG Estimates Imported from `[GPM2]` (`10` nodes)**:
     - Lax–Hopf upper bound: `plb`, `lhe2` (proved in `cpde_final.tex:635–701`, ~65 lines of TeX).
     - First-order Lasry–Lions energy bound: `pehm`, `ihm` (proved in `cpde_final.tex:713–799`, ~85 lines of TeX).
     - HJ lower bound and unweighted $\iint H$ bound: `S.GPM2-plest-c4p1` (`plest`, `P41`, `c4p1` in `cpde_final.tex:810–882`, ~70 lines of TeX).
     - Second-order Bochner trace bound: `elsoe1`, `mhjr` (proved in `cpde_final.tex:911–1007`, ~95 lines of TeX).
     - Fokker–Planck entropy identity: `S.GPM2-ent-prod` (`ent-prod` in `cpde_final.tex:1033–1053`, ~20 lines of TeX) and `lpi1`, `eq:eq02` (`lpp1` in `cpde_final.tex:1231–1245`, ~15 lines of TeX).
  3. **Fokker–Planck Integrability Gain (Section 4, `17` nodes)**:
     - Entropy iteration ($d > 2$): `emsupere`, `key-supere`, `eq:exponente`, `m-interpole`, `igm-eq6ae`, `igm-eq3ae`.
     - Polynomial $L^p$ iteration: `lpi2`, `lpi3`, `ppi1`, `eq:eq6`, `eq:eq07`, `ppi2`, `eq:eq08`, `cpi1`, `eq:cor1`.
     - Interpolated $g_\epsilon(m^\epsilon)$ bound: `lem:lem1sec84`, `cor:cor2sec84`, `capa`.
  4. **Heat-Kernel $L^\infty$ Bound for $u^\epsilon$ (Section 5, `3` nodes)**:
     - `imphc0`, `capb`, `AAA`.
  5. **Nonlinear Adjoint Lipschitz Estimate (Section 6, `14` nodes)**:
     - `uReg1`, `uReg1c`, `capc`, `7A2`, `cram11`, `7B1`, `cram12`, `7B2`, `pram1`, `blabla1`, `step:uReg1-step3`, `rme0`, `step:uReg1-step4`, `eq:k1`.
  6. **Sublinear Parameter Closure (Section 7, `7` nodes)**:
     - `lem:lem1sec12`, `teo:teo1sec12`, `techlemma`, `eq:eq1sec12`, `last`, `I`, `II`, culminating in **`teo:sec12`**.

### 2.2 Additional Closure Required for Main Theorem `teo:intro2` (`CLOSURE_TEO_INTRO2_ONLY`, `14` Nodes)

To pass from `teo:sec12` ($\|Du^\epsilon\|_{L^\infty} \le C$) to `teo:intro2` (existence and uniqueness of a classical solution $(u,m)$ to the unregularized system `eq:smfg0`–`itvp`), the proof requires four additional components not needed by `teo:sec12`:

1. **Existence of Smooth Positive Solutions to the Regularized System `eq:smfg` (`gap:reg-existence`, `cite:cardaliaguet`, `cite:PIM`)**:
   - Requires a Leray–Schauder / Schauder fixed-point theorem on $\mathbb{T}^d \times [0,T]$ for the doubly-mollified coupling $g_\epsilon(m^\epsilon)$ (or axiomatizing regularized existence in the PDE interface).
2. **Isotropic Parabolic $W^{2,1}_r(\mathbb{T}^d \times [0,T])$ Calderón–Zygmund Regularity & Parabolic Morrey Embeddings (`ext:parabolic-cz-isotropic`)**:
   - Used in `[GPM2]` Section 11 (`freg`, `uregular`, `mregular`, `mholder`, `m+regular`) to bootstrap from bounded drift $D_pH(x,Du^\epsilon) \in L^\infty$ to $m^\epsilon \in L^\infty$, $u^\epsilon, m^\epsilon \in W^{2,1}_r$ for all $r < \infty$, and $C^{0,\alpha}$ H\"older bounds on $u^\epsilon_t, D^2_{xx}u^\epsilon, D^3_{xxx}u^\epsilon, m^\epsilon_t, D^2_{xx}m^\epsilon$.
3. **Logarithmic Hopf–Cole $w = -\ln m^\epsilon$ Adjoint Lipschitz Bound (`S.GPM2-post-lip-bootstrap`, Section 12 of `cpde_final.tex:2337–2600`)**:
   - Repeats the heat-kernel + nonlinear adjoint argument (`imphk`–`mLip`) on $w = -\ln m^\epsilon$ using $\|D^2_{xx}u^\epsilon\|_{L^\infty(0,T;L^p(\mathbb{T}^d))} \le C$ ($p > d$) from the parabolic bootstrap, yielding $m^\epsilon \ge c > 0$ and $\|D_x\ln m^\epsilon\|_{L^\infty} \le C$.
4. **Uniform Mollifier Convergence & Arzelà–Ascoli Compactness as $\epsilon \to 0$ (`S.GPM2-post-lip-bootstrap`, Section 13 of `cpde_final.tex:2601–2662`, plus `rem:uniqueness-intro2`)**:
   - Uses `lemma01sec17`–`cor1sec17` ($g_\epsilon(m^\epsilon) \to g(m)$ uniformly) and Arzelà–Ascoli (`P.MathlibMeasure`) to extract a classical limit $(u,m)$ solving `eq:smfg0`–`itvp`, plus Lasry–Lions duality uniqueness (`rem:uniqueness-intro2`).

---

## 3. Foundational Results Needed, What Already Exists, and Recommended Order of Work

### 3.1 Foundational Results Required by `teo:sec12` and `teo:intro2`

| Foundational Pillar | Used By | Existing Coverage in `Lean4MFG` / Mathlib | What Remains to Formalize / Interface |
|---|---|---|---|
| **1. Torus Sobolev Embedding $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$** (`ext:sobolev-embedding-torus`, $2^* = \frac{2d}{d-2}$ for $d > 2$) | `emsupere` (`igm-eq3ae`), `ppi1` (`eq:eq6`), `uReg1` Step 4 (`step:uReg1-step4`) | `lean/AnalysisBase/Sobolev/Torus.lean` and `Cylinder.lean` define periodic Sobolev spaces $W^{k,p}(\mathbb{T}^d)$ and norms; `lean/AnalysisBase/Lp/` provides $L^p$ interpolation (`P.LpInterpolation`). | Prove or expose in `Interface/` the Gagliardo–Nirenberg–Sobolev inequality $\|f\|_{L^{2^*}(\mathbb{T}^d)}^2 \le C(\|Df\|_{L^2(\mathbb{T}^d)}^2 + \|f\|_{L^2(\mathbb{T}^d)}^2)$ for $d > 2$, plus the power chain rule $D(f^{\beta/2}) = \frac{\beta}{2} f^{\beta/2-1} Df$ for smooth positive $f$. |
| **2. Periodic Heat Kernel Bounds on $\mathbb{T}^d$** (`ext:heat-kernel-torus`) | `imphc0` (`AAA`), and in Stage 3 `imphk`, `prop:prop153` | Mathlib has Gaussian/Fourier tools; `PDEBase/Elliptic/WeakMaxPrinciple.lean` has elliptic maximum principle (`P.WeakMaxPrinciple`). | Define or specify the periodic heat semigroup/kernel $\theta(x,t)$ solving $\theta_t - \Delta\theta = 0$ on $\mathbb{T}^d \times (0,\infty)$ with $\theta \ge 0$, $\int_{\mathbb{T}^d} \theta(x,t)\,dx = 1$, representation for $b=0$ in `plb`, and dispersive $L^q$ bound $\|\theta(\cdot,t)\|_{L^q(\mathbb{T}^d)} \le C t^{-d/(2p)}$ ($\frac{1}{p}+\frac{1}{q}=1$). |
| **3. Linear Fokker–Planck / Drift-Diffusion Solver** (`ext:linear-fp-solver`) | `plb` (`diflaw2`), `uReg1` (`ADJ2`, `pram1`), and in Stage 3 `ADJw` | Parabolic cylinder spaces in `AnalysisBase/Sobolev/Cylinder.lean`. | For smooth drift $b: \mathbb{T}^d \times [\tau,T] \to \mathbb{R}^d$ and smooth non-negative initial data $\rho_\tau \in C^\infty(\mathbb{T}^d)$ with $\int_{\mathbb{T}^d} \rho_\tau = 1$, existence of a smooth solution $\rho > 0$ to $\rho_t - \Delta\rho - \operatorname{div}(b\rho) = 0$ on $\mathbb{T}^d \times [\tau,T]$ satisfying $\int_{\mathbb{T}^d} \rho(x,t)\,dx = 1$. |
| **4. Nonlinear Adjoint Method & Mollified-Dirac Duality Pairing** (`ext:adjoint-duality-pairing`) | `uReg1` (`7A2`, `cram11`, `cram12`, `pram1`, `step:uReg1-step3`, `step:uReg1-step4`) | Integration by parts and Bochner integrals in Mathlib (`P.MathlibMeasure`). | **Key formalization simplification**: Instead of distribution-valued initial data $\rho(\cdot,\tau) = \delta_{x_0}$, test against the smooth solution $\rho^\eta$ with mollified initial data $\rho^\eta(\cdot,\tau) = \eta_\delta(\cdot - x_0) \ge 0$, $\int \eta_\delta = 1$. Every step in `7A2`, `cram11`, `cram12`, `pram1`, and Steps 3–4 holds for $\rho^\eta$ by classical smooth integration by parts with constants independent of $\delta$, and taking $\sup_{x_0, \delta}$ recovers $\|u^\epsilon(\cdot,\tau)\|_{L^\infty}$ and $\|Du^\epsilon(\cdot,\tau)\|_{L^\infty}$ directly! |

### 3.2 Recommended Order of Work (7 Phases)

1. **Phase 1 — Parameter Algebra (`techlemma`, `eq:eq3sec84`, `eq:eq4sec84`, `eq:eq1sec12`, `last`, `I`, `II`)**:
   - Pure real/rational algebra (~50 lines of TeX, zero PDE dependencies). Formalize `techlemma` first to lock in the exact exponent hypotheses ($d > 2$, $0 \le \mu < 1$, $0 < \alpha < \frac{2}{d(1+\mu)-2}$).
2. **Phase 2 — Foundational Torus & Linear Adjoint Interface (`PDEBase`)**:
   - Expose the periodic Sobolev $2^*$ inequality (`ext:sobolev-embedding-torus`), periodic heat-kernel $L^q$ dispersive bound (`ext:heat-kernel-torus`), and smooth linear drift-diffusion test-function duality with mollified Dirac data $\eta_\delta(\cdot - x_0)$ (`ext:linear-fp-solver`, `ext:adjoint-duality-pairing`).
3. **Phase 3 — Shared Elementary MFG Estimates (`plb`, `pehm`, `S.GPM2-plest-c4p1`, `elsoe1`, `S.GPM2-ent-prod`)**:
   - Formalize the 5 shared elementary propositions from `[GPM2]` Sections 3–6.1 (`cpde_final.tex:635–1053`). These are reused identically by both the 2015 and 2016 papers.
4. **Phase 4 — Fokker–Planck Integrability Gain & Heat-Kernel HJ Bound (`emsupere`, `lpi1`–`cpi1`, `lem:lem1sec84`, `cor:cor2sec84`, `imphc0`)**:
   - Formalize Section 4 (`emsupere` for $d > 2$, the polynomial ODE step `lpi1`–`cpi1`, and interpolation `lem:lem1sec84`–`cor:cor2sec84`) and Section 5 (`imphc0`).
5. **Phase 5 — Nonlinear Adjoint Method (`cram11`, `cram12`, `pram1`, `uReg1`, `uReg1c`)**:
   - Formalize Section 6 using smooth mollified-Dirac adjoint solutions $\rho^\eta$, routing the unweighted $\iint H$ bound in `pram1` through `S.GPM2-plest-c4p1` + `emsupere` (fixing `gap:pram1-pehm-vs-h-integral`).
6. **Phase 6 — Closure of `teo:sec12` (`lem:lem1sec12`, `teo:teo1sec12`, `teo:sec12`)**:
   - Combine Phases 1, 4, and 5 via Young's inequality (`lem:lem1sec12`–`teo:teo1sec12`) to complete **`teo:sec12`** (and its $\mu = 0$ subquadratic specialization).
7. **Phase 7 — Post-Lipschitz Bootstrap and $\epsilon \to 0$ Limit (`teo:intro2` and `cpde_final.tex` `teo:intro1`)**:
   - Formalize Sections 11–13 of `cpde_final.tex` (`S.GPM2-post-lip-bootstrap`) against the isotropic parabolic $W^{2,1}_r$ interface (`ext:parabolic-cz-isotropic`) and regularized existence (`gap:reg-existence`) to complete both **`teo:intro2`** (2016) and **`teo:intro1`** (2015).

---

## 4. Refinement of `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md`

Checking `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` against `super-April2015.tex` confirms its three-stage architecture and adds the following refinements:

1. **Exact Label & Citation Counts**: `super-April2015.tex` has `87` active `\label{...}` declarations (`75` mathematical/equation/theorem labels + `12` section/subsection headers), `3` commented-out labels (`lpubspq`, `ubspqrp`, `eq:eq9sec8`), and `48` unique `\cite{...}` keys.
2. **Correction of the `pram1` Unweighted $\iint H$ Dependency (`gap:pram1-pehm-vs-h-integral`)**: `super-April2015.tex` (line 1121) cites Proposition `pehm` ($\iint Hm^\epsilon \le C$) to bound the unweighted integral $\int_\tau^T\int_{\mathbb{T}^d} |Du^\epsilon|^\mu H(x,Du^\epsilon)\,dx\,dt$. In fact, bounding the unweighted integral $\int_0^T\int_{\mathbb{T}^d} H(x,Du^\epsilon)\,dx\,dt$ requires Corollary `c4p1` of `[GPM2]` ($\iint H \le C + C\iint g_\epsilon(m^\epsilon)$) combined with Theorem `emsupere` ($\iint g_\epsilon(m^\epsilon) \le C$ since $\alpha < \frac{2}{d(1+\mu)-2} < \frac{d(1+\mu)}{d(1+\mu)-2}$). Consequently, Section 4 of `[GPM2]` (`plest`, `P41`, `c4p1`) is a required dependency of `pram1` (and not only of `imphc0`).
3. **Role of `superq` (`gap:cor2sec84-uses-superq-upper`)**: While `superq` is never cited by `\ref{superq}` in any proof, its **upper bound** $H(x,p) \le c_2|p|^{2+\mu} + C_2$ is implicitly used in the 1-line proof of Theorem `cor:cor2sec84` (line 919) to deduce $|D_pH(x,p)|^2 \le C H(x,p)|p|^\mu + C \le C|p|^{2(1+\mu)} + C$ from `adph`. Its **lower bound** $c_1|p|^{2+\mu} + C_1 \le H(x,p)$ is completely unused.
4. **Mollified-Dirac Formalization of `ADJ2`**: Using $\rho^\eta(\cdot,\tau) = \eta_\delta(\cdot - x_0)$ eliminates distributional Dirac delta initial data from `ADJ2` while preserving every algebraic step of `7A2`–`uReg1`.

---

## 5. High-Level Proof Dependency DAG (`teo:sec12` vs. `teo:intro2`)

```mermaid
flowchart TD
  subgraph C1["Closure of teo:sec12 (A Priori HJ Lipschitz Bound — No W2,1_r CZ Required)"]
    A["Assumptions A1-A10 (ah..alpha3)"]
    GPM2E["Imported [GPM2] Elementary Bounds (plb, pehm, elsoe1, plest/c4p1, ent-prod)"]
    EMS["Entropy Integrability Gain (key-supere, emsupere)"]
    LPI["Polynomial Lp Gain (lpi1..cpi1)"]
    INT["Interpolated g_eps Bound (lem:lem1sec84, cor:cor2sec84)"]
    HK["Heat-Kernel L-infty Bound (imphc0)"]
    ADJ["Nonlinear Adjoint Method (ADJ2, cram11, cram12, pram1, uReg1, uReg1c)"]
    TECH["Parameter Feasibility (techlemma: 50-line 3-case proof)"]
    CLOS["Sublinear Closure (lem:lem1sec12, teo:teo1sec12, teo:sec12)"]
  end

  subgraph PILLARS["Foundational Pillars for teo:sec12"]
    P1["Torus Sobolev 2* (ext:sobolev-embedding-torus)"]
    P2["Periodic Heat Kernel Lq (ext:heat-kernel-torus)"]
    P3["Linear FP Solver & Adjoint Duality (ext:linear-fp-solver, ext:adjoint-duality-pairing)"]
  end

  subgraph C2["Additional Closure for teo:intro2 (Classical Solution via eps -> 0)"]
    REG["Regularized Existence for eq:smfg (gap:reg-existence)"]
    CZ["Isotropic Parabolic W2,1_r CZ Regularity (ext:parabolic-cz-isotropic)"]
    BOOT["Imported [GPM2] Sec 11-13 Bootstrap & Hopf-Cole ln m^eps (S.GPM2-post-lip-bootstrap)"]
    MAIN["Main Theorem 1.1 (teo:intro2)"]
  end

  A --> GPM2E & EMS & INT & ADJ & TECH
  P1 --> EMS & LPI & ADJ
  P2 --> HK
  P3 --> ADJ
  GPM2E --> EMS & LPI & HK & ADJ
  EMS --> LPI & INT & ADJ
  LPI --> INT
  INT & HK & ADJ --> CLOS
  TECH --> CLOS
  CLOS --> BOOT
  REG & CZ & BOOT --> MAIN
```

---

## 6. Complete Node Catalogue (159 Nodes)

| Node ID | Kind | Sec | Line | Disposition | Closure Target | Description |
|---|---|---|---:|---|---|---|
| `eq:smfg0` | `definition` | `1` | 218 | `HYPOTHESIS` | `CLOSURE_TEO_INTRO2_ONLY` | Unregularized time-dependent MFG system on $\mathbb{T}^d \times [0,T]$ ($-u_t + H(x,Du) = \Delta u + g(m)$, $m_t - \operatorname{div}(D_pH\,m) = \Delta m$) |
| `itvp` | `definition` | `1` | 225 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Initial-terminal conditions $u(x,T) = u_T(x)$ and $m(x,0) = m_0(x)$ |
| `teo:intro2` | `theorem` | `1` | 267 | `PROVED_HERE` | `CLOSURE_TEO_INTRO2_ONLY` | Main Theorem 1.1: under A1--A10 ($\text{ah}$--$\text{alpha3}$), classical solution $(u,m)$ to $\text{eq:smfg0}$--$\text{itvp}$ exists (unique if $g$ is monotone) |
| `ma` | `section` | `2` | 279 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Section 2 header: Main assumptions and outline of the proof |
| `subsec:assumptions` | `section` | `2.1` | 284 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Subsection 2.1 header: Assumptions |
| `ah` | `assumption` | `2.1` | 288 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A1: $H \in C^\infty(\mathbb{T}^d \times \mathbb{R}^d)$, $H \ge 1$, $D^2_{pp}H > 0$ (strictly convex in $p$), $g_\epsilon$ doubly mollified (implicitly $d > 2$) |
| `ag` | `assumption` | `2.1` | 304 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A2: $g: \mathbb{R}^+_0 \to \mathbb{R}^+_0$ smooth, non-decreasing; $u_T, m_0 \in C^\infty(\mathbb{T}^d)$, $m_0 > 0$, $\int_{\mathbb{T}^d} m_0 = 1$ |
| `ele` | `equation` | `2.1` | 317 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Legendre transform $L(x,q) = \sup_p (-p\cdot q - H(x,p))$, equalling $\hat{L}(x,p) = D_pH(x,p)\cdot p - H(x,p)$ at $q = -D_pH(x,p)$ |
| `aele` | `assumption` | `2.1` | 326 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A3: $\hat{L}(x,p) = D_pH(x,p)\cdot p - H(x,p) \ge c H(x,p) - C$ for $c, C > 0$ |
| `ag2` | `assumption` | `2.1` | 336 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A4: $G'(w) = g(w)$ and $(w - 1)g(w) \ge c G(w) - C$ |
| `strong` | `assumption` | `2.1` | 349 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A5: $|D_xH|, |D^2_{xx}H| \le C H + C$ |
| `bcc` | `assumption` | `2.1` | 366 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A6: $\operatorname{Tr}(D^2_{pp}H M^2) \ge \frac{1}{2}(D^2_{xp}H M + (D^2_{xp}H M)^T) - C(H+1)I$ for symmetric $M$ |
| `superq` | `assumption` | `2.1` | 377 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A7: $c_1 |p|^{2+\mu} + C_1 \le H(x,p) \le c_2 |p|^{2+\mu} + C_2$ ($0 \le \mu < 1$, $c_1 \ge 0$, $c_2 > 0$; only upper bound is used in $\text{cor:cor2sec84}$) |
| `adph` | `assumption` | `2.1` | 385 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A8: $|D_pH(x,p)|^2 \le C H(x,p)|p|^\mu + C$ with $\mu$ from $\text{superq}$ |
| `aspdpph` | `assumption` | `2.1` | 391 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A9: $|D^2_{xp}H|^2 \le C H^{(2+2\mu)/(2+\mu)}$ and $|D^2_{pp}H M|^2 \le C H^{\mu/(2+\mu)}\operatorname{Tr}(D^2_{pp}H M^2)$ |
| `magic` | `equation` | `2.1` | 406 | `HYPOTHESIS` | `CONTEXT_OR_UNUSED` | Critical exponent equality $\frac{1}{1-\mu}(\frac{r\upsilon}{\theta}+\frac{\tilde r\tilde\upsilon}{\tilde\theta})\frac{2(1+\mu)\alpha}{\beta_0} = 1$ (motivational display; proofs use strict inequality $\text{eq:eq1sec12}$) |
| `alpha3` | `assumption` | `2.1` | 412 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Assumption A10: $g(m) \le C + C m^\alpha$ with $0 < \alpha < \frac{2}{d(1+\mu)-2}$ ($0 \le \mu < 1$, $d > 2$) |
| `outline` | `section` | `2.2` | 416 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Subsection 2.2 header: Outline of the proof |
| `gep` | `equation` | `2.2` | 420 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Double mollification $g_\epsilon(m) = \eta_\epsilon * g(\eta_\epsilon * m)$ |
| `eq:smfg` | `definition` | `2.2` | 425 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Regularized MFG system ($-u^\epsilon_t + H(x,Du^\epsilon) = \Delta u^\epsilon + g_\epsilon(m^\epsilon)$, $m^\epsilon_t - \operatorname{div}(D_pH\,m^\epsilon) = \Delta m^\epsilon$) |
| `cor:cor2sec84` | `theorem` | `2.2` | 438 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Theorem 2.1 (proved in Section 5.3): $\|g_\epsilon(m^\epsilon)\|_{L^\infty(0,T;L^p(\mathbb{T}^d))} \le C + C\|Du^\epsilon\|_{L^\infty}^{2(1+\mu)r\upsilon\alpha/(\theta\beta_0)}$ |
| `eq:eq3sec84` | `equation` | `2.2` | 445 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Parameter definitions $\kappa = \frac{2}{d(\theta-1)+2}$ and $r = \frac{1}{\kappa}$ |
| `eq:eq4sec84` | `equation` | `2.2` | 448 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Interpolated exponent definition $p = \frac{\beta_\upsilon}{\alpha} = \frac{\theta\beta_0}{\alpha(\theta+\upsilon-\theta\upsilon)}$ |
| `capa` | `equation` | `2.2` | 452 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Inequality display for Theorem $\text{cor:cor2sec84}$ |
| `imphc0` | `lemma` | `2.2` | 461 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Lemma 2.1 (proved in Section 6): for $p > d/2$, $\|u^\epsilon\|_{L^\infty(0,T;L^\infty(\mathbb{T}^d))} \le C + C\|g_\epsilon(m^\epsilon)\|_{L^\infty(0,T;L^p(\mathbb{T}^d))}$ |
| `capb` | `equation` | `2.2` | 464 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Inequality display for Lemma $\text{imphc0}$ |
| `uReg1c` | `theorem` | `2.2` | 477 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Theorem 2.2 (proved in Section 7): for $p > d$, $\|Du^\epsilon\|_{L^\infty} \le C + C\|g_\epsilon(m^\epsilon)\|_{L^\infty(L^p)}^{1/(1-\mu)}(1 + \|u^\epsilon\|_{L^\infty}^{1/(1-\mu)})$ |
| `capc` | `equation` | `2.2` | 483 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Inequality display for Theorem $\text{uReg1c}$ |
| `teo:sec12` | `theorem` | `2.2` | 497 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Theorem 2.3 (proved in Section 8): under A1--A10 ($\text{ah}$--$\text{alpha3}$), $Du^\epsilon \in L^\infty(\mathbb{T}^d \times [0,T])$ uniformly in $\epsilon$ |
| `sec:eles` | `section` | `3` | 528 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Section 3 header: Elementary estimates |
| `apes` | `section` | `3` | 529 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Secondary label on Section 3: Elementary estimates |
| `plb` | `proposition` | `3` | 536 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Proposition 3.1 (imported from [GPM2] Prop. 3.1): Lax--Hopf upper bound $\int_{\mathbb{T}^d} u^\epsilon(x,t)\zeta(x,t)\,dx \le \int_t^T\int (L(x,b)+g_\epsilon(m^\epsilon))\zeta + \int u^\epsilon(x,T)\zeta(x,T)$ |
| `diflaw2` | `equation` | `3` | 542 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Controlled Fokker--Planck test PDE $\zeta_s - \Delta\zeta + \operatorname{div}(b\zeta) = 0$ on $(t,T)$ |
| `lhe2` | `equation` | `3` | 549 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Inequality display for Proposition $\text{plb}$ |
| `pehm` | `proposition` | `3` | 558 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Proposition 3.2 (imported from [GPM2] Prop. 3.2): first-order energy bound $\int_0^T\int G(\eta_\epsilon * m^\epsilon) + \int_0^T\int H(x,Du^\epsilon)m^\epsilon \le C$ |
| `ihm` | `equation` | `3` | 562 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Inequality display for Proposition $\text{pehm}$ |
| `elsoe1` | `proposition` | `3` | 570 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Proposition 3.3 (imported from [GPM2] Prop. 5.1): second-order bound $\int_0^T\int \operatorname{Tr}(D^2_{pp}H(D^2u^\epsilon)^2)m^\epsilon + \int_0^T\int g'(\eta_\epsilon * m^\epsilon)|D_x(\eta_\epsilon * m^\epsilon)|^2 \le C$ |
| `mhjr` | `equation` | `3` | 583 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Inequality display for Proposition $\text{elsoe1}$ |
| `igain` | `section` | `4` | 592 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Section 4 header: Integrability gain for the Fokker-Planck equation |
| `rele` | `section` | `4.1` | 606 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Subsection 4.1 header: Regularity by the entropy method |
| `emsupere` | `theorem` | `4.1` | 612 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Theorem 4.1: for $d > 2$ and $1 \le r < \frac{d(1+\mu)}{d(1+\mu)-2}$, $\|m^\epsilon\|_{L^\infty(0,T;L^r(\mathbb{T}^d))} \le C$ (and for $d=2$, $1 < r < 2 + 1/\mu$) |
| `key-supere` | `equation` | `4.1` | 637 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Absorption of $\beta\operatorname{div}(D_pH)m^{\beta+1}$ into $\int Hm + \int \operatorname{Tr}(D^2_{pp}H(D^2u)^2)m + \delta\int m^{(2+\mu)\beta+1}$ via A9 ($\text{aspdpph}$) |
| `eq:exponente` | `equation` | `4.1` | 652 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Interpolation weight $\lambda_n = \frac{q_n}{q_n - \beta_n - 1}\frac{(2+\mu)\beta_{n+1} - \beta_n}{1 + (2+\mu)\beta_{n+1}}$ |
| `m-interpole` | `equation` | `4.1` | 657 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Time-slice interpolation $\int_{\mathbb{T}^d} m^{(2+\mu)\beta_{n+1}+1} \le C\|m\|_{L^{q_n}}^{\lambda_n((2+\mu)\beta_{n+1}+1)}$ |
| `igm-eq6ae` | `equation` | `4.1` | 667 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Combined entropy + $\operatorname{div}(D_pH)$ inequality at step $n+1$ for $d > 2$ |
| `igm-eq3ae` | `equation` | `4.1` | 679 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Sobolev embedding bound $\|m^{(\beta_{n+1}+1)/2}\|_{L^{2^*}}^2 \le C + C(\int |D_xm^{(\beta_{n+1}+1)/2}|^2 + \int m^{\beta_{n+1}+1})$ |
| `eq:1` | `equation` | `4.1` | 711 | `PROVED_HERE` | `CLOSURE_TEO_INTRO2_ONLY` | Time-slice interpolation $\int m^{(2+\mu)\beta_{n+1}+1} \le C\|m\|_{L^{q_n}}^{1+\beta_{n+1}}$ for the $d = 2$ branch |
| `igm-eq6x` | `equation` | `4.1` | 721 | `PROVED_HERE` | `CLOSURE_TEO_INTRO2_ONLY` | Combined entropy inequality for the $d = 2$ branch |
| `eq:doubt` | `equation` | `4.1` | 731 | `PROVED_HERE` | `CLOSURE_TEO_INTRO2_ONLY` | Sobolev embedding bound in $d = 2$ |
| `elep` | `section` | `4.2` | 746 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Subsection 4.2 header: Regularity by $L^p$ estimates |
| `lpi1` | `lemma` | `4.2` | 753 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Lemma 4.1 (proved in [GPM2] Lemma 6.5): $\frac{d}{dt}\int (m^\epsilon)^\beta \le C\||D_pH|^2\|_{L^\infty}\int (m^\epsilon)^\beta - c\int |D_x((m^\epsilon)^{\beta/2})|^2$ |
| `eq:eq02` | `equation` | `4.2` | 756 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Differential inequality display for Lemma $\text{lpi1}$ |
| `lpi2` | `lemma` | `4.2` | 763 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Lemma 4.2: $\int (m^\epsilon)^{\beta_1} \le (\int (m^\epsilon)^{\beta_0})^{\theta\kappa}(\int (m^\epsilon)^{2^*\beta_1/2})^{2(1-\kappa)/2^*}$ |
| `eq:eqkappa` | `equation` | `4.2` | 768 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Exponent formula $\kappa = \frac{2}{d(\theta-1)+2}$ |
| `lpi3` | `lemma` | `4.2` | 781 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Lemma 4.3: $(\int (m^\epsilon)^{\beta_1})^{1-\kappa} \le C + \delta\|(m^\epsilon)^{\beta_1/2}\|_{L^{2^*}}^{2(1-\kappa)}$ |
| `ppi1` | `proposition` | `4.2` | 798 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Proposition 4.1: $\int (m^\epsilon)^{\beta_1} \le [\int (m^\epsilon)^{\beta_0}]^{\theta\kappa}[C + C(\int |D_x((m^\epsilon)^{\beta_1/2})|^2)^{1-\kappa}]$ |
| `eq:eq6` | `equation` | `4.2` | 807 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Sobolev embedding bound for $(m^\epsilon)^{\beta_1/2}$ |
| `eq:eq07` | `equation` | `4.2` | 816 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Combined Sobolev + Lemma $\text{lpi3}$ bound |
| `ppi2` | `proposition` | `4.2` | 824 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Proposition 4.2: $\frac{d}{dt}\int (m^\epsilon)^{\beta_1} \le C + C\||D_pH|^2\|_{L^\infty}^r(\int (m^\epsilon)^{\beta_0})^\theta$ for $r = 1/\kappa$ |
| `eq:eq08` | `equation` | `4.2` | 826 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | ODE inequality display for Proposition $\text{ppi2}$ |
| `cpi1` | `corollary` | `4.2` | 852 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Corollary 4.1: $\int_{\mathbb{T}^d} (m^\epsilon)^{\beta_1}(\tau,x)\,dx \le C + C\||D_pH|^2\|_{L^\infty}^r$ |
| `eq:cor1` | `equation` | `4.2` | 865 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Time-integrated inequality in proof of Corollary $\text{cpi1}$ |
| `sec84` | `section` | `4.3` | 884 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Subsection 4.3 header: Interpolated bounds |
| `lem:lem1sec84` | `lemma` | `4.3` | 888 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Lemma 4.4: $\|g(m^\epsilon)\|_{L^\infty(0,T;L^p(\mathbb{T}^d))} \le C + C\||D_pH|^2\|_{L^\infty}^{r\upsilon\alpha/(\theta\beta_0)}$ for $\beta_\upsilon = \frac{\theta\beta_0}{\theta+\upsilon-\theta\upsilon}$ |
| `pub` | `section` | `5` | 923 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Section 5 header: Bounds for the Hamilton-Jacobi equation |
| `AAA` | `equation` | `5` | 947 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Heat-kernel convolution integral $\int_\tau^T\int_{\mathbb{T}^d} g_\epsilon(m)(y,t)\theta(y,t-\tau)\,dy\,dt$ in proof of Lemma $\text{imphc0}$ |
| `ram` | `section` | `6` | 1020 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Section 6 header: Regularity by the adjoint method |
| `uReg1` | `theorem` | `6` | 1027 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Theorem 6.1: for $p > d$, $\|Du^\epsilon\|_{L^\infty} \le C + C\|u^\epsilon\|_{L^\infty} + C\|g_\epsilon(m^\epsilon)\|_{L^\infty(L^p)}\|Du^\epsilon\|_{L^\infty}^\mu(1+\|u^\epsilon\|_{L^\infty})$ |
| `ADJ2` | `equation` | `6` | 1046 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Adjoint Fokker--Planck PDE $\rho_t - \Delta\rho - \operatorname{div}(D_pH(x,Du^\epsilon)\rho) = 0$ on $(\tau,T)$ with $\rho(\cdot,\tau) = \delta_{x_0}$ |
| `7A2` | `equation` | `6` | 1054 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Adjoint representation $u^\epsilon(x_0,\tau) = \int_\tau^T\int (D_pH\cdot Du^\epsilon - H + g_\epsilon(m^\epsilon))\rho + \int u^\epsilon(x,T)\rho(x,T)$ |
| `cram11` | `corollary` | `6` | 1059 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Corollary 6.1: $\int_\tau^T\int H\rho + \int_\tau^T\int g_\epsilon(m^\epsilon)\rho \le C + C[u^\epsilon(x_0,\tau) - \int u^\epsilon(x,T)\rho(x,T)]$ |
| `7B1` | `equation` | `6` | 1064 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Inequality display for Corollary $\text{cram11}$ |
| `cram12` | `corollary` | `6` | 1074 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Corollary 6.2: $\int_\tau^T\int_{\mathbb{T}^d} H(x,Du^\epsilon)\rho\,dx\,dt \le C + C\|u^\epsilon\|_{L^\infty(0,T;L^\infty(\mathbb{T}^d))}$ |
| `7B2` | `equation` | `6` | 1079 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Inequality display for Corollary $\text{cram12}$ |
| `pram1` | `proposition` | `6` | 1091 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Proposition 6.1: for $0 < \nu < 1$, $\int_\tau^T\int_{\mathbb{T}^d} |D(\rho^{\nu/2})|^2\,dx\,dt \le C + C\|Du^\epsilon\|_{L^\infty}^\mu(1+\|u^\epsilon\|_{L^\infty})$ |
| `blabla1` | `equation` | `6` | 1104 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Test identity $\frac{\partial\rho^\nu}{\partial t} - \nu\rho^{\nu-1}\operatorname{div}(D_pH\,\rho) = \nu\rho^{\nu-1}\Delta\rho$ |
| `rme0` | `equation` | `6` | 1163 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Coupling gradient integral $\int_\tau^T\int_{\mathbb{T}^d} (g_\epsilon(m^\epsilon))_\xi\rho\,dx\,dt$ in Step 3 of Theorem $\text{uReg1}$ |
| `eq:k1` | `equation` | `6` | 1192 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Interpolation relation $\frac{1}{b(1-\nu/2)} = 1 - \kappa + \frac{2\kappa}{2^*\nu}$ in Step 4 of Theorem $\text{uReg1}$ |
| `sec:sec12` | `section` | `7` | 1241 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Section 7 header: Lipschitz regularity for the Hamilton-Jacobi equation |
| `lem:lem1sec12` | `lemma` | `7` | 1244 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Lemma 7.1: for $p_{\upsilon,\theta} > d$ and $p_{\tilde\upsilon,\tilde\theta} > d/2$, $\|Du^\epsilon\|_{L^\infty} \le C + C\|Du^\epsilon\|_{L^\infty}^{\frac{2(1+\mu)\alpha}{(1-\mu)\beta_0}(\frac{r\upsilon}{\theta}+\frac{\tilde r\tilde\upsilon}{\tilde\theta})}$ |
| `teo:teo1sec12` | `proposition` | `7` | 1282 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Proposition 7.1: under $\text{eq:eq1sec12}$, $Du^\epsilon \in L^\infty(\mathbb{T}^d \times [0,T])$ uniformly in $\epsilon$ |
| `techlemma` | `lemma` | `7` | 1304 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Lemma 7.2: for $0 \le \mu < 1$, $d > 2$, and $\alpha < \frac{2}{d(1+\mu)-2}$, there exist admissible $(\beta_0, \theta, \tilde\theta, \upsilon, \tilde\upsilon)$ satisfying $p > d$, $\tilde p > d/2$, and $\text{eq:eq1sec12}$ |
| `alfacond` | `equation` | `7` | 1308 | `HYPOTHESIS` | `CLOSURE_TEO_SEC12` | Exponent condition $\alpha < \frac{2}{d(1+\mu)-2}$ in Lemma $\text{techlemma}$ |
| `eq:eq1sec12` | `equation` | `7` | 1317 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Sublinear closing condition $\frac{2(1+\mu)\alpha}{(1-\mu)\beta_0}(\frac{r\upsilon}{\theta}+\frac{\tilde r\tilde\upsilon}{\tilde\theta}) < 1$ |
| `last` | `equation` | `7` | 1337 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Equivalent algebraic form $((2+d(\theta-1))\frac{\upsilon}{\theta}+(2+d(\tilde\theta-1))\frac{\tilde\upsilon}{\tilde\theta})w < \lambda d(2-M)$ |
| `I` | `equation` | `7` | 1347 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Reduced parameter inequality $M\theta > (\theta+\upsilon-\theta\upsilon)w$ in proof of Lemma $\text{techlemma}$ |
| `II` | `equation` | `7` | 1348 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Reduced parameter inequality $(\upsilon+\tilde\upsilon)w < 2-M$ in proof of Lemma $\text{techlemma}$ |
| `step:uReg1-step3` | `lemma` | `6` | 1145 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Theorem $\text{uReg1}$ Step 3: directional derivative $u^\epsilon_\xi(x_0,\tau) = \int_\tau^T\int (-D_\xi H\,\rho + (g_\epsilon(m^\epsilon))_\xi\rho) + \int u^\epsilon_\xi(x,T)\rho(x,T)$ and bound on $\int |D_\xi H|\rho$ via A5 ($\text{strong}$) and $\text{cram12}$ |
| `step:uReg1-step4` | `lemma` | `6` | 1170 | `PROVED_HERE` | `CLOSURE_TEO_SEC12` | Theorem $\text{uReg1}$ Step 4: integration by parts on $\text{rme0}$, H\"older ($\frac{1}{a}+\frac{1}{b}+\frac{1}{2}=1$) + Sobolev $2^*$ interpolation for $\rho^{1-\nu/2}$ ($\frac{d-1}{d}<\nu<1$), closing Theorem $\text{uReg1}$ for $p > d$ |
| `rem:uniqueness-intro2` | `remark` | `1` | 271 | `EXTERNAL_PROVE` | `CLOSURE_TEO_INTRO2_ONLY` | Uniqueness of classical solutions to $\text{eq:smfg0}$--$\text{itvp}$ when $g$ is strictly increasing, cited from Lasry--Lions [ll1, ll2] |
| `P.TorusSobolev` | `evidence` | `ext` | 1 | `EXISTING_PROJECT` | `CLOSURE_TEO_SEC12` | Periodic torus $W^{k,p}(\mathbb{T}^d)$ and cylinder Sobolev spaces (`lean/AnalysisBase/Sobolev/Torus.lean`, `Cylinder.lean`) |
| `P.LpInterpolation` | `evidence` | `ext` | 1 | `EXISTING_PROJECT` | `CLOSURE_TEO_SEC12` | Riesz--Thorin / H\"older $L^p$ interpolation and Young's inequality (`lean/AnalysisBase/Lp/`) |
| `P.ConvexFenchel` | `evidence` | `ext` | 1 | `EXISTING_PROJECT` | `CLOSURE_TEO_SEC12` | Legendre--Fenchel conjugacy and convex subdifferential inequalities (`lean/AnalysisBase/Convex/`) |
| `P.WeakMaxPrinciple` | `evidence` | `ext` | 1 | `EXISTING_PROJECT` | `CLOSURE_TEO_SEC12` | Classical weak maximum / comparison principle (`lean/PDEBase/Elliptic/WeakMaxPrinciple.lean`) |
| `P.MathlibMeasure` | `evidence` | `ext` | 1 | `EXISTING_MATHLIB` | `CLOSURE_TEO_SEC12` | Mathlib Bochner / Lebesgue integration, H\"older's inequality, convolution, and Arzel\`a--Ascoli compactness |
| `S.GPM2-plest-c4p1` | `evidence` | `ext` | 930 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Imported from [GPM2] Section 4 (`plest`, `P41`, `c4p1` in `cpde_final.tex:810--882`): lower bound $u^\epsilon \ge -C$ and unweighted space-time bound $\int_0^T\int_{\mathbb{T}^d} H(x,Du^\epsilon)\,dx\,dt \le C + C\int_0^T\int_{\mathbb{T}^d} g_\epsilon(m^\epsilon)\,dx\,dt$ |
| `S.GPM2-ent-prod` | `evidence` | `ext` | 620 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Imported from [GPM2] Prop. 6.1 (`ent-prod` in `cpde_final.tex:1033`): Fokker--Planck entropy dissipation identity for $(m^\epsilon)^{\beta+1}$ |
| `S.GPM2-post-lip-bootstrap` | `evidence` | `ext` | 510 | `SIBLING_PAPER` | `CLOSURE_TEO_INTRO2_ONLY` | Imported from [GPM2] Sections 11--13 (`ent-prod2`..`cor1sec17` in `cpde_final.tex:2048--2662`): once $\|Du^\epsilon\|_{L^\infty} \le C$, gives $m^\epsilon \in L^\infty$, $u^\epsilon, m^\epsilon \in W^{2,1}_r$, $\|D_x\ln m^\epsilon\|_{L^\infty} \le C$, and $\epsilon \to 0$ convergence |
| `S.FGU2025` | `evidence` | `ext` | 570 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Sibling stationary paper `examples/FerreiraGomesUcer2025`: shares periodic Bochner trace algebra (`elsoe1`) and Moser-type power iteration templates |
| `ext:sobolev-embedding-torus` | `evidence` | `ext` | 680 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Foundational Pillar 1 — Torus Sobolev embedding $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ ($2^* = \frac{2d}{d-2}$ for $d>2$, any $q < \infty$ for $d=2$) |
| `ext:heat-kernel-torus` | `evidence` | `ext` | 952 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Foundational Pillar 2 — Periodic heat kernel $\theta(x,t)$ on $\mathbb{T}^d$: positivity, unit mass, semigroup convolution, and $\|\theta(\cdot,t)\|_{L^q(\mathbb{T}^d)} \le C t^{-d/(2p)}$ ($\frac{1}{p}+\frac{1}{q}=1$) |
| `ext:linear-fp-solver` | `evidence` | `ext` | 1046 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Foundational Pillar 3 — Linear Fokker--Planck / drift-diffusion solver on $\mathbb{T}^d \times [\tau,T]$ with smooth drift $b = -D_pH(x,Du^\epsilon)$: existence, positivity $\rho \ge 0$, and mass conservation $\int_{\mathbb{T}^d} \rho(x,t)\,dx = 1$ |
| `ext:adjoint-duality-pairing` | `evidence` | `ext` | 1054 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Foundational Pillar 4 — Nonlinear adjoint duality pairing (`7A2` and Step 3) between $u^\epsilon$ (or $u^\epsilon_\xi$) and the adjoint solution $\rho$ with Dirac / mollified-Dirac initial data $\rho(\cdot,\tau) = \delta_{x_0}$ |
| `ext:parabolic-cz-isotropic` | `evidence` | `ext` | 514 | `EXTERNAL_ADMIT` | `CLOSURE_TEO_INTRO2_ONLY` | Isotropic parabolic Calder\'on--Zygmund $W^{2,1}_r(\mathbb{T}^d \times [0,T])$ regularity and parabolic Morrey embedding ($r > d+2 \implies Du^\epsilon, D_xm^\epsilon \in C^{0,\alpha}$), used only in `CLOSURE_TEO_INTRO2_ONLY` |
| `gap:reg-existence` | `gap` | `2.2` | 432 | `SOURCE_GAP` | `CLOSURE_TEO_INTRO2_ONLY` | Existence, smoothness, and strict positivity $m^\epsilon > 0$ of solutions $(u^\epsilon, m^\epsilon)$ to the doubly-mollified system $\text{eq:smfg}$ (asserted at line 432 as known from standard parabolic theory, citing [cardaliaguet, PIM]; not needed for the a priori theorem $\text{teo:sec12}$) |
| `gap:imported-gpm2-bootstrap` | `gap` | `2.2` | 510 | `SOURCE_GAP` | `CLOSURE_TEO_INTRO2_ONLY` | The entire post-Lipschitz regularity and compactness chain from $\text{teo:sec12}$ ($\|Du^\epsilon\|_{L^\infty} \le C$) to Main Theorem $\text{teo:intro2}$ ($m^\epsilon \in L^\infty$, $u^\epsilon, m^\epsilon \in W^{2,1}_r$, Hopf--Cole $\ln m^\epsilon \in \mathrm{Lip}$, and $\epsilon \to 0$ limit) is summarized in lines 505--526 and imported without proof from [GPM2] Sections 11--13 |
| `gap:imported-gpm2-elementary` | `gap` | `3` | 533 | `SOURCE_GAP` | `CLOSURE_TEO_SEC12` | Propositions $\text{plb}$, $\text{pehm}$, and $\text{elsoe1}$ in Section 3 (lines 528--591), the lower bound $u^\epsilon \ge -C$ in Section 5 (line 930), and the entropy identity in Section 4.1 (line 620) are stated without proof, citing [GPM2] Sections 3--6.1 |
| `gap:lpi1-proof-omitted` | `gap` | `4.2` | 753 | `SOURCE_GAP` | `CLOSURE_TEO_SEC12` | Lemma $\text{lpi1}$ (lines 753--761) is stated without a proof block in `super-April2015.tex` (proved in 6 lines in [GPM2] Lemma 6.5 / `lpp1` by multiplying the FP equation by $\beta(m^\epsilon)^{\beta-1}$ and applying Cauchy--Schwarz) |
| `gap:pram1-pehm-vs-h-integral` | `gap` | `6` | 1121 | `SOURCE_GAP` | `CLOSURE_TEO_SEC12` | In the proof of Proposition $\text{pram1}$ (lines 1121--1125), the unweighted integral $\int_\tau^T\int_{\mathbb{T}^d} |Du^\epsilon|^\mu H(x,Du^\epsilon)\,dx\,dt$ is bounded by $\|Du^\epsilon\|_{L^\infty}^\mu \int_\tau^T\int_{\mathbb{T}^d} H(x,Du^\epsilon)\,dx\,dt$ citing Proposition $\text{pehm}$; however, $\text{pehm}$ bounds the $m^\epsilon$-weighted integral $\iint Hm^\epsilon$, whereas the unweighted integral $\iint H \le C + C\iint g_\epsilon(m^\epsilon) \le C$ requires Corollary `c4p1` of [GPM2] combined with Theorem $\text{emsupere}$ (since $\alpha < \frac{2}{d(1+\mu)-2} < \frac{d(1+\mu)}{d(1+\mu)-2}$) |
| `gap:ah-missing-d-gt-2` | `gap` | `2.1` | 288 | `SOURCE_GAP` | `CLOSURE_TEO_SEC12` | Assumption A1 ($\text{ah}$, line 288), Theorem $\text{teo:intro2}$ (line 267), and Theorem $\text{teo:sec12}$ (line 497) omit the dimension hypothesis $d > 2$ that is explicitly required in Lemma $\text{techlemma}$ (line 1306) and Theorem $\text{uReg1}$ Step 4 (line 1207, Sobolev exponent $2^* = \frac{2d}{d-2}$) |
| `gap:cor2sec84-uses-superq-upper` | `gap` | `4.3` | 919 | `SOURCE_GAP` | `CLOSURE_TEO_SEC12` | The 1-line proof of Theorem $\text{cor:cor2sec84}$ (line 919) cites only Lemma $\text{lem:lem1sec84}$ and Assumption A8 ($\text{adph}$), but deducing $\||D_pH(x,Du^\epsilon)|^2\|_{L^\infty} \le C\|Du^\epsilon\|_{L^\infty}^{2(1+\mu)} + C$ from $|D_pH(x,p)|^2 \le C H(x,p)|p|^\mu + C$ also uses the upper bound $H(x,p) \le c_2|p|^{2+\mu} + C_2$ of Assumption A7 ($\text{superq}$) |
| `cite:ll1` | `citation` | `bib` | 214 | `EXTERNAL_PROVE` | `CLOSURE_TEO_INTRO2_ONLY` | Bibliography citation `\cite{ll1}` (lines 214, 239, 271, 533) |
| `cite:ll2` | `citation` | `bib` | 214 | `EXTERNAL_PROVE` | `CLOSURE_TEO_INTRO2_ONLY` | Bibliography citation `\cite{ll2}` (lines 214, 240, 271, 533) |
| `cite:ll3` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{ll3}` (lines 214) |
| `cite:ll4` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{ll4}` (lines 214) |
| `cite:C1` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{C1}` (lines 214) |
| `cite:C2` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{C2}` (lines 214) |
| `cite:lst` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{lst}` (lines 214, 214) |
| `cite:DY` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{DY}` (lines 214) |
| `cite:CDY` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{CDY}` (lines 214) |
| `cite:llg1` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{llg1}` (lines 214) |
| `cite:GueantT` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GueantT}` (lines 214) |
| `cite:GMS` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GMS}` (lines 214) |
| `cite:GMS2` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GMS2}` (lines 214) |
| `cite:GF` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GF}` (lines 214) |
| `cite:Ge` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{Ge}` (lines 214) |
| `cite:NguyenHuang` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{NguyenHuang}` (lines 214) |
| `cite:GPat` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GPat}` (lines 214) |
| `cite:GMit` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GMit}` (lines 214) |
| `cite:GVrt2` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GVrt2}` (lines 214) |
| `cite:GPatVrt` | `citation` | `bib` | 214 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Bibliography citation `\cite{GPatVrt}` (lines 214, 240, 1023) |
| `cite:GVrt` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GVrt}` (lines 214) |
| `cite:Carmona1` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{Carmona1}` (lines 214) |
| `cite:Carmona2` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{Carmona2}` (lines 214) |
| `cite:CLLP` | `citation` | `bib` | 214 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Bibliography citation `\cite{CLLP}` (lines 214, 243, 243, 533) |
| `cite:Cd1` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{Cd1}` (lines 214) |
| `cite:Cd2` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{Cd2}` (lines 214) |
| `cite:Porb` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{Porb}` (lines 214, 242) |
| `cite:porretta` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{porretta}` (lines 214, 242) |
| `cite:llg2` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{llg2}` (lines 214) |
| `cite:cardaliaguet` | `citation` | `bib` | 214 | `EXTERNAL_ADMIT` | `CLOSURE_TEO_INTRO2_ONLY` | Bibliography citation `\cite{cardaliaguet}` (lines 214, 432) |
| `cite:achdou2013finite` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{achdou2013finite}` (lines 214) |
| `cite:GS` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GS}` (lines 214) |
| `cite:LCDF` | `citation` | `bib` | 214 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{LCDF}` (lines 214) |
| `cite:LIMA` | `citation` | `bib` | 214 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Bibliography citation `\cite{LIMA}` (lines 214, 243, 533) |
| `cite:GM` | `citation` | `bib` | 239 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Bibliography citation `\cite{GM}` (lines 239, 1023, 1089) |
| `cite:GIMY` | `citation` | `bib` | 240 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GIMY}` (lines 240) |
| `cite:GPM1` | `citation` | `bib` | 240 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GPM1}` (lines 240) |
| `cite:GPM2` | `citation` | `bib` | 244 | `SIBLING_PAPER` | `CLOSURE_TEO_SEC12` | Bibliography citation `\cite{GPM2}` (lines 244, 371, 510, 522, 526, 534, 930) |
| `cite:GPim1` | `citation` | `bib` | 245 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GPim1}` (lines 245) |
| `cite:GPim2` | `citation` | `bib` | 246 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{GPim2}` (lines 246) |
| `cite:CrAm` | `citation` | `bib` | 253 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{CrAm}` (lines 253) |
| `cite:Bsuper` | `citation` | `bib` | 255 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{Bsuper}` (lines 255, 1023) |
| `cite:CDLP` | `citation` | `bib` | 255 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{CDLP}` (lines 255, 1023) |
| `cite:CarSil` | `citation` | `bib` | 255 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{CarSil}` (lines 255, 1023) |
| `cite:E3` | `citation` | `bib` | 258 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Bibliography citation `\cite{E3}` (lines 258, 475, 1023) |
| `cite:cgbt` | `citation` | `bib` | 260 | `CONTEXT_ONLY` | `CONTEXT_OR_UNUSED` | Bibliography citation `\cite{cgbt}` (lines 260, 341) |
| `cite:PIM` | `citation` | `bib` | 432 | `EXTERNAL_ADMIT` | `CLOSURE_TEO_INTRO2_ONLY` | Bibliography citation `\cite{PIM}` (lines 432) |
| `cite:E2` | `citation` | `bib` | 533 | `EXTERNAL_PROVE` | `CLOSURE_TEO_SEC12` | Bibliography citation `\cite{E2}` (lines 533) |

---

## 7. `SOURCE_GAP` Inventory & Neutral Author-Review Observations

The following items document steps used without proof (`SOURCE_GAP`) and minor mathematical or typographical discrepancies in `super-April2015.tex`, stated neutrally for author review.

### 7.1 `SOURCE_GAP` Nodes

1. **`gap:pram1-pehm-vs-h-integral` (Section 6, lines 1121–1125, `pram1`)**:
   - **Observation**: In the proof of Proposition `pram1`, the term $C\int_\tau^T\int_{\mathbb{T}^d} |D_pH|^2 \rho^\nu\,dx\,dt$ is bounded using $\rho^\nu \le C_\delta + \delta\rho$ and Assumption A8 (`adph`: $|D_pH|^2 \le C H|p|^\mu + C$) by
     $$C + C_\delta \int_\tau^T\int_{\mathbb{T}^d} |Du|^\mu H(x,Du)\,dx\,dt + \delta \int_\tau^T\int_{\mathbb{T}^d} |Du|^\mu H(x,Du)\rho\,dx\,dt.$$
     Line 1121 cites Proposition `pehm` and Corollary `cram12` to conclude that this is bounded by $C + C\|Du\|_{L^\infty}^\mu(1 + \|u\|_{L^\infty})$. While `cram12` bounds the $\rho$-weighted integral $\int_\tau^T\int H\rho \le C + C\|u\|_{L^\infty}$, Proposition `pehm` (`ihm`, line 562) bounds the **$m^\epsilon$-weighted** integral $\int_0^T\int H(x,Du^\epsilon)m^\epsilon\,dx\,dt \le C$, not the unweighted Lebesgue integral $\int_\tau^T\int H(x,Du^\epsilon)\,dx\,dt$.
   - **Resolution**: By Corollary `c4p1` of `[GPM2]` (`cpde_final.tex:877`, obtained by integrating the HJ equation over $[\tau,T]\times\mathbb{T}^d$ and using the lower bound $u^\epsilon \ge -C$),
     $$\int_\tau^T\int_{\mathbb{T}^d} H(x,Du^\epsilon)\,dx\,dt \le C + C\int_\tau^T\int_{\mathbb{T}^d} g_\epsilon(m^\epsilon)\,dx\,dt.$$
     Since $d > 2$ and $\mu \ge 0$, Assumption A10 (`alpha3`) gives $\alpha < \frac{2}{d(1+\mu)-2} < \frac{d(1+\mu)}{d(1+\mu)-2}$, so Theorem `emsupere` (with $r = \max(1, \alpha) < \frac{d(1+\mu)}{d(1+\mu)-2}$) immediately bounds $\int_0^T\int_{\mathbb{T}^d} g_\epsilon(m^\epsilon)\,dx\,dt \le C$. Thus the unweighted integral $\int_\tau^T\int H(x,Du^\epsilon)\,dx\,dt \le C$ holds unconditionally under the paper's assumptions once Corollary `c4p1` of `[GPM2]` and Theorem `emsupere` are cited in place of Proposition `pehm`.

2. **`gap:ah-missing-d-gt-2` (Section 1 & Section 2.1, lines 267, 288, 497, `ah`, `teo:intro2`, `teo:sec12`)**:
   - **Observation**: Unlike `cpde_final.tex` (line 367, where Assumption A1 begins with "We assume $d > 2$"), Assumption A1 (`ah`, line 288), Theorem `teo:intro2` (line 267), and Theorem `teo:sec12` (line 497) in `super-April2015.tex` do not state $d > 2$, whereas Theorem `uReg1` Step 4 (line 1207, using the Sobolev conjugate $2^* = \frac{2d}{d-2}$) and Lemma `techlemma` (line 1306) explicitly require $d > 2$.
   - **Formalization impact**: Include `2 < d` explicitly in the Lean hypotheses of `teo:sec12` and `teo:intro2`.

3. **`gap:cor2sec84-uses-superq-upper` (Section 4.3, line 919, `cor:cor2sec84` and `superq`)**:
   - **Observation**: Assumption A7 (`superq`, line 377) is never referenced via `\ref{superq}` in any proof in `super-April2015.tex` (and line 381 states $c_1$ is "non-negative", i.e. $c_1 \ge 0$). In the proof of Theorem `cor:cor2sec84` (line 919), deducing $\||D_pH(x,Du^\epsilon)|^2\|_{L^\infty} \le C\|Du^\epsilon\|_{L^\infty}^{2(1+\mu)} + C$ from Lemma `lem:lem1sec84` combines Assumption A8 (`adph`: $|D_pH(x,p)|^2 \le C H(x,p)|p|^\mu + C$) with the **upper bound** $H(x,p) \le c_2|p|^{2+\mu} + C_2$ of Assumption A7 (`superq`). The lower bound $c_1|p|^{2+\mu} + C_1 \le H(x,p)$ in `superq` is never used.

4. **`gap:imported-gpm2-elementary` (Section 3, lines 528–591; Section 4.1, line 620; Section 5, line 930)**:
   - **Observation**: Propositions `plb`, `pehm`, and `elsoe1`, the entropy identity (`ent-prod` in `[GPM2]`), and the lower bound $u^\epsilon \ge -C$ (`plest` in `[GPM2]`) are stated without proof, citing `[GPM2]`. All five have complete elementary proofs in `cpde_final.tex:635–1053`.

5. **`gap:lpi1-proof-omitted` (Section 4.2, lines 753–761, `lpi1`)**:
   - **Observation**: Lemma `lpi1` has no `\begin{proof}...\end{proof}` block in `super-April2015.tex`; its 6-line proof is in `cpde_final.tex:1231–1245` (Lemma `lpp1`).

6. **`gap:imported-gpm2-bootstrap` (Section 2.2, lines 505–526)**:
   - **Observation**: The post-Lipschitz regularity and $\epsilon \to 0$ compactness chain from `teo:sec12` to `teo:intro2` is summarized in Section 2.2 and imported wholesale from `[GPM2]` Sections 11–13 (`cpde_final.tex:2048–2662`).

7. **`gap:reg-existence` (Section 2.2, lines 425–434, `eq:smfg`)**:
   - **Observation**: Existence and smoothness of solutions $(u^\epsilon, m^\epsilon)$ with $m^\epsilon > 0$ for the regularized problem `eq:smfg` are cited from standard parabolic theory (`[cardaliaguet, PIM]`).

### 7.2 Minor Typographical Observations (No Effect on Proofs)

- **Unused equation `magic` (Section 2.1, line 406)**: Equation `(10)` (`\label{magic}`) states the critical exponent equality $= 1$ as motivation in Section 2.1 and is never referenced; Section 7 uses the strict inequality `< 1` (`eq:eq1sec12`, line 1317).
- **`techlemma` proof typos (Section 7, lines 1325, 1357, 1366)**:
  - Line 1325 writes "Because $0 < \mu < 1$, we have $1 \le M < 2$" (the statement at line 1306 is $0 \le \mu < 1$, matching $1 \le M < 2$).
  - Line 1357 writes `v(2-M)+2(M-1)` (Latin `v` for `\up` $\upsilon$).
  - Line 1366 writes `Fix \nu>0 such that 0<\up w<2-M` (`\nu` for `\up` $\upsilon$).
- **Commented-out labels (3 occurrences)**: `lpubspq` (line 975), `ubspqrp` (line 979), and `eq:eq9sec8` (line 983) are inside a commented-out subsection `%\subsection{Bounds in $L^\infty L^q$}` and are not referenced anywhere.
