# Friedman (1982) Inventory Report (`FRIEDMAN-INVENTORY`)

## 1. What Was Done

We completed a full page-by-page inventory and formalization-status classification of Avner Friedman, *Foundations of Modern Analysis* (Dover Publications, 1982; 250 printed pages across 129 landscape 2-up PDF pages in `literature/books/foundations/Friedman1982.pdf`), writing:

- `paper_registry/inventory/Friedman1982.csv` (250 rows + header, schema `label,chapter,book_page,marked_key,name`, matching `Brezis2011.csv`).
- `paper_registry/inventory/Friedman1982-classified.csv` (250 rows + header, schema `label,book_chapter,book_page,marked_key,name,status,where,chapter,used_by,confidence`, matching `Brezis2011-classified.csv`).

### Methodology

1. **Full visual inspection:** All 129 PDF pages were rendered at 175 DPI and rotated $90^\circ$ counterclockwise into upright 2-up page spreads (`pdf-004.png` through `pdf-126.png` cover printed pages 1–243, Chapters 1–6; `pdf-127.png`–`pdf-129.png` cover the Bibliography, Index of Symbols, and Subject Index). Every page was inspected visually so that no numbered theorem, lemma, or corollary was missed.
2. **Numbering structure:** Friedman numbers theorems, lemmas, and corollaries consecutively as `X.Y.Z` within each Section `X.Y` (restarting `Z = 1` at the start of each section; there are no "Propositions" in the book). Every section's sequence `X.Y.1, ..., X.Y.k` is contiguous with no gaps. Sections 1.7 (*Metric Spaces*, pp. 15–17) and 3.1 (*Topological and Metric Spaces*, pp. 90–95) consist solely of definitions, examples, and problems, with 0 numbered theorems, lemmas, or corollaries.
3. **Classification against Mathlib, `lean/`, and siblings:** Each of the 250 results was checked against:
   - the pinned Mathlib store (`v4.35.0`);
   - `lean/` on `main` (`AnalysisBase/Lp/`, `AnalysisBase/FunctionalAnalysis/`, `AnalysisBase/Sobolev/`, `AnalysisBase/Monotone/`, `AnalysisBase/Convex/`, `AnalysisBase/BoundedVariation/`, `AnalysisBase/TimeSpaces/`);
   - finished branches awaiting landing in `python3 tools/mfg.py watch` (`work/DOMINATED-SUBSEQUENCE`, `work/LINFTY-WEAKSTAR`, `work/WEAK-CONVERGENCE`, `work/WEAK-CLOSURE`, `work/GR-SIGNED-RIESZ`, `work/BV-B2`, `work/CYLINDER-DENSITY-CALCULUS`, `work/CYLINDER-POINCARE`, `work/CYLINDER-RELLICH`);
   - the read-only sibling repositories (`DeGiorgi`, `NavierStokes`, `lean4-pdl`).

---

## 2. Scan Legibility and Original Print Quirks

After rotating the landscape 2-up pages $90^\circ$ counterclockwise, **all 129 PDF pages are sharp and completely legible**, with no missing pages or unreadable formulas. During the visual pass we recorded the following original print quirks and typos in Dover's 1982 printing:

1. **Misprinted heading `Lemma 8.1.1` on p. 18 (`pdf-013.png`):** The first result of Section 1.8 (*Metric Outer Measures*) is printed in boldface as **`Lemma 8.1.1`**, with digits `1` and `8` transposed. On p. 19 (`pdf-013.png`, line 5 of the proof of Theorem 1.8.2), Friedman refers to it as *"By Lemma 1.8.1"*. In the CSVs we normalize the label to `Lemma 1.8.1` to preserve section ordering and note `(printed as Lemma 8.1.1 in heading)` in `name`.
2. **Shared numbers between Definitions and Theorems/Lemmas:** Friedman generally shares a single `X.Y.Z` counter across Definitions, Theorems, Lemmas, and Corollaries within a section, except in two places where a Definition and the immediately following Lemma/Theorem were assigned the same number:
   - **Section 2.12 (pp. 67–68, `pdf-037.png`–`pdf-038.png`):** `Definition 2.12.1` (p. 67, absolute continuity $\nu \ll \mu$) and `Lemma 2.12.1` (p. 68, $\nu \ll \mu \iff \nu^+,\nu^- \ll \mu \iff |\nu| \ll \mu$) both carry number `2.12.1`.
   - **Section 6.1 (pp. 201–202, `pdf-104.png`–`pdf-105.png`):** `Definition 6.1.1` (p. 201, inner product and pre-Hilbert space) and `Theorem 6.1.1` (p. 202, Cauchy–Schwarz inequality) both carry number `6.1.1`.
3. **Minor print typos:**
   - **`Corollary 3.2.4` (p. 98, `pdf-053.png`):** Prints `1 <= p <= infty, 1 < q < infty` in the hypothesis line immediately above a display containing `1/p` and `1/q` (standard conjugate exponents with $p = \infty$ understood by convention).
   - **`Theorem 4.7.3(iv)` (p. 147, `pdf-077.png`):** In condition (iv) of the algebraic characterization of hypoelliptic polynomials, the subscript under $D^\alpha P(\sigma)/P(\sigma) \to 0$ is slightly smudged and looks like $|\alpha| \ge 0$, whereas the proof on p. 148 uses $|\alpha| \neq 0$ (i.e., $|\alpha| > 0$).
   - **`Corollary 6.2.3` (p. 206, `pdf-107.png`):** Prints *"closed linear substance"* for *"closed linear subspace"*.

---

## 3. Counts by Book Chapter and Project Chapter

### By Book Chapter

| Book chapter | Title | `project` | `mathlib` | `partly-mathlib` | `sibling` | `missing` | Total |
|---|---|---:|---:|---:|---:|---:|---:|
| Friedman 1 | Measure Theory | 0 | 13 | 2 | 0 | 1 | **16** |
| Friedman 2 | Measurable Functions and Integration | 1 | 54 | 5 | 0 | 1 | **61** |
| Friedman 3 | Metric Spaces | 1 | 24 | 2 | 1 | 0 | **28** |
| Friedman 4 | Elements of Functional Analysis in Banach Spaces | 11 | 35 | 10 | 0 | 13 | **69** |
| Friedman 5 | Completely Continuous Operators | 0 | 7 | 6 | 0 | 6 | **19** |
| Friedman 6 | Hilbert Spaces and Spectral Theory | 0 | 26 | 17 | 0 | 14 | **57** |
| **Total** | | **13** | **159** | **42** | **1** | **35** | **250** |

### By Project Chapter (`book/structure.toml`)

| Project chapter | `project` | `mathlib` | `partly-mathlib` | `sibling` | `missing` | Total |
|---|---:|---:|---:|---:|---:|---:|
| `BoundedVariation` | 0 | 1 | 1 | 0 | 1 | **3** |
| `Convex` | 0 | 1 | 0 | 0 | 0 | **1** |
| `Elliptic` | 0 | 0 | 0 | 0 | 11 | **11** |
| `FixedPoints` | 0 | 2 | 0 | 0 | 0 | **2** |
| `FunctionalAnalysis` | 5 | 84 | 31 | 0 | 19 | **139** |
| `GeometricMeasure` | 0 | 4 | 1 | 0 | 0 | **5** |
| `Lp` | 8 | 66 | 6 | 0 | 3 | **83** |
| `Monotone` | 0 | 0 | 1 | 0 | 0 | **1** |
| `Sobolev` | 0 | 0 | 2 | 1 | 1 | **4** |
| `TimeSpaces` | 0 | 1 | 0 | 0 | 0 | **1** |
| **Total** | **13** | **159** | **42** | **1** | **35** | **250** |

### By Confidence

- `checked`: **194** (77.6%)
- `name-only`: **56** (22.4%)

---

## 4. Overview by Chapter and Application Sections

### Chapters 1–3: Measure Theory, Integration, and Metric Spaces (105 results)

- **Chapter 1 (16 results):** Carathéodory's outer-measure theorem (`1.3.1`), sequential covering construction (`1.4.1`), measure completion (`1.5.1`), metric outer measures (`1.8.1`–`1.9.2`), and Hahn–Jordan decomposition for signed measures (`1.10.1`–`1.10.3`) are all in Mathlib (`MeasureTheory.OuterMeasure`, `MeasureTheory.SignedMeasure`). Only Vitali's non-measurable set (`Theorem 1.6.1`) is `missing` (unused by any registered paper).
- **Chapter 2 (61 results):** Measurable functions, Egoroff's theorem (`2.3.2`), convergence in measure and the Riesz subsequence theorem (`2.4.1`–`2.4.3`), Lebesgue integration, bounded/dominated convergence (`2.9.1`), Beppo Levi monotone convergence (`2.10.4`), Fatou's lemma (`2.10.5`), Radon–Nikodým (`2.12.4`), Lebesgue decomposition (`2.13.1`), 1D differentiation of the integral (`2.14.1`–`2.14.4`), and Fubini–Tonelli (`2.15.1`–`2.16.5`) are in Mathlib (`54 mathlib`, `1 project` (`Corollary 2.12.3` via `AnalysisBase.Lp.uniformIntegrable_singleton`), `5 partly-mathlib`). Only Lebesgue's criterion for classical Darboux–Riemann integrability (`Theorem 2.11.1`) is `missing`.
- **Chapter 3 (28 results):** $L^p$ and $\ell^p$ Hölder/Minkowski inequalities and Riesz–Fischer completeness (`3.2.1`–`3.2.5`), metric completion (`3.3.1`), Cantor and Baire category (`3.4.1`–`3.4.2`), metric compactness (`3.5.1`–`3.5.6`), Heine–Cantor, Weierstrass, Tietze, Arzelà–Ascoli (`3.6.1`–`3.6.5`), Stone–Weierstrass (`3.7.1`–`3.7.2`), and Section 3.8 (*A Fixed-Point Theorem and Applications*: Banach contraction `3.8.2`–`3.8.3` and Picard–Lindelöf `3.8.4`) are in Mathlib (`24 mathlib`, `1 project`). The completion Sobolev space $H^{m,p}(\Omega)$ in Section 3.3 (`Lemma 3.3.2`, `Corollary 3.3.3`, `Theorem 3.3.4`) is proved on the torus and cylinder for $m = 1$ in `lean/AnalysisBase/Sobolev/` and partially in `DeGiorgi`, while the general open-domain higher-order $H^{m,p}(\Omega) = W^{m,p}(\Omega)$ equivalence (`Theorem 3.3.4`) is classified `sibling`.

### Chapter 4: Elements of Functional Analysis in Banach Spaces (69 results)

- **Sections 4.1–4.6 & 4.8 (Normed spaces, Banach–Steinhaus, Open Mapping, Closed Graph, Hahn–Banach):** Almost entirely in Mathlib (`banach_steinhaus`, `ContinuousLinearMap.isOpenMap`, `ContinuousLinearEquiv.ofBijective`, `LinearMap.continuous_of_isClosed_graph`, `exists_extension_norm_eq`, `exists_dual_vector`).
- **Section 4.7 (*Applications to Partial Differential Equations*, `4.7.1`–`4.7.4`):** Covers operator closability (`4.7.1`), closability of constant-coefficient differential operators $P(D)$ in $L^p(\Omega)$ (`4.7.2`), algebraic characterization of hypoelliptic polynomials (`4.7.3`), and Hörmander's necessary condition for hypoellipticity via the closed graph theorem (`4.7.4`). All 4 are `missing`; none are needed by the registered MFG papers.
- **Section 4.9 (*Applications to the Dirichlet Problem*, `4.9.1`–`4.9.4`):** Classical harmonic maximum principle, Dirichlet uniqueness/existence, and existence of the 2D Green's function via Hahn–Banach extension from boundary values. All 4 are `missing`; the registered MFG papers use periodic or variational Sobolev formulations rather than 2D classical potential theory.
- **Sections 4.10–4.12 (Reflexivity, Weak Convergence, Tychonoff, Weak-$*$ / Alaoglu):**
  - `Lemma 4.10.4` (isometric invariance of reflexivity), `Theorem 4.10.5` (closed subspace of reflexive space is reflexive), `Theorem 4.10.7` (weakly convergent sequences are bounded, stay in the closed span, and have $\liminf$-subadditive norm), and `Theorem 4.10.8` (Eberlein–Šmulian sequential weak compactness in reflexive spaces) are in `lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean`, `ReflexiveGeneral.lean`, and `work/WEAK-CONVERGENCE` + `work/WEAK-CLOSURE`.
  - Tychonoff (`4.11.6`), Alaoglu (`4.12.2`), and sequential Banach–Alaoglu (`4.12.3`) are in Mathlib (`WeakDual.isCompact_closedBall`, `WeakDual.isSeqCompact_closedBall`, plus `work/LINFTY-WEAKSTAR` for $L^\infty$).
  - `Theorem 4.10.1` ($X^*$ separable $\implies X$ separable) and `Theorem 4.10.6` ($X$ reflexive $\iff X^*$ reflexive) are `missing` and already queued in `FA-SEPARABILITY` and `FA-KAKUTANI`.
- **Section 4.13 (Adjoint Operators, `4.13.1`–`4.13.7`):** Basic properties (`4.13.1`–`4.13.2`, `4.13.7`) are in Mathlib (`ContinuousLinearMap.dualMap`); the annihilator range-closure formula $\overline{R_T} = (N_{T^*})^\perp$ (`4.13.5`) and Banach's closed range theorem (`4.13.6`) are queued in `FA-CLOSED-RANGE`.
- **Section 4.14 ($L^p$ and $C[0,1]$ Riesz Representation, `4.14.1`–`4.14.10`):**
  - `4.14.1`–`4.14.6` ($(L^p)^* \cong L^q$, reflexivity of $L^p$ for $1 < p < \infty$, and $(L^1)^* \cong L^\infty$ on $\sigma$-finite spaces) are all proved in `lean/AnalysisBase/Lp/DualitySigmaFinite.lean`, `DualitySaturation.lean`, and `DualityL1.lean`.
  - `Theorem 4.14.8` ($(C[0,1])^*$ representation) and `Corollary 4.14.10` (normalized $BV$ representation) are covered at the Radon-measure and Stieltjes-representative level by `work/GR-SIGNED-RIESZ` (`signed_riesz_representation`, `signed_riesz_norm`) and `work/BV-B2` (`exists_rightContinuous_rep_and_stieltjesMeasure_eq`).

### Chapter 5: Completely Continuous Operators (19 results)

- **Sections 5.1–5.3 (Compact Operators and Fredholm–Riesz–Schauder Theory):** Mathlib's `Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean` and `Spectral.lean` already contain the operator-norm closure and ideal properties (`5.1.2`–`5.1.3`), finite-dimensional eigenspaces (`5.2.2` primal), closed range of $\lambda I - T$ (`5.2.3` primal), finite ascent (`5.2.5`), surjectivity $\iff$ injectivity (`5.2.6`–`5.2.7`), and non-zero spectral points being eigenvalues (`5.3.2`–`5.3.3` core). The remaining dual/index parts—weak-to-norm continuity (`5.1.1`), Schauder's theorem (`5.1.4`), Fredholm annihilator relations (`5.2.4`), equal defect dimensions $\dim\ker(\lambda I - T) = \dim\ker(\lambda I - T^*)$ (`5.2.9`), and discreteness/countability of the spectrum (`5.3.2`–`5.3.3`)—are queued in `FA-COMPACT-OPERATORS` and `FA-SPECTRAL-COMPACT`.
- **Section 5.4 (*Application to the Dirichlet Problem*, `5.4.1`–`5.4.2`):** Weakly singular integral operators on $C(\bar{G})$ and the double-layer potential method for the Dirichlet problem. Both are `missing` and not used by the registered MFG papers.

### Chapter 6: Hilbert Spaces and Spectral Theory (57 results)

- **Sections 6.1–6.5 (Geometry of Hilbert Spaces, Projections, Riesz, Lax–Milgram, Orthonormal Bases, Self-Adjoint Spectrum):**
  - Inner product geometry (`6.1.1`–`6.1.5`), convex and orthogonal projection (`6.2.1`–`6.2.3`), Hilbert Riesz representation (`6.2.4`–`6.2.5`), real Lax–Milgram (`6.2.7`, `IsCoercive.continuousLinearEquivOfBilin`), star projections (`6.3.1`–`6.3.2`, `6.3.7`), Bessel's inequality, Riesz–Fischer, Parseval, and Hilbert bases (`6.4.1`, `6.4.3`–`6.4.7`), and basic self-adjoint spectral facts (`6.5.1`–`6.5.4`, `6.5.7`) are all in Mathlib.
  - Projection algebra equivalences (`6.3.3`–`6.3.6`, `6.3.8`) and Rayleigh interval endpoint theorems (`6.5.8`–`6.5.9`) are `partly-mathlib`.
- **Sections 6.6–6.8 (Positive Square Root, Resolution of the Identity $E_\lambda$, Continuous Functional Calculus):**
  - Mathlib develops the spectral theory of bounded self-adjoint operators via the $C^*$-algebra continuous functional calculus (`Theorem 6.6.4` via `CFC.sqrt`, `Theorem 6.7.5` via `IsSelfAdjoint.cfc`), rather than Friedman's monotone operator-valued Riemann–Stieltjes spectral families $\{E_\lambda\}$. Consequently, the $E_\lambda$-specific lemmas (`6.7.1`–`6.7.4`, `6.8.1`–`6.8.4`) are classified `missing` (with `cfc` noted in `where`).
- **Section 6.9 (*Eigenvalue Problems for Differential Equations*, `6.9.1`–`6.9.4`):**
  - `Theorem 6.9.1` (Hilbert–Schmidt expansion for symmetric $L^2$ kernels) has its abstract Hilbert-space core (`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`) in Mathlib (`partly-mathlib`), while the 1D Sturm–Liouville boundary-value eigenfunction theorems (`6.9.2`–`6.9.4`) are `missing`.

---

## 5. Ranked List of Results Needed by Registered Papers Not Yet Fully in Mathlib or `lean/`

Because Stage 1 on `main` (together with the finished `work/*` branches in `mfg.py watch`) already formalized $L^p$ duality (`4.14.1`–`4.14.6`), reflexive weak compactness (`4.10.4`–`4.10.5`, `4.10.7`–`4.10.8`), signed Radon Riesz representation (`4.14.8`), and torus/cylinder $W^{1,p}$ density, very few Friedman results needed by the registered MFG papers remain unproved:

1. **`Lemma 3.3.2`, `Corollary 3.3.3`, and `Theorem 3.3.4` (`Sobolev`, `partly-mathlib` / `sibling`) — Equivalence $H^{m,p}(\Omega) = W^{m,p}(\Omega)$ and integration by parts for strong/weak derivatives on domains (`used_by`: all 6 registered papers):**
   - *Status:* Proved for $m = 1$ on $\mathbb{T}^d$ (`AnalysisBase/Sobolev/TorusDensity.lean`) and $[0,T]\times\mathbb{T}^d$ (`work/CYLINDER-DENSITY-CALCULUS`), which suffices for the periodic/cylinder papers (`FerreiraGomesUcer2025`, `GomesUcer2026`, `FerreiraGomesTada2021`, `GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`). Higher-order periodic Sobolev spaces $H^k(\mathbb{T}^d)$ (`PeriodicSobolev.lean`) are needed for iterating regularity in `FerreiraGomesTada2021` and `GomesPimentelSanchezMorgado2015`/`2016`.
2. **`Corollary 4.14.10` (`BoundedVariation`, `partly-mathlib`) — Isometric duality between $(C[0,1])^*$ and normalized functions of bounded variation $NBV[0,1]$ (`used_by`: `GomesUcer2026; GomesRicciardi2026`):**
   - *Status:* The two halves are now proved in pending branches—`work/GR-SIGNED-RIESZ` proves $(C(K))^* \cong \mathcal{M}(K)$ isometrically, and `work/BV-B2` constructs the right-continuous normalized BV representative and its Stieltjes measure on $[a,b]$—leaving only the optional 1D bridge gluing $(C[a,b])^*$ directly to $NBV[a,b]$ if a paper states duality in Stieltjes form rather than Radon-measure form.
3. **`Theorem 6.2.7` (`Monotone`, `partly-mathlib`) — Lax–Milgram theorem (`used_by`: all 6 registered papers):**
   - *Status:* Mathlib already provides the real coercive bilinear version (`IsCoercive.continuousLinearEquivOfBilin`), which covers real elliptic PDEs; the project wrapper in `HILBERT-PROJECTION` packages the clean statement for the book's `Monotone` / `FunctionalAnalysis` chapters.
4. **`Theorem 6.4.2` (`FunctionalAnalysis`, `partly-mathlib`) — Best $L^2$ approximation by finite Fourier partial sums (`used_by`: `FerreiraGomesTada2021`):**
   - *Status:* Immediate from `Submodule.norm_eq_iInf_iff_inner_eq_zero` and `Orthonormal`, useful when projecting onto finite Fourier modes in Galerkin approximations.
5. **Book-completion functional-analysis theorems (`4.10.1`, `4.10.6`, `4.13.5`–`4.13.6`, `5.1.1`, `5.1.4`, `5.2.4`, `5.2.9`, `5.3.2`–`5.3.3`, `6.5.8`–`6.5.9`):**
   - *Status:* Not on the critical path of the first registered MFG papers, and already queued in `FA-SEPARABILITY`, `FA-KAKUTANI`, `FA-CLOSED-RANGE`, `FA-COMPACT-OPERATORS`, and `FA-SPECTRAL-COMPACT` to bring Part I (`FunctionalAnalysis`) to full textbook coverage.
