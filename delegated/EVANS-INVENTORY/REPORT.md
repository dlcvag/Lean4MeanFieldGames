# Evans 2010 Theorem Inventory and Classification Report (`EVANS-INVENTORY`)

## 1. Source Book, Pin, and Scope

- **Source file**: `literature/books/foundations/Evans2010.pdf`
  - **Title**: Lawrence C. Evans, *Partial Differential Equations*, Second Edition, Graduate Studies in Mathematics, Vol. 19, American Mathematical Society (2010).
  - **SHA-256**: `88d510234ece42191db68d3c78dfe3a2b98b247366bfbb09c549403b7a53d652`
  - **Length**: 758 PDF pages (xvii + 749 printed pages, with 9 un-scanned blank verso separator pages between parts/chapters).
- **Mathlib pin**: `v4.35.0` (verified in `.lake/packages/mathlib`).
- **Sibling repositories checked**:
  - `EllipticPDE-0ccb4cf` (`<sibling folders>/EllipticPDE`, commit `0ccb4cf`)
  - `DeGiorgi-4c1b307` (`<sibling folders>/DeGiorgi`, commit `4c1b307`)
- **Total cataloged statements**: **265 rows** across Chapters 2–12 and Appendices B, C, D, E:
  - **237** numbered `Theorem k` statements (`<section> Theorem <k>`).
  - **14** numbered `Lemma k` statements in sections containing more than one lemma (`2.2 Lemma 1`–`2`, `2.4 Lemma 1`–`2`, `3.3 Lemma 1`–`2`, `3.4 Lemma 1`–`2`, `4.3 Lemma 1`–`2`, `8.3 Lemma 1`–`2`, `11.1 Lemma 1`–`2`).
  - **14** sole-in-section named `Lemma` statements (`2.3 Lemma`, `4.5 Lemma`, `5.6 Lemma`, `5.8 Lemma`, `6.2 Lemma`, `6.4 Lemma`, `9.2 Lemma`, `10.1 Lemma`, `10.3 Lemma`, `11.3 Lemma`, `12.2 Lemma`, `B.2 Lemma`, `D.2 Lemma`, `D.5 Lemma`).
- **Omissions by convention**:
  - **Chapter 1** (*Introduction*, printed pp. 1–16) and **Appendix A** (*Notation*, printed pp. 698–705) contain only motivational examples, classifications, and notation tables; neither contains any theorem or lemma headings.
  - Evans (2010) does not use `Proposition` or `Corollary` headings anywhere in the book; all numbered/formal statements are headed `THEOREM` or `LEMMA` (resetting within each section `c.s`).
  - **Appendix B.2** (*Some Elementary Inequalities*, printed pp. 706–709) also lists 11 lettered scalar/vector inequalities `a.` through `k.` (Cauchy's inequality, Cauchy's inequality with $\epsilon$, Young's inequality, Young's inequality with $\epsilon$, Hölder's inequality, Minkowski's inequality, general Hölder's inequality, interpolation inequality for $L^p$-norms, Cauchy–Schwarz inequality, geometric-arithmetic mean inequality, and calculus facts) before `B.2 Lemma (Gronwall's inequality)`. Because those 11 lettered items are elementary bulleted formulas already covered by `Brezis2011` Chapter 4 and Mathlib (`NNReal.young_inequality`, `MeasureTheory.inner_mul_le_norm_mul_norm`, `MeasureTheory.Lp.norm_add_le`, `Real.geom_mean_le_arith_mean`), only the formal `B.2 Lemma` heading is given a row in `Evans2010.csv`.

---

## 2. PDF-to-Printed Page Offsets and OCR Recovery

### 2.1 PDF-to-Printed Page Offset Table

Because 9 blank verso pages between chapters/parts were omitted when the book was scanned, the difference `pdf_page - book_page` shifts from `18` down to `9` across the volume:

| PDF Page Range | Printed Book Page Range | Offset (`pdf_page - book_page`) | Cause of Shift |
|---|---|---|---|
| `19–31` | `1–13` | `18` | Front matter (pp. i–xviii = PDF pp. 1–18) |
| `32` | `15` | `17` | Blank p. 14 un-scanned |
| `33–267` | `17–251` | `16` | Blank p. 16 un-scanned |
| `268–324` | `253–309` | `15` | Blank p. 252 (before Part II / Ch. 5) un-scanned |
| `325–463` | `311–449` | `14` | Blank p. 310 (before Ch. 6) un-scanned |
| `464` | `451` | `13` | Blank p. 450 (before Part III) un-scanned |
| `465–589` | `453–577` | `12` | Blank p. 452 (before Ch. 8) un-scanned |
| `590–618` | `579–607` | `11` | Blank p. 578 (before Ch. 10) un-scanned |
| `619–667` | `609–657` | `10` | Blank p. 608 (before Ch. 11) un-scanned |
| `668–748` | `659–739` | `9` | Blank p. 658 (before Ch. 12) un-scanned |

### 2.2 Pages Missing Embedded OCR Text Layer

Eighteen pages in `Evans2010.pdf` had zero characters in the embedded PDF text layer (`pdftotext` returned an empty page):

- **PDF pages**: `99, 154, 230, 282, 284, 285, 363, 429, 470, 507, 563, 602, 623, 719, 720, 725, 726, 727`
- **Corresponding printed pages**: `83, 138, 214, 267, 269, 270, 349, 415, 458, 495, 551, 591, 613, 710, 711, 716, 717, 718`

All 18 pages were rendered via `pdftoppm` and OCR'd using macOS `Vision` (`VNRecognizeTextRequest`), recovering the following 4 theorem headings that were invisible to `pdftotext`:
1. `6.4 Theorem 3` (*Strong maximum principle*) — printed p. 349 (PDF p. 363).
2. `C.2 Theorem 1` (*Gauss–Green Theorem*) — printed p. 711 (PDF p. 720).
3. `C.6 Theorem 8` (*Inverse Function Theorem*) — printed p. 716 (PDF p. 725).
4. `C.7 Theorem 9` (*Implicit Function Theorem*) — printed p. 718 (PDF p. 727).

The remaining 14 un-OCR'd pages contained proofs, examples, or sub-formulas inside already-headed theorems (e.g., pp. 267/269/270 inside Sections 5.3–5.4, p. 415 inside Section 7.2, pp. 710/717 inside Appendices B.2 and C.6).

### 2.3 OCR Corruptions in Embedded Theorem Titles

The embedded OCR layer of `Evans2010.pdf` frequently substituted Cyrillic lookalikes (`А, В, Е, К, М, Н, О, Р, С, Т, Х, а, е, о, р, с, у, х, і`) for Latin characters and mangled mathematical superscripts/symbols in theorem headings. All headings were normalized and verified against the page images, including:

| Label | Printed Page | Raw Embedded OCR Title | Verified Restored Title |
|---|---|---|---|
| `3.4 Theorem 6` | `152` | `Z^-norm contraction` | `L^1-norm contraction` |
| `5.9 Theorem 1` | `305` | `Characterization of H ̄l` | `Characterization of H^{-1}` |
| `6.3 Theorem 1` | `327` | `Interior Я2-^и1aгйу` | `Interior H^2-regularity` |
| `6.3 Theorem 4` | `334` | `Boundary #2-regularity` | `Boundary H^2-regularity` |
| `6.4 Theorem 2` | `346` | `Weak maximum principle for c > 0` | `Weak maximum principle for c >= 0` |
| `6.4 Theorem 4` | `350` | `Strong maximum principle for c > 0` | `Strong maximum principle for c >= 0` |
| `7.1 Theorem 9` | `390` | `Weak maximum principle for c > 0` | `Weak maximum principle for c >= 0` |
| `7.1 Theorem 12` | `395` | `Strong maximum principle for c > 0` | `Strong maximum principle for c >= 0` |
| `9.6 Theorem 2` | `551` | `Properties of J\,A\` | `Properties of J_lambda, A_lambda` |
| `9.6 Theorem 4` | `555` | `Subdifferential dl is maximal monotone` | `Subdifferential partial I is maximal monotone` |

---

## 3. Classification Summary

### 3.1 Overall Totals by Status and Confidence

| Status | `checked` | `name-only` | Total | Share |
|---|---:|---:|---:|---:|
| `project` | 36 | 0 | **36** | 13.6% |
| `mathlib` | 13 | 0 | **13** | 4.9% |
| `partly-mathlib` | 11 | 0 | **11** | 4.2% |
| `sibling` | 35 | 0 | **35** | 13.2% |
| `missing` | 2 | 168 | **170** | 64.2% |
| **Total** | **97** | **168** | **265** | **100.0%** |

Every non-`missing` row (`project`, `mathlib`, `partly-mathlib`, `sibling`, totaling 95 rows) plus 2 closely inspected `missing` rows (`5.9 Theorem 2`, `8.2 Theorem 3`) was verified at `checked` confidence against the PDF page and the Lean declarations.

### 3.2 Breakdown by Evans (2010) Chapter

| Book Chapter | Topic | `project` | `mathlib` | `partly-mathlib` | `sibling` | `missing` | Total |
|---|---|---:|---:|---:|---:|---:|---:|
| `2` | Four Important Linear PDE | 0 | 0 | 2 | 5 | 31 | **38** |
| `3` | Nonlinear First-Order PDE | 1 | 0 | 1 | 0 | 22 | **24** |
| `4` | Other Ways to Represent Solutions | 0 | 0 | 2 | 0 | 10 | **12** |
| `5` | Sobolev Spaces | 15 | 0 | 2 | 7 | 5 | **29** |
| `6` | Second-Order Elliptic Equations | 3 | 0 | 0 | 15 | 3 | **21** |
| `7` | Linear Evolution Equations | 0 | 0 | 0 | 0 | 31 | **31** |
| `8` | The Calculus of Variations | 3 | 0 | 0 | 5 | 19 | **27** |
| `9` | Nonvariational Techniques | 6 | 1 | 0 | 0 | 16 | **23** |
| `10` | Hamilton–Jacobi Equations | 0 | 0 | 0 | 0 | 8 | **8** |
| `11` | Systems of Conservation Laws | 0 | 0 | 0 | 0 | 11 | **11** |
| `12` | Nonlinear Wave Equations | 1 | 0 | 0 | 0 | 13 | **14** |
| `B` | Inequalities | 1 | 1 | 0 | 0 | 0 | **2** |
| `C` | Calculus | 5 | 2 | 1 | 0 | 1 | **9** |
| `D` | Functional Analysis | 1 | 2 | 2 | 3 | 0 | **8** |
| `E` | Measure Theory | 0 | 7 | 1 | 0 | 0 | **8** |
| **Total** | | **36** | **13** | **11** | **35** | **170** | **265** |

### 3.3 Breakdown by Lean4MFG Project Chapter (`book/structure.toml`)

| Project Chapter | `project` | `mathlib` | `partly-mathlib` | `sibling` | `missing` | Total |
|---|---:|---:|---:|---:|---:|---:|
| `Sobolev` | 16 | 0 | 0 | 7 | 2 | **25** |
| `Elliptic` | 2 | 0 | 1 | 20 | 26 | **49** |
| `Monotone` | 7 | 0 | 0 | 0 | 3 | **10** |
| `Domains` | 3 | 2 | 0 | 0 | 1 | **6** |
| `Convex` | 3 | 1 | 0 | 0 | 0 | **4** |
| `FunctionalAnalysis` | 2 | 2 | 4 | 3 | 8 | **19** |
| `Lp` | 1 | 5 | 0 | 0 | 0 | **6** |
| `GeometricMeasure` | 1 | 1 | 2 | 0 | 0 | **4** |
| `Control` | 1 | 0 | 0 | 5 | 21 | **27** |
| `FixedPoints` | 0 | 1 | 0 | 0 | 3 | **4** |
| `TimeSpaces` | 0 | 1 | 1 | 0 | 3 | **5** |
| `Holder` | 0 | 0 | 1 | 0 | 0 | **1** |
| `HamiltonJacobi` | 0 | 0 | 1 | 0 | 19 | **20** |
| `FokkerPlanck` | 0 | 0 | 0 | 0 | 17 | **17** |
| `Parabolic` | 0 | 0 | 1 | 0 | 67 | **68** |
| **Total** | **36** | **13** | **11** | **35** | **170** | **265** |

---

## 4. Key Coverage Findings and Roadmap Priorities

1. **Chapter 5 (*Sobolev Spaces*) and Appendices B–E are well covered (24/29 in Ch. 5, 26/27 in App. B–E)**:
   - Sections 5.2–5.3 (properties of weak derivatives, local/global approximation by smooth functions, `5.2 Theorem 1`–`2`, `5.3 Theorem 1`–`3`) are already formalized in `lean/PDEBase/Sobolev/Basic.lean` and `Mollification.lean`.
   - Sections 5.4–5.8 (extensions, traces, Gagliardo–Nirenberg–Sobolev, Morrey, Rellich–Kondrachov, Poincaré, and difference quotients) are split between `lean/PDEBase/Sobolev/` challenges (`Extension`, `Trace`, `Embeddings`, `Poincare`, `DifferenceQuotients`) and `EllipticPDE-0ccb4cf` (`EllipticPDE/Sobolev/`).
   - Section 5.9 (*Other spaces of functions*): `5.9 Theorem 1` (*Characterization of $H^{-1}$*), `5.9 Theorem 3` (*Calculus in abstract space* / Bochner time derivative in $L^2(0,T; H^1_0)$), and `5.9 Theorem 4` (*Maximal regularity* in $L^2(0,T; H^2) \cap H^1(0,T; L^2)$) remain `missing` and are critical prerequisites for Chapter 7 parabolic theory and time-dependent MFG systems.
2. **Chapter 6 (*Second-Order Elliptic Equations*) is 86% covered via `lean/` + `EllipticPDE-0ccb4cf` (18/21)**:
   - Sections 6.2–6.3 (Lax–Milgram `6.2 Theorem 1`, energy estimates `6.2 Theorem 2`, Fredholm alternative `6.2 Theorem 3`–`5`, Fredholm adjoint solvability `6.2 Theorem 6`, interior and boundary $H^2$ and $H^m$ regularity `6.3 Theorem 1`–`5`), Section 6.4 (weak maximum principles `6.4 Theorem 1`–`2`), and Section 6.5 (principal eigenvalue `6.5 Theorem 1`–`2`) are present in `lean/PDEBase/Elliptic/` or `EllipticPDE-0ccb4cf`.
   - Only Hopf's Lemma (`6.4 Lemma`) and the strong maximum principles (`6.4 Theorem 3`–`4`) are `missing`.
3. **Chapters 8.2/8.4 and 9.1/9.6 (*Direct Methods, De Giorgi–Nash–Moser, and Monotone Operators*) are well covered**:
   - Coercive variational existence/uniqueness (`8.2 Theorem 2`, `8.2 Theorem 5`) and the Minty–Browder / maximal monotone / Yosida approximation theory (`9.1 Theorem 1`–`2`, `9.6 Theorem 1`–`4`) are represented in `lean/AnalysisBase/Monotone/` and `lean/PDEBase/Elliptic/DirectMethod.lean`.
   - De Giorgi's $L^\infty$ bound and $C^{0,\gamma}$ continuity (`8.4 Theorem 3`) are formalized in `DeGiorgi-4c1b307`.
4. **Primary Gaps for Downstream MFG Papers (`paper_registry/needs.toml`)**:
   - **Chapter 7.1 (*Second-order parabolic equations*)**: All 14 theorems (`7.1 Theorem 1`–`14`: Galerkin existence, uniqueness, parabolic energy and $H^2$ regularity estimates, Harnack's inequality, and parabolic weak/strong maximum principles) are `missing`. These are the single largest foundational PDE dependency for time-dependent Hamilton–Jacobi–Bellman and Fokker–Planck equations (`Achdou2012`, `Gomes2014`, `Lasry2007`, `Cardaliaguet2019`).
   - **Chapters 3.3 and 10 (*Hopf–Lax Formula and Viscosity Solutions of Hamilton–Jacobi Equations*)**: Only the Legendre transform involution (`3.3 Theorem 1`–`2`) is covered via `lean/AnalysisBase/Convex/FenchelMoreau.lean`; the Hopf–Lax variational formula (`3.3 Lemma 1`–`2`, `3.3 Theorem 3`–`6`), semiconcavity (`3.3 Theorem 7`), and the full viscosity solution comparison/existence/Hopf–Lax equivalence (`10.1 Theorem 1`–`2`, `10.2 Theorem 1`–`2`, `10.3 Theorem 1`–`4`) are `missing`.
   - **Chapter 9.2 (*Schauder Fixed-Point and Leray–Schauder Degree*)**: Brouwer's fixed-point theorem (`8.1 Theorem 2`), Schauder's and Schaefer's fixed-point theorems (`9.2 Theorem 3`–`4`), and quasilinear elliptic existence (`9.2 Theorem 1`–`2`) are `missing` and directly needed by MFG Nash equilibrium existence proofs.
