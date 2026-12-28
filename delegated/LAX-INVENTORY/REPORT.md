# Report: `LAX-INVENTORY`

## What was done

1. **Extracted the full text layer** of Peter D. Lax, *Functional Analysis* (Wiley, 2002; `literature/books/foundations/Lax2002.djvu`) into `/tmp/lax2002/lax.txt` (outside the repository) using `/opt/homebrew/bin/djvutxt`, and rendered sample pages (`p73.png`, `p255.png`, `p435.png`, `p545.png`) via `/opt/homebrew/bin/ddjvu` + `sips` to verify the scan quality and compare against the OCR text layer.
2. **Mapped every page to its printed page number and TOC section.** Because the DjVu scan omits a few blank pages, the offset between DjVu page index and printed page drifts from 16 (Chapter 1) to 13 (Appendix B). Printed page numbers were extracted directly from running headers/footers and verified monotonically across pages 1–572.
3. **Extracted all 474 numbered results** (`Theorem`, `Lemma`, `Proposition`, `Corollary`, including primed and lettered items such as `Theorem 2'`, `Theorem 5''`, `Corollary 11A`, `Corollary 11B`, `Proposition A`/`B`, `Theorem A`–`D`) across Chapters 1–38 and Appendices A–B, with **zero numbering gaps** in any chapter.
4. **Classified all 474 rows** against pinned Mathlib v4.35.0 (`.lake/packages/mathlib`) and the project library (`lean/`), using the same schema, `status`, `confidence`, and `used_by` conventions as `Brezis2011.csv` / `Brezis2011-classified.csv` and `Evans2010.csv` / `Evans2010-classified.csv`, and project chapters from `book/structure.toml`.
5. **Verified every cited path and declaration name** in the `where` column programmatically against `.lake/packages/mathlib` and `lean/` (zero broken paths, zero unverified declaration names).

## Counts

**Totals (474 rows):**
- By status: **72 `project`**, **94 `mathlib`**, **44 `partly-mathlib`**, **264 `missing`**.
- By confidence: **166 `checked`**, **308 `name-only`**.

### By book chapter

| Book chapter | `project` | `mathlib` | `partly-mathlib` | `missing` | Total |
|---|---:|---:|---:|---:|---:|
| 1 | 0 | 7 | 2 | 0 | 9 |
| 2 | 0 | 4 | 1 | 9 | 14 |
| 3 | 0 | 7 | 1 | 1 | 9 |
| 4 | 0 | 1 | 1 | 2 | 4 |
| 5 | 2 | 6 | 1 | 3 | 12 |
| 6 | 6 | 6 | 0 | 0 | 12 |
| 7 | 0 | 0 | 1 | 4 | 5 |
| 8 | 15 | 3 | 1 | 2 | 21 |
| 9 | 0 | 0 | 0 | 6 | 6 |
| 10 | 11 | 1 | 1 | 0 | 13 |
| 11 | 0 | 0 | 0 | 7 | 7 |
| 12 | 2 | 2 | 1 | 0 | 5 |
| 13 | 0 | 5 | 1 | 3 | 9 |
| 14 | 0 | 0 | 0 | 16 | 16 |
| 15 | 6 | 9 | 1 | 0 | 16 |
| 16 | 4 | 1 | 0 | 9 | 14 |
| 17 | 0 | 4 | 1 | 2 | 7 |
| 18 | 0 | 11 | 6 | 0 | 17 |
| 19 | 2 | 4 | 1 | 11 | 18 |
| 20 | 2 | 0 | 1 | 3 | 6 |
| 21 | 7 | 1 | 0 | 4 | 12 |
| 22 | 2 | 0 | 1 | 5 | 8 |
| 23 | 0 | 0 | 0 | 4 | 4 |
| 24 | 0 | 0 | 0 | 12 | 12 |
| 25 | 0 | 0 | 0 | 5 | 5 |
| 26 | 0 | 0 | 0 | 18 | 18 |
| 27 | 1 | 4 | 3 | 12 | 20 |
| 28 | 5 | 0 | 1 | 3 | 9 |
| 29 | 1 | 1 | 1 | 0 | 3 |
| 30 | 0 | 0 | 0 | 18 | 18 |
| 31 | 3 | 3 | 1 | 11 | 18 |
| 32 | 0 | 0 | 0 | 11 | 11 |
| 33 | 0 | 0 | 0 | 11 | 11 |
| 34 | 1 | 0 | 2 | 12 | 15 |
| 35 | 0 | 0 | 2 | 9 | 11 |
| 36 | 0 | 0 | 0 | 13 | 13 |
| 37 | 0 | 0 | 0 | 17 | 17 |
| 38 | 0 | 0 | 0 | 11 | 11 |
| A | 0 | 8 | 4 | 0 | 12 |
| B | 2 | 6 | 8 | 10 | 26 |
| **Total** | **72** | **94** | **44** | **264** | **474** |

### By project chapter

| Project chapter | `project` | `mathlib` | `partly-mathlib` | `missing` | Total |
|---|---:|---:|---:|---:|---:|
| `FunctionalAnalysis` | 58 | 76 | 29 | 178 | 341 |
| `Lp` | 9 | 11 | 6 | 11 | 37 |
| `Convex` | 3 | 7 | 4 | 12 | 26 |
| `TimeSpaces` | 1 | 0 | 2 | 23 | 26 |
| `Elliptic` | 0 | 0 | 1 | 20 | 21 |
| `Hyperbolic` | 0 | 0 | 0 | 12 | 12 |
| `Sobolev` | 0 | 0 | 2 | 4 | 6 |
| `Transport` | 0 | 0 | 0 | 2 | 2 |
| `Parabolic` | 1 | 0 | 0 | 1 | 2 |
| `FokkerPlanck` | 0 | 0 | 0 | 1 | 1 |
| **Total** | **72** | **94** | **44** | **264** | **474** |

## Source readability and OCR issues

The underlying DjVu scan is crisp monochrome typesetting, so no pages were unreadable, but the embedded OCR text layer had recurring artifacts that were caught via chapter-by-chapter numbering gap checks and DjVu control-character stripping:
- `6.3 Lemma 5` (p. 57) was OCR'd as `Lemma S.`
- `16.1 Corollary 1'` (p. 175) was OCR'd as `Corollary 2'` (confirmed as Corollary 1' by the text reference on p. 177).
- `16.2 Lemma 5` (p. 179) was OCR'd as `\x1f\x1dLemmaS.` (with DjVu text-region control characters and no space).
- `21.1 Theorem 4` (p. 235) was OCR'd as `Thel)rem 4.`
- `26.2 Lemma 11` (p. 295) was OCR'd as `Lemma II'.` (confirmed as Lemma 11 by Exercise 2 on p. 296).
- `27.1 Theorem D` (p. 301) was OCR'd as `Theorem O.`
- `30.5 Corollary 11A` and `11B` (p. 344) were OCR'd as `Corollary IIA.` and `Corollary liB.`
- `36.2 Theorem 1'` (p. 463) was OCR'd as `Theorem 1/.`
- Several section headers (e.g., `14.8`, `14.9`, `17.1`, `33.2`, `A.5`, `B.6`) had OCR'd digits and were verified directly against the Table of Contents page numbers.
- Unnumbered named or auxiliary results (`Three Lines Theorem` on p. 178, `Zorn's lemma` in Appendix C on p. 571, and unnumbered `Lemma.`/`Proposition.`/`Corollary.` blocks in Chapters 30, 31, 32, 33, 37, and Appendix A) are excluded from the numbered-result CSVs.

## What is uncertain / what surprised us

- **Strong existing coverage in early chapters and compact/Fredholm theory:** Chapters 1, 3, 5, 6, 8, 10, 12, 13, 15, 18, 21, 28, and Appendix A are already heavily covered by Mathlib v4.35.0 and `lean/AnalysisBase/FunctionalAnalysis/` (including Schauder's theorem, Fredholm alternative, Riesz–Schauder compact spectrum, compact self-adjoint and normal spectral theorems, Hilbert–Schmidt kernel operators, Riesz–Thorin, and Fredholm index stability/composition in Mathlib's `Fredholm/Basic.lean` and `Fredholm/Open.lean`).
- **Mathlib v4.35.0 surprises:** Mathlib already has `GelfandDuality.lean`, `ContinuousFunctionalCalculus/`, `Fredholm/Open.lean`, `MeanErgodic.lean` (discrete-time Hilbert mean ergodic theorem), `Distribution/TemperedDistribution.lean`, `Fourier/LpSpace.lean` (Plancherel `fourierTransformₗᵢ`), and 1D `PoissonSummation.lean`.
- **Convention mismatches remain:** Many `partly-mathlib` entries reflect genuine formulation gaps (e.g., Lax's Daniell-completion route to Riesz–Kakutani in Appendix A vs. Mathlib's `rieszContent`/`rieszMeasure`, complex vs. real scalars in Hilbert/spectral statements, and contraction-only semigroups in `lean/AnalysisBase/TimeSpaces/` vs. general $C_0$ semigroups in Chapter 34).

## Ranked list of missing results needed by the registered papers

Ordered by relevance to the registered MFG papers (`GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`, `Evans2010Adjoint`, `GomesUcer2026`, `FerreiraGomesUcer2025`, `FerreiraGomesTada2021`):

1. **`23.3 Theorem 3` & `23.3 Theorem 4` (pp. 258–259, `Elliptic`) — Strict positivity, compactness, and principal eigenvalue of periodic second-order elliptic operators:** Directly on the torus $\mathbb{T}^d$, matching the periodic elliptic/Fokker–Planck setting of `GPS` and `Evans2010Adjoint`.
2. **`23.1 Theorem 1` & `23.2 Theorem 2` (pp. 253, 256, `FunctionalAnalysis` / `FokkerPlanck`) — Krein–Rutman / Jentzsch theorem and invariant probability density for positive stochastic kernels:** Supplies the abstract positivity/ergodic backbone for invariant measures and principal eigenfunctions in `GPS` and `Evans2010Adjoint`.
3. **`34.2 Theorem 7` (`partly-mathlib`, p. 424, `TimeSpaces`) — Hille–Yosida sufficiency (Yosida approximation generation) + `34.1 Theorem 2` / `34.2 Theorem 6` / `34.4 Lemma 10` (Lumer–Phillips):** `lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean` already has the necessity half for contraction semigroups; adding Yosida generation and Lumer–Phillips completes abstract parabolic evolution for `GPS`.
4. **`22.4 Theorem 6` & `22.3 Theorem 5` (pp. 249–250, `Parabolic` / `Elliptic`) — Compactness of parabolic solution operators $S(T)$ and elliptic inverses on $L^2$:** Needed for fixed-point/Schauder compactness arguments in `GPS` and `FGT`.
5. **`B.3 Theorem 13` (`partly-mathlib`, p. 553, `Lp`) & `B.3 Theorem 8` / `B.3 Theorem 11` (pp. 551–552, `Sobolev`) — Positive distributions as Radon measures, zero-gradient constancy, and continuous distributional derivatives:** Directly supports weak/BV formulations and regularity bridges in `GomesUcer2026` and `FerreiraGomesUcer2025`.
6. **`B.4 Theorem 14` & `B.6 Theorem 25` (pp. 555, 569, `Elliptic`) — Weyl's lemma and constant-coefficient elliptic regularity in tempered distributions:** Useful regularity tools for `GPS`.
7. **`16.3 Theorem 8` (p. 182, `Lp`) — M. Riesz $L^p$ boundedness of the Hilbert transform:** Prototype Calderón–Zygmund singular integral estimate relevant to the subquadratic `GomesPimentelSanchezMorgado2016` maximal-regularity route.
8. **`22.1 Theorem 2` (`partly-mathlib`, p. 246, `Sobolev`) & `7.2 Lemma 3` (p. 67, `Sobolev`) — Rellich compactness and $H_0^1$ boundary traces on bounded smooth domains:** Relevant to `FerreiraGomesTada2021` (cylinder/torus Rellich is already in `lean/AnalysisBase/Sobolev/CylinderRellich.lean`).
