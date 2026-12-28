# Bibliography Check (`BIBLIOGRAPHY-CHECK`)

**Date:** 4 November 2026  
**Scope:** Verification of all `sources` keys in `vault/` notes and all `citekey` fields in `paper_registry/` against `bibliography/mfgv10_nn.bib` (1,231 entries), `bibliography/proposed.bib` (3 entries), and the source files in `literature/`.

---

## 1. Summary of Findings

1. **Key resolution (`vault/` and `paper_registry/`):**
   - Every `sources` key currently used in `vault/` notes (3 distinct keys across 134 notes on `work/BIBLIOGRAPHY-CHECK`, and 6 distinct keys across 178 notes on `main`, plus `citekey: "E3"` in `vault/_literature/papers/Evans-Nonlinear-Adjoint-2010.md`) resolves in `bibliography/mfgv10_nn.bib`.
   - Every `citekey` across the 14 registry files in `paper_registry/*.toml` resolves: **12** are in `bibliography/mfgv10_nn.bib` and **2** (`laxFunctionalAnalysis2002` and `convexDualityLectureNotes`) are in `bibliography/proposed.bib` awaiting human acceptance into `mfgv10_nn.bib`.
   - `bibliography/proposed.bib` also contains `clarksonUniformlyConvexSpaces1936`, referenced in prose by `vault/AnalysisBase/Lp/Clarkson-First-Inequality.md` (since `tools/coherence.py` requires `vault/` `sources` keys to be in `mfgv10_nn.bib` rather than `proposed.bib`).
   - With `djvulibre` (`djvutxt`) now available, we verified the title page and copyright page of `literature/books/foundations/Lax2002.djvu` and updated `laxFunctionalAnalysis2002` in `bibliography/proposed.bib` with its verified metadata (`address = {New York}`, `pages = {xix+580}`, `lccn = {2001046547}`).
2. **Metadata disagreements with source title/copyright pages in `literature/`:**
   - **Corrupted `title` escapes in `mfgv10_nn.bib`:** Two heavily used entries have broken BetterBibTeX brace escapes in their `title` field that typeset literal curly braces in LaTeX:
     - `brezisFunctionalAnalysisSobolev2010` (`mfgv10_nn.bib:2655`): `\textbraceleft{{S}}\textbraceright obolev` (with a stray space before `obolev`).
     - `gomesTimeDependentFirstOrder2024` (`mfgv10_nn.bib:8368`): `\textbraceleft{{Neumann}}\textbraceright{}`.
   - **Title mismatch between `.tex` and `.pdf` in `literature/papers/GomesUcer2026/` (`gomesExistenceStructureFirstOrder2026`):**
     - `main.tex` (1 November 2026) and `mfgv10_nn.bib:8196` have the title *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings*, whereas `main.pdf` in the same folder (20 April 2026) has the title *Solving First-Order Local Time-Dependent Mean-Field Games with Monotonicity Methods*. Also, `mfgv10_nn.bib:8198` strips the Turkish diacritics from `Melih Üçer` (`Ucer, Melih` vs `\"U\c{c}er` in both `main.tex` and `main.pdf`).
   - **Incomplete or differing book/paper metadata in `mfgv10_nn.bib`:** Detailed per-entry comparison in Section 3 below (`Ekeland`, `brezisFunctionalAnalysisSobolev2010`, `evansgariepy2015`, `GPV`, `gomesTimeDependentMeanFieldGames2015`, `E3`, `FeGoTa21`).
3. **Duplicate entries for the same work in `mfgv10_nn.bib`:**
   - **Registered paper duplicate:** `gomesTimeDependentFirstOrder2024` (`@article`, line 8367, *ESAIM: COCV* 32 (2026), 20) and `gomes2023parabolic` (`@misc`, line 8103, `arXiv:2310.11444`) are the published and arXiv preprint entries for the same paper (`GomesRicciardi2026`).
   - **Multi-edition book pairs for registered books:** `evansPartialDifferentialEquations2010` (line 6629, 2nd ed., 2010) vs `E6` (line 6365, 1st ed., 1998); `evansgariepy2015` (line 6620, Revised ed., 2015) vs `evansgariepy` (line 6607, 1st ed., 1992).
   - **Other duplicate pairs across `mfgv10_nn.bib`:** 10 additional preprint/published or duplicate-key pairs across `mfgv10_nn.bib` are listed in Section 4.

---

## 2. Inventory of All Keys Used in `vault/` and `paper_registry/`

| Citekey | Registry File (`slug`) | Location | Vault Notes (`work/BIBLIOGRAPHY-CHECK` / `main`) | Source File in `literature/` | Status vs Source Title Page |
|---|---|---|---:|---|---|
| `brezisFunctionalAnalysisSobolev2010` | `Brezis2011.toml` (`Brezis2011`) | `mfgv10_nn.bib:2654` | 91 / 106 | `books/foundations/Brezis2011.pdf` | **Disagrees:** corrupted `\textbraceleft{{S}}\textbraceright obolev` in `title`; abbreviated `Brezis, H.`; missing print ISBN `978-0-387-70913-0` & DOI |
| `Ekeland` | `EkelandTemam1999.toml` (`EkelandTemam1999`) | `mfgv10_nn.bib:6427` | 48 / 59 | `books/foundations/EkelandTemam1999.pdf` | **Incomplete:** missing `series = {Classics in Applied Mathematics}`, `volume = {28}`, `address = {Philadelphia, PA}`, `isbn = {0-89871-450-8}` |
| `ferreiraSolvingMeanFieldGames2025` | `FerreiraGomesUcer2025.toml` (`FerreiraGomesUcer2025`) | `mfgv10_nn.bib:6971` | 31 / 31 | `papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` & `.pdf` | **Matches** (key has `2025` preprint year; entry has `year = 2026`, *SIAM J. Math. Anal.* 58(4):4311–4343) |
| `gomesExistenceStructureFirstOrder2026` | `GomesUcer2026.toml` (`GomesUcer2026`) | `mfgv10_nn.bib:8196` | 0 / 16 | `papers/GomesUcer2026/main.tex` (& `main.pdf`) | **Disagrees:** `author` strips diacritics (`Ucer, Melih` vs `\"U\c{c}er`); `main.pdf` is an older draft with a different title |
| `gomesTimeDependentFirstOrder2024` | `GomesRicciardi2026.toml` (`GomesRicciardi2026`) | `mfgv10_nn.bib:8367` | 0 / 7 | `papers/GomesRicciardi2026/final_version.tex` | **Disagrees & Duplicate:** corrupted `\textbraceleft{{Neumann}}\textbraceright{}` in `title`; duplicated by `gomes2023parabolic` (`mfgv10_nn.bib:8103`) |
| `evansgariepy2015` | `EvansGariepy2015.toml` (`EvansGariepy2015`) | `mfgv10_nn.bib:6620` | 0 / 2 | `books/foundations/EvansGariepy2015.pdf` | **Minor disagreement:** `, Revised Edition` placed in `title` instead of `edition = {Revised}`; abbreviated author initials; 1st ed. at `evansgariepy` (`mfgv10_nn.bib:6607`) |
| `E3` | `Evans2010Adjoint.toml` (`Evans2010Adjoint`) | `mfgv10_nn.bib:6348` | 1 (`citekey`) | `papers/Evans2010Adjoint/Evans2010Adjoint.pdf` | **Matches** (minor: PDF prints `Lawrence C. Evans` and en-dash `Hamilton–Jacobi PDE`) |
| `evansPartialDifferentialEquations2010` | `Evans2010.toml` (`Evans2010`) | `mfgv10_nn.bib:6629` | 0 / 0 | `books/foundations/Evans2010.pdf` | **Matches** (1st ed. also present as `E6` at `mfgv10_nn.bib:6365`) |
| `FeGoTa21` | `FerreiraGomesTada2021.toml` (`FerreiraGomesTada2021`) | `mfgv10_nn.bib:6858` | 0 / 0 | `papers/FerreiraGomesTada2021/FGT_Jan2020.tex` | **Matches** (minor: `.tex` gives full first names `Rita Ferreira`, `Diogo Gomes`, `Teruo Tada`) |
| `gomesTimeDependentMeanFieldGames2015` | `GomesPimentelSanchezMorgado2015.toml` (`GomesPimentelSanchezMorgado2015`) | `mfgv10_nn.bib:8384` | 0 / 0 | `papers/GomesPimentelSanchezMorgado2015/cpde_final.tex` & `LPDE_A_903574.pdf` | **Minor disagreement:** `mfgv10_nn.bib` has `Pimentel, Edgard A.`, whereas both `.tex` and proof PDF print `Edgard Pimentel` |
| `gomesTimedependentMeanfieldGames2016a` | `GomesPimentelSanchezMorgado2016.toml` (`GomesPimentelSanchezMorgado2016`) | `mfgv10_nn.bib:8401` | 0 / 0 | `papers/GomesPimentelSanchezMorgado2016/super-April2015.tex` & `.pdf` | **Matches** |
| `GPV` | `GomesPimentelVoskanyan2016.toml` (`GomesPimentelVoskanyan2016`) | `mfgv10_nn.bib:8537` | 0 / 0 | `books/GomesPimentelVoskanyan2016.pdf` | **Minor disagreement:** local PDF is the 126-page `amsbook` author manuscript (`Diogo A. Gomes`, `Edgard A. Pimentel`, `Vardan Voskanyan`), while `mfgv10_nn.bib` records the `xiv+156`-page published SpringerBriefs book with initials |
| `laxFunctionalAnalysis2002` | `Lax2002.toml` (`Lax2002`) | `proposed.bib:16` | 0 / 0 | `books/foundations/Lax2002.djvu` | **Verified & updated in `proposed.bib`** against DjVu title/copyright pages (DjVu pp. 1–2) |
| `convexDualityLectureNotes` | `ConvexDualityLecture.toml` (`ConvexDualityLecture`) | `proposed.bib:28` | 0 / 0 | `notes/ConvexDuality/convex_duality_lecture.tex` | **Matches** `.tex` titlepage |
| `clarksonUniformlyConvexSpaces1936` | — (cited in prose of `Clarkson-First-Inequality.md`) | `proposed.bib:4` | 0 / 0 | — (external 1936 paper) | Verified previously against JSTOR |

### 2.1 Notes on `bibliography/proposed.bib` and Tooling

- **`tools/coherence.py` (`mfg.py check`)** calls `project.bibliography_keys(root)` with `proposed=False`, so `vault/` notes cannot list a key from `bibliography/proposed.bib` in their frontmatter `sources:` array until a person merges that entry into `bibliography/mfgv10_nn.bib`.
- **`tools/book.py`** (`project.bibliography_entry`) also ignores `proposed.bib` and runs BibTeX against `\bibliography{mfgv10_nn}` only.
- Once accepted into `bibliography/mfgv10_nn.bib`:
  1. `clarksonUniformlyConvexSpaces1936` can be added to `sources:` in `vault/AnalysisBase/Lp/Clarkson-First-Inequality.md` and `vault/AnalysisBase/Lp/Lp-Uniformly-Convex-Two.md`,
  2. `laxFunctionalAnalysis2002` (`Lax2002.toml`) and `convexDualityLectureNotes` (`ConvexDualityLecture.toml`) will resolve in `project.bibliography_entry`.

### 2.2 Non-Template `vault/` Notes with Empty `sources: []`

Five non-template notes in `vault/` have `sources: []` (stating in their `## Fidelity` sections that they formalize general measure-theoretic or periodic facts without transcribing a single source):
- `vault/AnalysisBase/Domains/Young-Periodic-L1.md`
- `vault/AnalysisBase/Domains/Young-Periodic.md`
- `vault/AnalysisBase/Lp/Finite-Family-Uniform-Lp-Tails.md`
- `vault/AnalysisBase/Lp/Lyapunov-Inequality.md`
- `vault/AnalysisBase/Lp/Minkowski-Integral-Inequality.md`

### 2.3 Dangling `reading_note` Pointers in `paper_registry/`

- `paper_registry/Evans2010Adjoint.toml` sets `reading_note = "Evans-Nonlinear-Adjoint-2010"`, which resolves to `vault/_literature/papers/Evans-Nonlinear-Adjoint-2010.md` (`citekey: "E3"`).
- `paper_registry/FerreiraGomesUcer2025.toml` (`reading_note = "FGU-Monotone-Banach-2025"`, with comment *"The vault's note has the wrong citekey"*) and `paper_registry/GomesPimentelVoskanyan2016.toml` (`reading_note = "GPV-Regularity-SpringerBriefs"`) point to notes from the legacy `MFGKnowledgeBase` vault that have not been migrated into `vault/_literature/` yet.

---

## 3. Metadata Disagreements with Source Title and Copyright Pages in `literature/`

### 3.1 Corrupted `\textbraceleft` / `\textbraceright` Escapes in `mfgv10_nn.bib` `title` Fields

Across all 1,231 entries in `bibliography/mfgv10_nn.bib`, three entries have corrupted BetterBibTeX brace escapes in their `title` field (and 29 additional entries have them in their `abstract` field):

1. **`brezisFunctionalAnalysisSobolev2010` (`mfgv10_nn.bib:2654–2662`):**
   - **Current `title` (line 2655):**
     `title = {Functional Analysis, \textbraceleft{{S}}\textbraceright obolev Spaces and Partial Differential Equations}`
   - **Title page of `literature/books/foundations/Brezis2011.pdf` (PDF p. 4):**
     *Functional Analysis, Sobolev Spaces and Partial Differential Equations* by `Haim Brezis`.
   - **Other differences vs copyright page (PDF p. 5):**
     - `author` is abbreviated as `Brezis, H.` instead of `Brezis, Haim`.
     - Copyright page prints both `ISBN 978-0-387-70913-0` (hardcover) and `e-ISBN 978-0-387-70914-7`, plus `DOI 10.1007/978-0-387-70914-7` (`mfgv10_nn.bib` includes only the e-ISBN and omits the DOI).

2. **`gomesTimeDependentFirstOrder2024` (`mfgv10_nn.bib:8367–8382`):**
   - **Current `title` (line 8368):**
     `title = {Time Dependent First-Order {{Mean Field Games}} with \textbraceleft{{Neumann}}\textbraceright{} Boundary Conditions}`
   - **Title in `literature/papers/GomesRicciardi2026/final_version.tex` (line 213):**
     `\title[Time dependent first-order MFG with Neumann conditions]{Time dependent first-order Mean Field Games with Neumann boundary conditions}`
   - **Abstract difference:** `final_version.tex` (line 239) states *"first-order, time-dependent mean-field games with non-homogeneous Neumann boundary conditions"*, whereas the `abstract` field in `mfgv10_nn.bib` (line 8377) omits *"non-homogeneous"* and contains `\textohm{}` in place of `$\Omega$`.

3. **`bakaryan2023c` (`mfgv10_nn.bib:1493–1501`, not yet in `paper_registry/`):**
   - **Current `title` (line 1494):**
     `title = {\$\${{C}}\textasciicircum\textbraceleft 1,\textbackslash alpha \textbraceright\$\$ Regularity for Stationary Mean-Field Games with Logarithmic Coupling}`

### 3.2 Title and Author Disagreements for `GomesUcer2026` (`gomesExistenceStructureFirstOrder2026`)

- **In `mfgv10_nn.bib` (lines 8196–8211):**
  - `title = {Existence and {{Structure}} for {{First-Order Time-Dependent Mean-Field Games}} with {{Local Couplings}}}`
  - `author = {Gomes, Diogo and Ucer, Melih}`
- **In `literature/papers/GomesUcer2026/`:**
  1. `main.tex` (line 134, dated 1 November 2026) has `\title[First-Order Time-Dependent MFGs with Local Couplings]{Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings}`, matching the title in `mfgv10_nn.bib`, whereas `main.pdf` in the same directory (dated 20 April 2026) has the older title **`SOLVING FIRST-ORDER LOCAL TIME-DEPENDENT MEAN-FIELD GAMES WITH MONOTONICITY METHODS`** on page 1.
  2. Both `main.tex` (line 144, `\author{Melih \"U\c{c}er}`) and `main.pdf` (p. 1, `MELIH ÜÇER`) spell the second author's surname with Turkish diacritics (`Üçer`), whereas `mfgv10_nn.bib:8198` strips them to `Ucer, Melih` (unlike `ferreiraSolvingMeanFieldGames2025` at `mfgv10_nn.bib:6973`, which uses `{\"U}{\c c}er, Melih`).
  3. The `abstract` field at `mfgv10_nn.bib:8207` contains broken math escapes (`\$L\textasciicircum{$\beta\$$}`, `\$\textbackslash\textbraceleft m{$>$}0\textbackslash\textbraceright\$`).

### 3.3 Other Metadata Differences Against `literature/` Title and Copyright Pages

1. **`Ekeland` (`EkelandTemam1999.toml`, `mfgv10_nn.bib:6427–6433` vs `literature/books/foundations/EkelandTemam1999.pdf` pp. 1, 6, 7):**
   - `mfgv10_nn.bib` has only `title`, `author`, `year = 1999`, `publisher = {{Society for Industrial and Applied Mathematics}}`, and `doi = {10.1137/1.9781611971088}`.
   - The cover, title page, and copyright page (PDF pp. 1, 6, 7) additionally give `series = {Classics in Applied Mathematics}`, `volume = {28}`, `address = {Philadelphia, PA}`, `isbn = {0-89871-450-8}`, and `lccn = {99-046956}`. (Note: the cover and title page print `Roger Témam` with an acute accent, matching `T{\'e}mam, Roger` in `mfgv10_nn.bib`, while the Library of Congress CIP block on p. 7 prints `Roger Temam` without an accent.)
2. **`evansgariepy2015` (`EvansGariepy2015.toml`, `mfgv10_nn.bib:6620–6628` vs `literature/books/foundations/EvansGariepy2015.pdf` pp. 7–8):**
   - Title page (PDF p. 7) prints title *Measure Theory and Fine Properties of Functions*, edition *Revised Edition*, and full author names `Lawrence C. Evans` and `Ronald F. Gariepy`; copyright page (PDF p. 8) gives `CRC Press, Taylor & Francis Group, Boca Raton, FL`, `© 2015`, `ISBN-13: 978-1-4822-4239-3 (eBook - PDF)`.
   - `mfgv10_nn.bib:6620` embeds `, Revised Edition` inside `title` instead of `edition = {Revised}`, abbreviates the authors to `Evans, L. C. and Gariepy, R. F.`, and omits `address = {Boca Raton, FL}`.
3. **`GPV` (`GomesPimentelVoskanyan2016.toml`, `mfgv10_nn.bib:8537–8550` vs `literature/books/GomesPimentelVoskanyan2016.pdf` p. 1):**
   - The local PDF in `literature/books/GomesPimentelVoskanyan2016.pdf` is a 126-page `amsbook` author manuscript/preprint with full author names `Diogo A. Gomes`, `Edgard A. Pimentel`, and `Vardan Voskanyan` and no publisher/year on the title page, whereas `mfgv10_nn.bib:8537` records the published `xiv+156`-page SpringerBriefs monograph with abbreviated author initials `Gomes, D. and Pimentel, E. and Voskanyan, V.` and bracketed `publisher = {Springer, [Cham]}`.
4. **`gomesTimeDependentMeanFieldGames2015` (`GomesPimentelSanchezMorgado2015.toml`, `mfgv10_nn.bib:8384–8399` vs `cpde_final.tex` & `LPDE_A_903574.pdf` p. 1):**
   - Both `cpde_final.tex` (line 167) and the publisher proof `LPDE_A_903574.pdf` (p. 1) print the second author as `Edgard Pimentel` (without middle initial `A.`), whereas `mfgv10_nn.bib:8386` has `Pimentel, Edgard A.`.
5. **`E3` (`Evans2010Adjoint.toml`, `mfgv10_nn.bib:6348–6363` vs `Evans2010Adjoint.pdf` p. 1) and `FeGoTa21` (`FerreiraGomesTada2021.toml`, `mfgv10_nn.bib:6858–6872` vs `FGT_Jan2020.tex` lines 121–133):**
   - Source files print full first names (`Lawrence C. Evans`; `Rita Ferreira`, `Diogo Gomes`, `Teruo Tada`), whereas `mfgv10_nn.bib` uses initials (`Evans, L. C.`; `Ferreira, R. and Gomes, D. and Tada, T.`).

---

## 4. Duplicate and Multi-Edition Entries in `bibliography/mfgv10_nn.bib`

### 4.1 Duplicates and Edition Pairs Involving Registered Works

| Registered Work | Primary Citekey (`mfgv10_nn.bib`) | Second Key in `mfgv10_nn.bib` | Relationship |
|---|---|---|---|
| `GomesRicciardi2026` | `gomesTimeDependentFirstOrder2024` (line 8367, `@article`, *ESAIM: COCV* 32 (2026), 20) | `gomes2023parabolic` (line 8103, `@misc`, `arXiv:2310.11444`, 2023) | **Duplicate work:** `gomes2023parabolic` is the 2023 arXiv preprint under its earlier title *Parabolic First-Order Mean Field Games with Neumann Boundary Conditions* |
| `Evans2010` | `evansPartialDifferentialEquations2010` (line 6629, 2nd ed., 2010) | `E6` (line 6365, 1st ed., 1998) | **Different editions** of Evans, *Partial Differential Equations* |
| `EvansGariepy2015` | `evansgariepy2015` (line 6620, Revised ed., 2015) | `evansgariepy` (line 6607, 1st ed., 1992) | **Different editions** of Evans & Gariepy, *Measure Theory and Fine Properties of Functions* |

### 4.2 Other Duplicate Works Across `bibliography/mfgv10_nn.bib`

Scanning all 1,231 entries of `mfgv10_nn.bib` by normalized title, eprint, and author identified the following additional duplicate or preprint/published pairs:

| Key 1 (`mfgv10_nn.bib`) | Key 2 (`mfgv10_nn.bib`) | Work / Relationship |
|---|---|---|
| `FerreiraGomesTada2025` (line 6954, `@misc`, `arXiv:2502.20091`) | (`FGTchapter2026` in `stationary MFG/Source/supbib.bib`) | Ferreira, Gomes, Tada, *An Introduction to Monotonicity Methods in Mean-Field Games* (arXiv preprint vs 2026 Springer book chapter) |
| `YTDJduality2021` (line 16087, `@article`, 2021) | `YTDJpotential2022` (line 16100, `@misc`, 2022) | **Same `eprint = {2109.01791}`:** Yu, Tang, Donnelly, Jaimungal (preprint vs renamed version) |
| `dumitrescuEnergyTransitionScenario2023` (line 6256, `@misc`, 2023) | `EnergyTransitionScenario` (line 6449, `@article`) | **Duplicate work:** Dumitrescu, Leutscher, Tankov, *Energy Transition Under Scenario Uncertainty: A Mean-Field Game of Stopping Model* |
| `alsalehFirstorderMeanfieldGames2024` (line 907, `@article`, 2024) | `salehFirstorderMeanfieldGames2022` (line 14663, `@phdthesis`, 2022) | Al Saleh, *First-Order Mean-Field Games on Networks and Wardrop Equilibrium* (journal paper vs PhD thesis with identical title) |
| `2017arXiv171008991C` (line 157, `@article`, 2017) | `ATM19` (line 1316, `@article`, 2020) | **Preprint vs published:** Alasseur, Tahmi, Matoussi, *An Extended Mean Field Game for Storage in Smart Grids* (`arXiv:1710.08991` vs *J. Optim. Theory Appl.* 184 (2020), 644–670) |
| `allaEfficientPolicyIteration2015` (line 805, `@article`, 2015) | `KAF13` (line 9587, `@article`, 2013) | **Published vs preprint:** Alla, Falcone, Kalise, *An Efficient Policy Iteration Algorithm for Dynamic Programming Equations* (*SIAM J. Sci. Comput.* 37 (2015) vs 2013 preprint) |
| `cartea2014buy` (line 4043, `@article`, 2014) | `citeulike:10076357` (line 4797, `@electronic`, 2011) | **Published vs SSRN preprint:** Cartea, Jaimungal, Ricci, *Buy Low, Sell High: A High Frequency Trading Perspective* (*SIAM J. Financial Math.* 5 (2014) vs 2011 SSRN) |
| `citeulike:13250978` (line 4923, `@electronic`, 2011) | `guilbaud2013optimal` (line 8919, `@article`, 2013) | **Preprint vs published:** Guilbaud, Pham, *Optimal High-Frequency Trading with Limit and Market Orders* (2011 arXiv vs *Quantitative Finance* 13 (2013)) |
| `DiscrOptTrad` (line 6095, `@unpublished`, 2016) | `LM2017` (line 10516, `@article`, 2017) | **Preprint vs published:** Lachapelle, Moynot, *Limit Order Strategic Placement with Adverse Selection Risk and the Role of Latency* (2016 preprint vs *Market Microstructure and Liquidity* 2017) |
| `Djehiche20143481` (line 6106, `@inproceedings`, 2014) | `Djehiche20152640` (line 6120, `@article`, 2015) | **Conference vs journal:** Djehiche, Tembine, Tempone, *A Stochastic Maximum Principle for Risk-Sensitive Mean-Field Type Control* (IEEE CDC 2014 vs *IEEE Trans. Automat. Control* 60 (2015)) |
| `bauschke2011convex` (line 1798, 1st ed., 2011) | `bauschke2017convex` (line 1806, 2nd ed., 2017) | **Different editions:** Bauschke & Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* |
| `Dafermos` (line 5589, 3rd ed., 2010) | `dafermosHyperbolicConservationLaws2016` (line 5605, 4th ed., 2016) | **Different editions:** Dafermos, *Hyperbolic Conservation Laws in Continuum Physics* |
| `FleSon92` (line 7234, 1st ed., 1993) | `Fleming2006` (line 7186, 2nd ed., 2006) | **Different editions:** Fleming & Soner, *Controlled Markov Processes and Viscosity Solutions* |

---

## 5. Internal `\cite{...}` Keys in Registered `.tex` Sources in `literature/`

For completeness, we also checked the `\cite{...}` commands inside the `.tex` files of the registered papers in `literature/papers/`:
- **`GomesRicciardi2026/final_version.tex`** (44 cited keys) and **`GomesUcer2026/main.tex`** (41 cited keys): **100%** of their `\cite{...}` keys resolve in `bibliography/mfgv10_nn.bib` (since `debrunner-flor`, `Bog07`, and `MR2153516` from `GomesUcer2026/supbib.bib` were merged into `mfgv10_nn.bib` in commit `c117469`). Note that the unused file `GomesUcer2026/appendices.tex` cites `Lions1982`, which is not in `mfgv10_nn.bib` or `mfgv8_nn.bib`.
- **`FerreiraGomesUcer2025/FGU-monotone_revised.tex`** (37 cited keys, `\bibliography{mfgv2_nn.bib, supbib.bib}`): 30 keys resolve directly in `mfgv10_nn.bib`, and the remaining 7 keys correspond to works that exist in `mfgv10_nn.bib` under newer BetterBibTeX keys:
  - `GPM2` $\to$ `gomesTimeDependentMeanFieldGames2015` (`mfgv10_nn.bib:8384`)
  - `GPM3` $\to$ `gomesTimedependentMeanfieldGames2016a` (`mfgv10_nn.bib:8401`)
  - `ADFGU` $\to$ `alharbiRegularityWeakSolutions2025` (`mfgv10_nn.bib:785`)
  - `FGTchapter2026` $\to$ `FerreiraGomesTada2025` (`mfgv10_nn.bib:6954`, preprint of the 2026 Springer book chapter in `stationary MFG/Source/supbib.bib`)
  - `MR4175148` $\to$ `gomesSelectionProblemFirstorder2020` (`mfgv10_nn.bib:8349`)
  - `almulla2017two` $\to$ `almullaTwoNumericalApproaches2017` (`mfgv10_nn.bib:866`)
  - `lasryMeanFieldGames2007a` $\to$ `lasryMeanFieldGames2007` (`mfgv10_nn.bib:10059`)
- **`FerreiraGomesTada2021/FGT_Jan2020.tex`** (28 cited keys) and **`ConvexDualityLecture/convex_duality_lecture.tex`** (3 entries) use self-contained `\begin{thebibliography}` `\bibitem` blocks rather than external `.bib` files.
- **`GomesPimentelSanchezMorgado2015/cpde_final.tex`** (51 cited keys) and **`GomesPimentelSanchezMorgado2016/super-April2015.tex`** (48 cited keys) use `\bibliography{mfg}` with older short keys (`GPM2`, `GPM3`, `ll3`, `ll4`, `Cd2`, etc.).
