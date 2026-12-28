# `BIBLIOGRAPHY-CHECK` — Task Report

## 1. What Was Done

1. **Checked every `sources` key in `vault/` and every `citekey` in `paper_registry/` against `bibliography/mfgv10_nn.bib` and `bibliography/proposed.bib`:**
   - Audited all 134 `vault/` notes on `work/BIBLIOGRAPHY-CHECK` (as well as all 178 `vault/` notes on `main` and all pending delegated clones) and all 14 `.toml` files in `paper_registry/` (plus `vault/_literature/papers/Evans-Nonlinear-Adjoint-2010.md`).
   - All `sources` keys in `vault/` resolve in `bibliography/mfgv10_nn.bib` (`brezisFunctionalAnalysisSobolev2010`, `Ekeland`, `ferreiraSolvingMeanFieldGames2025`, and on newer branches `evansgariepy2015`, `gomesTimeDependentFirstOrder2024`, `gomesExistenceStructureFirstOrder2026`, plus `E3`).
   - Of the 14 `citekey` values in `paper_registry/*.toml`, 12 resolve in `bibliography/mfgv10_nn.bib` and 2 (`laxFunctionalAnalysis2002`, `convexDualityLectureNotes`) resolve in `bibliography/proposed.bib`.
2. **Checked every entry's metadata against the source files' own title and copyright pages in `literature/`:**
   - Extracted and read the title and copyright pages of all PDFs (`Brezis2011.pdf`, `EkelandTemam1999.pdf` via Apple Vision OCR, `Evans2010.pdf`, `EvansGariepy2015.pdf`, `GomesPimentelVoskanyan2016.pdf`, `Evans2010Adjoint.pdf`, `FGU-monotone_revised.pdf`, `LPDE_A_903574.pdf`, `super-April2015.pdf`, `GomesUcer2026/main.pdf`), the DjVu book (`Lax2002.djvu` via `djvutxt`), and all `.tex` preambles (`convex_duality_lecture.tex`, `FGT_Jan2020.tex`, `FGU-monotone_revised.tex`, `cpde_final.tex`, `super-April2015.tex`, `final_version.tex`, `GomesUcer2026/main.tex`).
   - Updated `laxFunctionalAnalysis2002` in `bibliography/proposed.bib` with verified metadata from `Lax2002.djvu` (`address = {New York}`, `pages = {xix+580}`, `lccn = {2001046547}`).
3. **Wrote `docs/BIBLIOGRAPHY_CHECK.md`:**
   - Documented all key resolutions, metadata disagreements with source title pages, duplicate and multi-edition entries across `mfgv10_nn.bib`, and internal `.tex` citation key mappings.

---

## 2. What Remains Uncertain

1. **Pending human acceptance of `bibliography/proposed.bib` into `bibliography/mfgv10_nn.bib`:**
   - `tools/coherence.py` (`mfg.py check`) checks `vault/` `sources` against `mfgv10_nn.bib` only (`proposed=False`), and `tools/book.py` (`project.bibliography_entry`) skips `proposed.bib`. Consequently, `clarksonUniformlyConvexSpaces1936` cannot be added to `sources:` of `Clarkson-First-Inequality.md` or `Lp-Uniformly-Convex-Two.md`, and `laxFunctionalAnalysis2002` / `convexDualityLectureNotes` are not visible to `book.py` until a person merges `proposed.bib` into `mfgv10_nn.bib`.
2. **Five non-template `vault/` notes with `sources: []`:**
   - `Young-Periodic-L1.md`, `Young-Periodic.md`, `Finite-Family-Uniform-Lp-Tails.md`, `Lyapunov-Inequality.md`, and `Minkowski-Integral-Inequality.md` currently have `sources: []` by design (their `## Fidelity` sections state they formalize standard general facts rather than transcribing a specific source).
3. **Internal `\cite{...}` keys in older `.tex` sources (`FGU-monotone_revised.tex`, `cpde_final.tex`, `super-April2015.tex`):**
   - We did not add legacy short keys (`GPM2`, `GPM3`, `ADFGU`, etc.) from the papers' internal `\cite{...}` commands to `bibliography/proposed.bib`, because those works are already in `mfgv10_nn.bib` under their canonical keys (`gomesTimeDependentMeanFieldGames2015`, `gomesTimedependentMeanfieldGames2016a`, `alharbiRegularityWeakSolutions2025`, etc.) and adding alias keys would create duplicate entries in the bibliography.

---

## 3. Surprising Findings

1. **`Lax2002.djvu` is readable via `djvulibre` (`djvutxt`):**
   - Although `paper_registry/Lax2002.toml` and `bibliography/proposed.bib` noted that `Lax2002.djvu` could not be read yet because no DjVu reader was installed, `/opt/homebrew/bin/djvutxt` (`djvulibre`) is now installed and `Lax2002.djvu` contains a clean embedded text layer (`TXTz` chunks on all 597 pages). This allowed us to verify its title page and copyright page directly.
2. **Broken `\textbraceleft` / `\textbraceright` escapes in two heavily used `mfgv10_nn.bib` titles:**
   - Out of 1,231 entries in `mfgv10_nn.bib`, only three have corrupted BetterBibTeX `\textbraceleft` escapes in their `title` field, and two of those three are core project sources: `brezisFunctionalAnalysisSobolev2010` (`\textbraceleft{{S}}\textbraceright obolev`, with a stray space before `obolev`) and `gomesTimeDependentFirstOrder2024` (`\textbraceleft{{Neumann}}\textbraceright{}`).
3. **Title mismatch between `main.tex` and `main.pdf` in `literature/papers/GomesUcer2026/`:**
   - `main.tex` (1 November 2026) and `mfgv10_nn.bib` (`gomesExistenceStructureFirstOrder2026`) are titled *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings*, whereas `main.pdf` in the same folder (20 April 2026) has a completely different title: *Solving First-Order Local Time-Dependent Mean-Field Games with Monotonicity Methods*. Furthermore, `mfgv10_nn.bib` strips the Turkish diacritics from `Melih Üçer` (`Ucer, Melih`) in `gomesExistenceStructureFirstOrder2026` while preserving them (`{\"U}{\c c}er, Melih`) in `ferreiraSolvingMeanFieldGames2025`.
4. **Duplicate arXiv + published entries for `GomesRicciardi2026` in `mfgv10_nn.bib`:**
   - `gomesTimeDependentFirstOrder2024` (`@article`, line 8367) and `gomes2023parabolic` (`@misc`, line 8103, `eprint = {2310.11444}`) are both in `mfgv10_nn.bib` for the same paper under its published (*ESAIM: COCV* 2026) and arXiv preprint (2023) titles.
