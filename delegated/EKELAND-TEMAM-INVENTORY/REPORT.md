# `EKELAND-TEMAM-INVENTORY` — Inventory and Classification Report

## 1. Summary of Work Completed

We inventoried and classified **Parts One and Two** (Chapters I–VII, **161 numbered results** in total) of Ivar Ekeland and Roger Temam, *Convex Analysis and Variational Problems*, Classics in Applied Mathematics 28, SIAM, 1999 (`literature/books/foundations/EkelandTemam1999.pdf`, SHA-256 `5a7d174fbd0717a7415bd8a8a3c60ed72bd242080b5091a6dea214e4a074c305`):

1. **`paper_registry/inventory/EkelandTemam1999.csv`**:
   - Format matches `paper_registry/inventory/Brezis2011.csv` (`label,chapter,book_page,marked_key,name`).
   - Uses globally unique labels prefixed with the Roman chapter numeral (`Corollary I.1.1`, `Proposition I.4.1`, `Theorem III.4.1`, `Proposition IV.1.1`, etc.), matching Ekeland–Temam's own cross-chapter citation convention (`Theorem III.4.1`, `Proposition IV.1.2`, etc.) and the project's existing notes (`vault/AnalysisBase/Lp/continuous_nemytskii.md`, `docs/CONVEX_DUALITY_PLAN.md`).
2. **`paper_registry/inventory/EkelandTemam1999-classified.csv`**:
   - Format matches `paper_registry/inventory/Brezis2011-classified.csv` (`label,book_chapter,book_page,marked_key,name,status,where,chapter,used_by,confidence`).
   - Every row is classified with `confidence = checked` against:
     1. **Mathlib** (`.lake/packages/mathlib`, pin `v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`),
     2. **Project Lean code on `main`** (`lean/AnalysisBase/Convex/`, `lean/AnalysisBase/FunctionalAnalysis/`, `lean/AnalysisBase/Monotone/`, `lean/AnalysisBase/Lp/`) **and the pending convex and weak-topology branches** (`work/CONVEX-INTERFACES`, `work/CONVEX-CONJUGATE`, `work/CONVEX-SUBGRADIENTS`, `work/CONVEX-BICONJUGATION`, `work/CONVEX-FR`, `work/CONVEX-OPTIMALITY`, `work/CONVEX-CALCULUS`, `work/WEAK-CLOSURE`, `work/WEAK-CONVERGENCE`),
     3. **The sibling repositories** (`stationary MFG`, `LpSpaces`, `DeGiorgi`).

---

## 2. Classification Breakdown

### 2.1 Overall Status Totals (Parts One and Two, 161 Numbered Results)

| Status | Count | Share |
|---|---:|---:|
| `project` (`main` + pending `work/CONVEX-*` / `work/WEAK-CLOSURE`) | 40 | 24.8% |
| `mathlib` | 4 | 2.5% |
| `partly-mathlib` | 9 | 5.6% |
| `sibling` | 3 | 1.9% |
| `missing` | 105 | 65.2% |
| **Total** | **161** | **100.0%** |

In **Part One** alone (Chapters I–III, the core convex analysis, variational inequalities, and Fenchel–Rockafellar duality chapters, **72 numbered results**):
- **39 are `project`** (54.2%), **4 are `mathlib`** (5.6%), **5 are `partly-mathlib`** (6.9%), **3 are `sibling`** (4.2%), and only **21 are `missing`** (29.2%: primarily Section I.6 on Ekeland's variational principle and $\varepsilon$-subdifferentiability, Section III.3 on Lagrangian saddle points, Section III.5 on cone-constrained Slater/Kuhn–Tucker theory, and Section III.6 on non-reflexive bidual extensions).

### 2.2 Breakdown by Book Chapter

| Book Chapter | Title | Total | `project` | `mathlib` | `partly-mathlib` | `sibling` | `missing` |
|---|---|---:|---:|---:|---:|---:|---:|
| **I** | Convex Functions | 36 | 18 | 4 | 3 | 2 | 9 |
| **II** | Minimization of Convex Functions and Variational Inequalities | 11 | 7 | 0 | 2 | 1 | 1 |
| **III** | Duality in Convex Optimization | 25 | 14 | 0 | 0 | 0 | 11 |
| **IV** | Applications of Duality to the Calculus of Variations (I) | 18 | 1 | 0 | 0 | 0 | 17 |
| **V** | Applications of Duality to the Calculus of Variations (II): Minimal Hypersurfaces | 32 | 0 | 0 | 0 | 0 | 32 |
| **VI** | Duality by the Minimax Theorem | 17 | 0 | 0 | 4 | 0 | 13 |
| **VII** | Other Applications of Duality | 22 | 0 | 0 | 0 | 0 | 22 |
| **Total** | | **161** | **40** | **4** | **9** | **3** | **105** |

### 2.3 Breakdown by Project Book Chapter (`book/structure.toml`)

| Project Chapter | Total | `project` | `mathlib` | `partly-mathlib` | `sibling` | `missing` |
|---|---:|---:|---:|---:|---:|---:|
| `Convex` | 85 | 31 | 1 | 9 | 3 | 41 |
| `Elliptic` | 39 | 0 | 0 | 0 | 0 | 39 |
| `Monotone` | 11 | 7 | 0 | 0 | 0 | 4 |
| `Control` | 10 | 0 | 0 | 0 | 0 | 10 |
| `BoundedVariation` | 6 | 0 | 0 | 0 | 0 | 6 |
| `Sobolev` | 5 | 0 | 0 | 0 | 0 | 5 |
| `FunctionalAnalysis` | 4 | 1 | 3 | 0 | 0 | 0 |
| `Lp` | 1 | 1 | 0 | 0 | 0 | 0 |
| **Total** | **161** | **40** | **4** | **9** | **3** | **105** |

---

## 3. Mapping Between Ekeland–Temam and Project Convex / Weak-Topology / Monotone Modules

### 3.1 Cross-Reference of `vault/AnalysisBase/Convex/` and Pending `work/CONVEX-*` Branches to Ekeland–Temam

| Project Declaration | Branch / File | Ekeland–Temam Counterpart |
|---|---|---|
| `convexOn_iff_convex_real_epigraph` | `work/CONVEX-INTERFACES` (`Epigraph.lean`) | `Proposition I.2.1` (p. 9) |
| `lowerSemicontinuous_iff_closed_real_epigraph` | `work/CONVEX-INTERFACES` (`Epigraph.lean`) | `Proposition I.2.3` (p. 10) |
| `continuous_of_dominated_local_upper_bound` | `work/CONVEX-INTERFACES` (`Separation.lean`) | `Lemma I.2.1` (p. 11) |
| `quantitative_strict_separation` | `work/CONVEX-INTERFACES` (`Separation.lean`) | `Corollary I.1.2` (p. 5, point-closed specialization) |
| `closed_convex_eq_support_halfspaces` | `work/CONVEX-INTERFACES` (`Separation.lean`) | `Corollary I.1.4` (p. 5) |
| `zero_mem_subdifferential_iff` | `work/CONVEX-CONJUGATE` (`Subdifferential.lean`) | Unnumbered definition/remark in §I.5.1 (p. 21) and §II.2.2 (p. 37, eq. (2.8)) |
| `subdifferential_monotone` | `work/CONVEX-CONJUGATE` (`Subdifferential.lean`) | `Proposition I.5.5` (p. 25, general subdifferential monotonicity) |
| `fenchel_young` | `work/CONVEX-CONJUGATE` (`Conjugate.lean`) | `Proposition I.5.1` / §I.4.1 eq. (4.3) (pp. 17, 21) |
| `fenchel_equality` | `work/CONVEX-CONJUGATE` (`Conjugate.lean`) | `Proposition I.5.1` (p. 21) |
| `local_lipschitz_of_upper_bound` | `work/CONVEX-SUBGRADIENTS` (`InteriorContinuity.lean`) | `Lemma I.2.1` & `Corollary I.2.4` (pp. 11–12) |
| `interior_locally_lipschitz` | `work/CONVEX-SUBGRADIENTS` (`InteriorContinuity.lean`) | `Corollary I.2.4` & `Corollary I.2.5` (pp. 12–13) |
| `subdifferential_nonempty_of_upper_bound` | `work/CONVEX-SUBGRADIENTS` (`InteriorSubgradient.lean`) | `Proposition I.5.2` (p. 22) |
| `subdifferential_nonempty_interior` | `work/CONVEX-SUBGRADIENTS` (`InteriorSubgradient.lean`) | `Proposition I.5.2` (p. 22) |
| `exists_subgradient_of_continuousAt` | `main` (`lean/AnalysisBase/Convex/Duality.lean`) | `Proposition I.5.2` (p. 22) |
| `subdifferential_eq_singleton_of_hasFDerivAt` | `work/CONVEX-SUBGRADIENTS` (`InteriorSubgradient.lean`) | `Proposition I.5.3` (p. 23, forward direction) |
| `hasFDerivAt_of_continuous_subgradient` | `main` (`lean/AnalysisBase/Convex/Subgradient.lean`) | `Proposition I.5.3` (p. 23, Fréchet converse under continuous subgradient selection) |
| `exists_affine_minorant` | `work/CONVEX-BICONJUGATION` (`Biconjugation.lean`) | `Proposition I.3.1` (p. 14, proof step via strict epigraph separation) |
| `affine_minorant_representation` | `work/CONVEX-BICONJUGATION` (`Biconjugation.lean`) | `Proposition I.3.1` (p. 14) |
| `eq_iSup_affine_minorants` | `main` (`lean/AnalysisBase/Convex/Duality.lean`) | `Proposition I.3.1` (p. 14, continuous convex case) |
| `fenchel_moreau` | `work/CONVEX-BICONJUGATION` (`Biconjugation.lean`) | `Proposition I.4.1` (p. 18) |
| `biconjugate_greatest_minorant` | `work/CONVEX-BICONJUGATION` (`Biconjugation.lean`) | `Proposition I.3.3` & `Proposition I.4.1` (pp. 16, 18) |
| `inverse_subgradient` | `work/CONVEX-BICONJUGATION` (`Biconjugation.lean`) | `Corollary I.5.2` (p. 22) |
| `weak_duality` | `work/CONVEX-FR` (`FenchelRockafellar.lean`) | `Proposition III.1.1` & `Proposition III.1.2` & §III.4 eq. (4.7) (pp. 48, 59) |
| `perturbation_conjugate` | `work/CONVEX-FR` (`FenchelRockafellar.lean`) | `Lemma III.2.2` (p. 50) & §III.4 eq. (4.4) (p. 58) |
| `perturbation_proper_convex_supported` | `work/CONVEX-FR` (`FenchelRockafellar.lean`) | `Lemma III.2.1` (p. 50) & `Proposition III.2.3` (p. 52) |
| `fenchel_rockafellar` | `work/CONVEX-FR` (`FenchelRockafellar.lean`) | `Theorem III.4.1` (p. 59) & `Proposition III.2.3` (p. 52) |
| `continuity_qualification_iff` | `work/CONVEX-FR` (`FenchelRockafellar.lean`) | `Proposition I.2.5` & `Corollary I.2.5` (pp. 12–13) |
| `zero_gap_iff_subgradients` | `work/CONVEX-OPTIMALITY` (`Optimality.lean`) | `Proposition III.2.4` (p. 53) & `Proposition III.4.1` (p. 59) |
| `subgradients_certify_optima` | `work/CONVEX-OPTIMALITY` (`Optimality.lean`) | `Proposition III.2.4` (p. 53) & `Proposition III.4.1` (p. 59) |
| `optima_satisfy_subgradients_of_strong_duality` | `work/CONVEX-OPTIMALITY` (`Optimality.lean`) | `Proposition III.2.4` (p. 53) & `Proposition III.4.1` (p. 59) |
| `primal_minimizer_has_dual_partner` | `work/CONVEX-OPTIMALITY` (`Optimality.lean`) | `Proposition III.2.5` (p. 54) & `Theorem III.4.2` (p. 60) |
| `sum_comp_subdifferential` | `work/CONVEX-OPTIMALITY` (`Calculus.lean`) | `Proposition I.5.6` (p. 26) & `Proposition I.5.7` (p. 27) |
| `conjugate_indicator_eq_support` | `work/CONVEX-CALCULUS` (`Examples.lean`) | Unnumbered Example in §I.4.3 (p. 19, eq. (4.10)) |
| `support_subspace_eq_indicator_annihilator` | `work/CONVEX-CALCULUS` (`Examples.lean`) | Unnumbered Example in §I.4.3 (p. 19) |
| `conjugate_norm` | `work/CONVEX-CALCULUS` (`Examples.lean`) | `Proposition I.4.2` (p. 19, $\phi(t) = t$ specialization) |
| `distance_dual_max` | `work/CONVEX-CALCULUS` (`Examples.lean`) | From `ConvexDualityLecture` Corollary 10.2 (not a numbered result in Ekeland–Temam) |
| `infConvolution_subgradient_at_minimizer`, `infConvolution_subgradient_transport`, `infConvolution_convex` | `main` (`lean/AnalysisBase/Convex/InfimalConvolution.lean`) | Infimal convolution helper lemmas for `FerreiraGomesUcer2025` (Ekeland–Temam §I.3.2 p. 16 defines infimal convolution in Remark 3.2 only) |
| `le_liminf_of_weakly_tendsto_of_convexOn` | `work/WEAK-CLOSURE` (`WeakClosure.lean`) | `Corollary I.2.2` (p. 11) |
| `exists_tendsto_convexHull_tail_of_weakly_tendsto` | `work/WEAK-CLOSURE` (`WeakClosure.lean`) | Unnumbered *Mazur's Lemma* in §I.1.2 (p. 6) |
| `continuous_nemytskii`, `memLp_comp_of_caratheodory` | `main` (`lean/AnalysisBase/Lp/Nemytskii.lean`) | `Proposition IV.1.1` (p. 77) |

### 3.2 Remaining Ekeland–Temam Gaps for `GomesRicciardi2026`

Comparing `paper_registry/analysis/GomesRicciardi2026-graph.md` against the classified inventory:
- All abstract Banach-space Fenchel–Rockafellar duality results from Chapters I and III needed by `GomesRicciardi2026` (`Proposition I.4.1`, `Proposition I.5.1`, `Corollary I.5.2`, `Proposition I.5.6`, `Proposition I.5.7`, `Theorem III.4.1`, `Proposition III.4.1`, `Theorem III.4.2`) are proved on the pending `work/CONVEX-*` branches.
- The main unformalized result in Parts One and Two of Ekeland–Temam required by `GomesRicciardi2026` is **`Proposition IV.1.2`** (book p. 78, PDF p. 93): the convex conjugate of an integral functional $\int_\Omega g(x, u(x))\,dx$ on $L^\alpha(\Omega; \mathbb{R}^l)$ ($1 < \alpha < \infty$) is $\int_\Omega g^*(x, u^*(x))\,dx$ on $L^{\alpha'}(\Omega; \mathbb{R}^l)$ (together with the measurable selection / normal integrand machinery in Part Three, Chapter VIII, §1, pp. 231–243, which Ekeland–Temam uses in Chapter IX, `Proposition IX.2.1`, to prove `Proposition IV.1.2`).

---

## 4. PDF Text Layer and OCR Verification

- **Complete absence of an embedded text layer:** `literature/books/foundations/EkelandTemam1999.pdf` (417 pages) is a pure raster image scan with **zero embedded text characters** on every page (`pypdf` extracts 0 bytes across all 417 pages).
- **OCR method used:** We rendered PDF pages 16–278 at 2.5x resolution via macOS `PDFKit` and ran Apple's `Vision` framework (`VNRecognizeTextRequest` at `.accurate` recognition level with language correction). The OCR recovered the prose and theorem headings of all pages in Parts One, Two, and Chapter VIII cleanly.
- **OCR symbol artifacts encountered and resolved against page images:**
  - Roman numeral `1`/`I` confusion in theorem numbers (`Proposition 1.I`, `Proposition 2.I`, `Lemma 1.I`, `Theorem I1I.4.1`), resolved and cross-checked against sequential numbering `(1..k)` in every section.
  - Script/caligraphic and Greek symbols in inline formulas: $\Gamma_0(V)$ rendered as `o(V)` / `ro(V)` / `To(V)`, $\mathcal{P}$ and $\mathcal{P}^*$ rendered as `9` / `P` / `op*`, $\mathcal{A}$ and $\mathcal{B}$ rendered as `el` / `s` / `9B`, $\Lambda$ rendered as `1`, and $\Omega$ rendered as `S2` / `82` / `52`. Every formula where OCR dropped or mangled a symbol was verified against the surrounding proof and mathematical context.

---

## 5. Uncertainties and Judgment Calls

1. **Pending `work/CONVEX-*` and `work/WEAK-CLOSURE` branches:**
   - Following the task instructions (*"Classify against: 1. Mathlib, 2. `lean/AnalysisBase/Convex/` and the pending convex and weak-topology branches, 3. the sibling repositories"*), results proved on `work/CONVEX-INTERFACES`, `work/CONVEX-CONJUGATE`, `work/CONVEX-SUBGRADIENTS`, `work/CONVEX-BICONJUGATION`, `work/CONVEX-FR`, `work/CONVEX-OPTIMALITY`, `work/CONVEX-CALCULUS`, and `work/WEAK-CLOSURE` are given `status = project`, with the branch explicitly noted in parentheses in the `where` column (e.g., `AnalysisBase.Convex.fenchel_moreau (work/CONVEX-BICONJUGATION)`). Once those branches land on `main`, the branch suffix in `where` becomes historical context.
2. **Locally convex topological vector space (l.c.s.) vs. normed/Banach space generality:**
   - Ekeland–Temam states much of Chapters I and III for a general real locally convex Hausdorff topological vector space $V$ paired with $V^*$ (or a barrelled space in `Corollary I.2.5`), whereas the project's `AnalysisBase/Convex/` and `work/CONVEX-*` modules work on a real `NormedAddCommGroup V` / Banach space `[CompleteSpace V]` with dual `StrongDual ℝ V`, as specified by `docs/CONVEX_DUALITY_PLAN.md` and Section 14 of `plan.md`. Following project conventions, we classify these normed/Banach formalizations as `project`.
3. **Unnumbered named theorems in Parts One and Two:**
   - Ekeland–Temam prints four named theorems without section numbers:
     - **Hahn–Banach Theorem (geometric form)** (Chapter I, §1.2, book p. 5, PDF p. 20) — in Mathlib (`geometric_hahn_banach_open`).
     - **Mazur's Lemma** (Chapter I, §1.2, book p. 6, PDF p. 21) — proved on `work/WEAK-CLOSURE` as `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_tail_of_weakly_tendsto`.
     - **Hahn–Banach Theorem (analytic form)** (Chapter I, §1.3, book p. 7, PDF p. 22) — in Mathlib (`exists_extension_of_le_sublinear`).
     - **Theorem of singular perturbation** (Chapter V, §3.3, book p. 151, PDF p. 166, cited from Temam [3]).
   - Because the inventory schema covers numbered results (`Theorem`, `Proposition`, `Lemma`, `Corollary`), these four unnumbered statements are documented here rather than given synthetic numbers in the CSV.

---

## 6. Surprising Findings

1. **Page offset in `paper_registry/EkelandTemam1999.toml` is off by 2 pages:**
   - `paper_registry/EkelandTemam1999.toml` currently notes: *"Book page = PDF page minus 13, from Chapter IV starting on PDF page 90."*
   - In fact, Chapter IV starts on **printed book page 75** (PDF page 90), because PDF pages 88–89 are the Part Two title leaf (printed book page 73 and its blank verso, page 74). Across the entire book (Parts One, Two, and Three), **printed book page = PDF page minus 15** (`90 - 75 = 15`, `18 - 3 = 15`, `246 - 231 = 15`). All `book_page` entries in `EkelandTemam1999.csv` and `EkelandTemam1999-classified.csv` use the exact printed book page number (`pdf_page - 15`).
2. **Where normal integrands and integral functionals live in Ekeland–Temam:**
   - While Chapter III Section 2 is titled *"Normal problems and stable problems"* (where "normal" means zero duality gap / lower semicontinuity of the perturbation value function $h$ at $0$), **Carathéodory mappings and conjugates of convex integral functionals** are first stated in **Part Two, Chapter IV, Section 1.2** (book pp. 77–79: `Proposition IV.1.1` and `Proposition IV.1.2`), and `Proposition IV.1.2` is stated there without proof as a special case of `Proposition IX.2.1` (Part Three, Chapter IX).
   - **Normal integrands** in the Rockafellar / Berliocchi–Lasry sense (measurable epigraphical multifunctions, Scorza–Dragoni / Lusin characterization, measurable selection, and conjugates of integral functionals on $L^\infty$ and $L^p$) are actually in **Part Three, Chapter VIII, Section 1** (book pp. 231–243, PDF pp. 246–258: `Theorem VIII.1.1`, `Proposition VIII.1.1`, `Lemma VIII.1.1`, `Theorem VIII.1.2`, `Theorem VIII.1.3`, `Theorem VIII.1.4`) and **Chapter IX, Section 2** (`Proposition IX.2.1`). If `GomesRicciardi2026` needs the full proof of `Proposition IV.1.2` from Ekeland–Temam, Chapter VIII §1 and Chapter IX §2 are the sections where Ekeland–Temam proves it.
3. **Internal cross-reference typos in Ekeland–Temam:**
   - On book p. 13 (PDF p. 28), the proof of `Corollary I.2.4` cites *"Lemma 1.1"*, which does not exist in Chapter I; it means **`Lemma I.2.1`** (book p. 11).
   - On book p. 139 (PDF p. 154), the statement before `Proposition V.2.4` cites *"Theorem 1.2"*, which does not exist in Chapter V; it means **`Theorem V.2.1`** (book p. 127).
   - On book p. 184 (PDF p. 199) and book p. 227 (PDF p. 242), the text cites *"Proposition III.5.3"* / *"Proposition 5.3 of Chapter III"*, which does not exist (Chapter III §5 has only `Proposition III.5.1`, `Proposition III.5.2`, `Theorem III.5.1`, and `Theorem III.5.2`).
