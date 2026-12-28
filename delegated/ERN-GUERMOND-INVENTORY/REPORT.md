# Report: `ERN-GUERMOND-INVENTORY`

## What was done

1. **Extracted the full text layer** of Alexandre Ern and Jean-Luc Guermond, *Finite Elements I: Approximation and Interpolation* (Springer, Texts in Applied Mathematics 72, 2021; `literature/books/foundations/ErnGuermond2021.pdf`, 324 PDF pages) into `/tmp/eg2021/eg2021.txt` (outside the repository) using `pdftotext`.
2. **Determined the PDF-to-printed-page offset:** Because Springer omits blank part-divider pages in the PDF, the offset between PDF page number and printed page number shifts across the book: `12` in Chapter 1 (PDF 16 = p. 4), `11` in Chapter 2 (PDF 26 = p. 15), `10` in Chapter 4 (PDF 51 = p. 41), `6` in Chapter 8 (PDF 101 = p. 95), `5` in Chapter 16 (PDF 201 = p. 196), and `1` in Chapter 23 (PDF 301 = p. 300). Printed page numbers were extracted directly from each page's running header/footer and verified monotonically from p. 3 through p. 312.
3. **Extracted all 226 numbered results** (`Theorem`, `Lemma`, `Proposition`, `Corollary`) across Chapters 1–23 and Appendices A–B, with exact section numbers (`X.Y`) and printed pages, and verified strictly ascending numbering within every chapter.
4. **Classified all 226 rows** against pinned Mathlib v4.35.0 (`.lake/packages/mathlib`) and the project library (`lean/`, especially `lean/AnalysisBase/FiniteElements/`, `lean/AnalysisBase/Sobolev/`, `lean/AnalysisBase/Lp/`, and `lean/AnalysisBase/FunctionalAnalysis/`), using the same CSV schema, `status`, `confidence`, and `used_by` conventions as `Brezis2011.csv` / `Brezis2011-classified.csv` and `book/structure.toml`.
5. **Verified every cited path and declaration name** in `where` programmatically against `.lake/packages/mathlib` and `lean/` (zero bad paths, zero unverified declaration names).

## Counts

**Totals (226 rows):**
- By status: **10 `project`**, **20 `mathlib`**, **28 `partly-mathlib`**, **168 `missing`**.
- By confidence: **56 `checked`**, **170 `name-only`**.

### By book chapter

| Book chapter | `project` | `mathlib` | `partly-mathlib` | `missing` | Total |
|---|---:|---:|---:|---:|---:|
| 1 | 7 | 14 | 0 | 0 | 21 |
| 2 | 1 | 1 | 9 | 4 | 15 |
| 3 | 0 | 0 | 2 | 8 | 10 |
| 4 | 0 | 0 | 0 | 2 | 2 |
| 5 | 0 | 0 | 3 | 4 | 7 |
| 6 | 0 | 0 | 0 | 12 | 12 |
| 7 | 1 | 0 | 2 | 4 | 7 |
| 8 | 0 | 0 | 1 | 0 | 1 |
| 9 | 0 | 0 | 0 | 6 | 6 |
| 10 | 0 | 0 | 0 | 3 | 3 |
| 11 | 0 | 0 | 2 | 5 | 7 |
| 12 | 0 | 0 | 0 | 10 | 10 |
| 13 | 0 | 0 | 0 | 6 | 6 |
| 14 | 0 | 0 | 0 | 12 | 12 |
| 15 | 0 | 0 | 0 | 14 | 14 |
| 16 | 0 | 0 | 0 | 11 | 11 |
| 17 | 0 | 0 | 0 | 7 | 7 |
| 18 | 0 | 0 | 3 | 4 | 7 |
| 19 | 0 | 0 | 2 | 6 | 8 |
| 20 | 0 | 0 | 1 | 11 | 12 |
| 21 | 0 | 0 | 0 | 8 | 8 |
| 22 | 0 | 0 | 1 | 12 | 13 |
| 23 | 0 | 0 | 0 | 13 | 13 |
| A | 1 | 4 | 0 | 6 | 11 |
| B | 0 | 1 | 2 | 0 | 3 |
| **Total** | **10** | **20** | **28** | **168** | **226** |

### By project chapter

| Project chapter | `project` | `mathlib` | `partly-mathlib` | `missing` | Total |
|---|---:|---:|---:|---:|---:|
| `FiniteElements` | 1 | 0 | 15 | 147 | 163 |
| `Sobolev` | 0 | 0 | 11 | 14 | 25 |
| `Lp` | 8 | 14 | 0 | 0 | 22 |
| `FunctionalAnalysis` | 1 | 5 | 2 | 6 | 14 |
| `GeometricMeasure` | 0 | 1 | 0 | 0 | 1 |
| `Domains` | 0 | 0 | 0 | 1 | 1 |
| **Total** | **10** | **20** | **28** | **168** | **226** |

## Source readability

`ErnGuermond2021.pdf` is a born-digital Springer PDF; no pages were unreadable. Standard `pdftotext` ligatures (`fi`, `ff`, `fl`) and occasional multi-column/formula line-wrapping quirks around `Theorem 3.18` (p. 33), `Lemma 14.6` (p. 163), and `Lemma 20.5` (p. 246) were caught and verified against the surrounding text.

## What is uncertain / what surprised us

- **`lean/AnalysisBase/FiniteElements/` already covers the core $P_0$/$P_1$ torus infrastructure:** Periodic Kuhn simplicial meshes (`Mesh.lean`, `MeshGeometry.lean`, `MeshSequence.lean`), cell-average $L^p$ projection with uniform $L^p$ stability and strong $L^p$ convergence (`CellAverage.lean`), continuous piecewise-affine $P_1$ spaces in $W^{1,p}(\mathbb{T}^d)$ (`P1Subspace.lean`, `P1Sobolev.lean`), and nodal $P_1$ Lagrange interpolation with $W^{1,p}$ density (`NodalInterpolant.lean`, `InterpolationDensity.lean`) are already on `main`. Because Ern & Guermond state their theorems for general degree $k \ge 1$ and general Lipschitz domains $D \subset \mathbb{R}^d$, most of those matches are classified `partly-mathlib` with the exact scope gap recorded in `where`.
- **Chapter 1 ($L^p$ theory) is 100% covered** (7 `project`, 14 `mathlib`, 0 `missing`).
- **Chapters 14–17 and 23 ($H(\mathrm{div})$, $H(\mathrm{curl})$, Raviart–Thomas, Nédélec, discrete de Rham complexes, commuting quasi-interpolation)** are completely absent from both Mathlib and `lean/`, and are not needed by any currently registered MFG paper.

## Ranked list of missing results needed by the registered papers

Ordered by value to the finite-element convergence work and shared Sobolev prerequisites for `FerreiraGomesUcer2025`, `GomesUcer2026`, `FerreiraGomesTada2021`, and `GomesPimentelSanchezMorgado2015`/`2016`:

1. **`2.3 Theorem 2.35` (`partly-mathlib`, p. 25, `Sobolev`) — Rellich–Kondrachov compact Sobolev embeddings:** Needed directly by the finite-element convergence work (strong $L^q$ convergence below $\bar{\gamma}^*$) on the torus and by `FerreiraGomesTada2021` on cylinders/domains.
2. **`11.3 Lemma 11.9` & `11.4 Theorem 11.13` (`partly-mathlib`, pp. 127, 129, `FiniteElements`) — Bramble–Hilbert / Deny–Lions lemma and local $W^{m,p}$ interpolation error estimates:** Upgrades the existing $C^2$ nodal $P_1$ estimates in `InterpolationDensity.lean` to quantitative $W^{r,p}$ error rates for the finite-element convergence work and future finite-element papers.
3. **`11.1 Lemma 11.1`, `11.1 Proposition 11.6`, & `11.2 Lemma 11.7` (pp. 123–126, `FiniteElements`) — Affine Jacobian bounds, neighbor count, and Sobolev scaling under affine pullback:** Foundational scaling estimates for all shape-regular simplicial mesh arguments in the finite-element convergence work.
4. **`22.3 Theorem 22.6` & `22.3 Corollary 22.9` (`partly-mathlib`, pp. 278–279, `FiniteElements`) — Oswald/quasi-interpolation local approximation and best approximation in $W^{m,p}$:** Gives $W^{1,p}$-stable approximation of nonsmooth Sobolev functions (below the $p > d$ nodal-evaluation threshold) in the finite-element convergence work.
5. **`12.1 Lemma 12.1` & `12.1 Proposition 12.5` (pp. 137–138, `FiniteElements`) — Inverse inequalities and dof-based norm equivalence:** Standard discrete stability tools for finite-element MFG schemes.
6. **`18.2 Theorem 18.8` (`partly-mathlib`, p. 218) & `18.2 Lemma 18.9` (p. 219, `FiniteElements`) — Broken $W^{1,p}$ jump characterization and cell-wise weak gradient restriction:** Cleanly links elementwise integration/differentiation to global $W^{1,p}$ conformity.
7. **`A.4 Lemma A.20` (p. 306, `FunctionalAnalysis`) — Peetre–Tartar lemma:** Short, reusable functional-analysis tool underlying Bramble–Hilbert and Poincaré–Steklov inequalities.
8. **`2.2 Lemma 2.11` (p. 19, `Sobolev`) & `3.3 Lemma 3.30` (p. 35, `Sobolev`) — Zero-gradient constancy on connected open sets and extended Poincaré–Steklov inequality:** Generalizes existing torus/cylinder Poincaré inequalities to arbitrary Lipschitz domains.
