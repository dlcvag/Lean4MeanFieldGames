# Report: `GPV-INVENTORY`

## Summary of Work

Created the full inventory and classification of Diogo A. Gomes, Edgard A. Pimentel, and Vardan Voskanyan, *Regularity Theory for Mean-Field Game Systems* (`literature/books/GomesPimentelVoskanyan2016.pdf`, `113` pages, SHA-256 `fdfa8cb3064de5942af3262db40b466c7c8ed1515c4c8c7acc75b9d6cccbe1e9`) in:

- `paper_registry/inventory/GomesPimentelVoskanyan2016.csv` (`139` rows; columns `label,chapter,book_page,marked_key,name`)
- `paper_registry/inventory/GomesPimentelVoskanyan2016-classified.csv` (`139` rows; columns `label,book_chapter,book_page,marked_key,name,status,where,chapter,used_by,confidence`)

## Inventory Scope & Counts

Every numbered item in the book shares a single sequential counter `C.1 .. C.N` within each Chapter `C`:

- **Chapter 1 (`1.1–1.3`)**: `3` rows (`Theorem 1.1`, `Proposition 1.2`, `Theorem 1.3`)
- **Chapter 2**: `0` rows (worked examples `(2.1)–(2.9)` with no numbered theorem-like environments)
- **Chapter 3 (`3.1–3.24`)**: `24` rows (Hamilton–Jacobi comparison, control bounds, Bernstein, De Giorgi/Stampacchia, and Gagliardo–Nirenberg estimates)
- **Chapter 4 (`4.1–4.27`)**: `27` rows (Transport and Fokker–Planck mass/positivity, entropy dissipation, singular Dirac initial data, iterative $L^p$ gains, relative entropy, and weak uniqueness)
- **Chapter 5 (`5.1–5.14`)**: `14` rows (Nonlinear adjoint method: representation, conserved quantities, $O(\sqrt{\epsilon})$ vanishing viscosity rate, semiconcavity, irregular potentials, and Hopf–Cole $\ln m$ Lipschitz bound)
- **Chapter 6 (`6.1–6.21`)**: `21` rows (MFG maximum principle bounds, first- and second-order Lasry–Lions estimates, Evans–Aronsson problem, Hamiltonian energy conservation, and Porretta cross-estimates)
- **Chapter 7 (`7.1–7.6`)**: `6` rows (Stationary MFG a priori bounds: Bernstein method, 2D congestion, and logarithmic nonlinearity)
- **Chapter 8 (`8.1–8.4`)**: `4` rows (Time-dependent MFG a priori bounds: subquadratic and quadratic Hamiltonians)
- **Chapter 9 (`9.1–9.16`)**: `16` rows (Singular time-dependent MFGs: logarithmic nonlinearity and short-time congestion Moser iteration)
- **Chapter 10 (`10.1–10.4`)**: `4` rows (Non-local MFG existence: first-order and second-order fixed-point arguments)
- **Chapter 11 (`11.1–11.20`)**: `20` rows (Local MFG existence: bootstrapping, regularization, and continuation method in stationary and time-dependent Sobolev spaces, including `Claim 11.5–11.12` and `Definition 11.14`)

### Counts by `status`

| Status | Count |
|---|---:|
| `mathlib` | 1 |
| `partly-mathlib` | 11 |
| `project` | 0 |
| `sibling` | 2 |
| `missing` | 125 |
| **Total** | **139** |

### Counts by Project `chapter` (`book/structure.toml`)

| Part | Project `chapter` | Count |
|---|---|---:|
| **II (`MFG`)** | `TimeDependentExistence` (`33`), `StationaryExistence` (`20`), `Weak` (`7`), `FirstOrder` (`5`), `Uniqueness` (`2`), `Potential` (`1`) | **68** |
| **IB (`PDEBase`)** | `FokkerPlanck` (`29`), `HamiltonJacobi` (`28`), `Control` (`4`), `Parabolic` (`2`) | **63** |
| **IA (`AnalysisBase`)** | `Sobolev` (`2`), `FunctionalAnalysis` (`2`), `Lp` (`1`), `Convex` (`1`), `FixedPoints` (`1`), `TimeSpaces` (`1`) | **8** |
| **Total** | | **139** |

## PDF Text Layer Readability Report

The PDF (`GomesPimentelVoskanyan2016.pdf`) has a digital LaTeX-generated text layer whose PDF page numbers `1..113` match the printed book page numbers (`book_page`). No page was a raster scan, but the text layer exhibits three extraction artifacts that required visual verification of mathematical formulas:

1. **Private Use Area (PUA) Delimiter Glyphs**:
   - `U+ED79` (`\ued79`) appears in place of tall double-bar norm delimiters `\|` (`\left\Vert` / `\right\Vert`) on pages `25, 28, 29, 31, 32, 41, 42, 43, 44, 45, 74, 75, 83, 85, 89, 90, 96, 97, 100` (affecting the extracted text of `Proposition 3.8`, `Proposition 3.12`, `Proposition 3.15`, `Proposition 3.20`, `Proposition 4.12`, `Proposition 4.15`, `Proposition 4.17`, `Proposition 4.20`, `Corollary 4.21`, `Proposition 7.3`, `Proposition 7.4`, `Lemma 9.1`, `Theorem 9.5`, `Proposition 9.14`, `Theorem 9.16`, `Proposition 11.2`, `Theorem 11.4`, and `Theorem 11.13`).
   - `U+F8EB`–`U+F8FB` appear in place of multi-line extensible parenthesis, bracket, and brace pieces (`\left(`, `\left[`, `\left\{`) on pages `28, 64, 72, 73, 75, 86, 92, 93, 97, 98, 100, 101, 102` (affecting `Definition 11.14` and multi-line PDE systems).
2. **Stacked Fractions and Multi-Line Subscripts/Superscripts**:
   - Fractions such as $\frac{d}{2}$ in `Proposition 3.15`, `Remark 3.16`, `Proposition 3.18`, `Remark 4.16`, `Theorem 8.1`, and `Theorem 8.3` extract across line breaks (`d\n2 + 1`).
3. **TeX Ligatures and Combining Accents**:
   - Standard TeX ligatures (`ﬀ`, `ﬁ`, `ﬂ`, `ﬃ`) and standalone accent characters (`˜`, `¯`, `˙`, `¨`, `´`) appear throughout (e.g., `Veriﬁcation Theorem` on page 11 and `Deﬁnition 11.14` on page 101; normalized to ASCII `Verification Theorem` in `name` and `Definition 11.14` in `label`).

## Observations & Surprises

- **Numbered `Claim`s in Chapter 11**: Between `Theorem 11.4` (page 97) and `Theorem 11.13` (page 100), the proof of `Theorem 11.4` numbers eight steps as `Claim 11.5` through `Claim 11.12` (pages 98–99) using the main chapter counter. Including them makes the sequence `11.1–11.20` completely gap-free.
- **Direct Overlap with `GomesPimentelSanchezMorgado2015` and `GomesPimentelSanchezMorgado2016`**: Sections 3.5, 4.3–4.4, 5.1, 5.5–5.7, 6.1–6.5, 8.1–8.2, and 11.1–11.2 are pedagogical model-problem expositions of the exact proof chains in the two registered time-dependent GPS papers (`GomesPimentelSanchezMorgado2015` and `GomesPimentelSanchezMorgado2016`).
