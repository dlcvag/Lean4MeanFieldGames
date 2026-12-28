# Task Report: `ELLIPTIC-PLAN`

## Summary of Work Done

1. **Paper and Target Audit**:
   - Surveyed `paper_registry/ROADMAP.md`, `paper_registry/analysis/`, `plan.md` Section 14 (`exists_stationary_mfg_solution`), and the LaTeX sources of `FerreiraGomesTada2021` (`FGT_Jan2020.tex`), `GomesUcer2026` (`WeakStrongUniqueness/paper/main.tex`), `FerreiraGomesUcer2025` (`FGU-monotone_revised.tex`), `GomesPimentelSanchezMorgado2015` (`cpde_final.tex`), and `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`) to identify every linear second-order elliptic PDE requirement on $\mathbb{T}^d$, citing exact line numbers and labels in `docs/ELLIPTIC_PLAN.md` Section 1.
2. **Inventory of Mathlib, `lean/`, Sibling Repositories, Brezis, and Evans**:
   - Confirmed exact declarations in Mathlib (`IsCoercive`, `IsCoercive.continuousLinearEquivOfBilin`, `InnerProductSpace.toDual`, `IsCompactOperator.hasEigenvalue_or_mem_resolventSet`, `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`), this repository's `lean/` (`AnalysisBase.Domains.TorusModel`, `TorusWeakDerivative`, `TorusSmoothing`, `AnalysisBase.Sobolev.Torus`, `TorusDensity`, `TorusLattice`, `TorusPoincare`, `AnalysisBase.Monotone.Stampacchia`, `VariationalInequality`), and the read-only sibling repositories (`DeGiorgi/` and `WeakStrongUniqueness/`).
   - Mapped all 25 rows of `paper_registry/inventory/Brezis2011-classified.csv` with `chapter = Elliptic` and all sections/theorems of Evans (*Partial Differential Equations*, 2nd ed., Chapter 6, §§6.1–6.5) to their torus counterparts in `PDEBase.Elliptic`.
3. **Compiled Candidate Lean 4 Statements for Group 1 (`ELLIPTIC-WEAK-EXISTENCE`)**:
   - Wrote and compiled `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/EllipticPlanCandidate.lean` (outside the repository) with `sorry` bodies against the pinned Mathlib (`v4.35.0`) and `AnalysisBase.Sobolev.TorusPoincare` using `lake env lean`, achieving exit code 0 with zero errors.
   - Designed Group 1 (`classical_isWeakSolution_helmholtz`, `existsUnique_weakSolution_helmholtz`, `weakSolution_helmholtz_iff_isMinOn_energy`, `existsUnique_weakSolution_divForm`, `weakSolution_divForm_energy_le`, `existsUnique_weakSolution_zeroMean_divForm`) to require **zero new public definitions**, expressing all weak equations directly via Bochner integrals on `torusMeasure d` and the existing `W1p d 2` interface (`value`, `gradient`, `ofSmooth`, `mean`).
4. **Ordered Deliverable Groups**:
   - Structured the chapter into six small deliverable groups (3 to 6 theorems each) in `PDEBase/Elliptic`:
     1. `ELLIPTIC-WEAK-EXISTENCE` (6 theorems)
     2. `ELLIPTIC-DRIFT-GARDING` (4 theorems)
     3. `ELLIPTIC-WEAK-MAX-PRINCIPLE` (5 theorems)
     4. `ELLIPTIC-H2-REGULARITY` (5 theorems)
     5. `ELLIPTIC-FREDHOLM` (4 theorems)
     6. `ELLIPTIC-SPECTRAL` (3 theorems)

## What Is Proved

- This is a planning task (`Plan only: no Lean proofs`); no library Lean files were modified. All six candidate theorem statements in Group 1 were verified to elaborate and typecheck with `sorry` against `AnalysisBase.Sobolev.TorusPoincare` and the pinned Mathlib.

## Uncertainties and Findings

1. **Missing OCR text layer on PDF page 363 (printed page 349) of `Evans2010.pdf`**:
   - PDF page 363 of `literature/books/foundations/Evans2010.pdf` (printed page 349, containing the end of the proof of Hopf's Lemma and the heading of Theorem 3 Strong Maximum Principle in §6.4.2) has an empty OCR text layer (`pdftotext` returns 0 bytes), so text searches skip Theorem 3 of §6.4.2 unless the page image is inspected.
2. **Norm vs. Inner Product on `W1p d 2`**:
   - Because `W1p d 2` is a closed submodule of `Lp ℝ 2 (torusMeasure d) × (Fin d → Lp ℝ 2 (torusMeasure d))`, its inherited norm is the `sup` product norm rather than an inner-product norm. However, `AnalysisBase.Monotone.existsUnique_strong_vi_of_stronglyMonotone` (`lean/AnalysisBase/Monotone/VariationalInequality.lean:495`) applies directly to any reflexive Banach space (`Torus.reflexive`), or one can transfer across the continuous linear equivalence to the `WithLp 2` graph to apply Mathlib's `IsCoercive.continuousLinearEquivOfBilin`.
3. **Drift in the Weak Maximum Principle (Brezis Proposition 9.29)**:
   - Brezis Proposition 9.29 states the weak maximum principle on $H^1$ with general bounded drift $a_i \in L^\infty$, but only proves the drift-free case $a_i \equiv 0$ (referring to Gilbarg–Trudinger Theorem 8.1 for general drift). Our plan separates the Stampacchia truncation maximum principle on $W^{1,2}(\mathbb{T}^d)$ (for $b = 0$ or $\operatorname{div} b \le 0$) from the classical maximum principle on `SmoothPeriodic d` (for arbitrary continuous drift).
