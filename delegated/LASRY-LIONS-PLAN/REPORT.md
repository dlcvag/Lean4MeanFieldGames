# Report: `LASRY-LIONS-PLAN`

## What Was Done

1. **Surveyed all project papers, `plan.md` §14, and Evans (2010) Chapter 10:**
   - Checked `plan.md` §14 ("Representative MFG Target", lines 1000–1012) for the anchor stationary
     second-order uniqueness statement on $\mathbb{T}^d$ and its separation between density uniqueness
     ($m_1 = m_2$) and $(u, \lambda)$ uniqueness modulo additive constants.
   - Inspected the project's paper analyses (`paper_registry/analysis/`) and `.tex` sources in
     `literature/papers/` (`GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`,
     `FerreiraGomesTada2021`, `FerreiraGomesUcer2025`, `GomesUcer2026`,
     and `GomesRicciardi2026`), recording exact `.tex` line numbers and equation/theorem labels for
     each paper's MFG system, monotonicity assumptions, and uniqueness arguments.
   - Inspected Evans, *Partial Differential Equations* (2nd ed., 2010, citekey
     `evansPartialDifferentialEquations2010`), Chapter 10 ("Hamilton–Jacobi Equations", printed
     pp. 579–606, PDF pp. 590–617), citing §10.1.1, §10.1.2 (Theorem 1), §10.2 (Lemma on p. 586 and
     Theorem 1 on p. 587), §10.3.3 (Theorem 2 on p. 596 and Remark (ii)–(iii) on p. 597), and §10.4
     (Problems 4, 10, 11).
2. **Audited existing declarations in Mathlib, `lean/`, and the read-only siblings:**
   - Recorded the exact declaration names in Mathlib, `AnalysisBase.Domains.TorusModel`,
     `AnalysisBase.Domains.TorusWeakDerivative`, `AnalysisBase.Sobolev.Cylinder`,
     `AnalysisBase.Sobolev.CylinderGreen`, `PDEBase.Elliptic.WeakMaximumPrinciple`,
     `Papers.FerreiraGomesUcer2025.Spec`, `StationaryMFG`, and `WeakStrongMFG`.
3. **Wrote and compiled exact Lean 4 statements in a scratch file outside the repository:**
   - Created `~/.gemini/antigravity/brain/723ec7f0-6fc1-4aa4-a4ea-e9e9b8f0b8eb/scratch/LasryLionsScratch.lean`
     and compiled it with `lake env lean` (exit code `0`, only `declaration uses 'sorry'` warnings).
4. **Wrote `docs/LASRY_LIONS_PLAN.md`:**
   - Organized the formalization into five deliverable groups of 4–5 results each across
     `PDEBase/HamiltonJacobi`, `MFG/Systems`, and `MFG/Uniqueness`, smallest useful first, and
     documented subtle points and potential vacuity traps neutrally for the owner.

## Statements Compiled with `sorry` in the Scratch File

All of the following declarations compiled cleanly (`exit code 0`) against the pinned Mathlib and
`AnalysisBase` in `~/.gemini/antigravity/brain/723ec7f0-6fc1-4aa4-a4ea-e9e9b8f0b8eb/scratch/LasryLionsScratch.lean`:

- **Candidate helper definitions (flagged for owner approval):**
  - `spatialGrad`
  - `spatialLaplacian`
  - `IsLasryLionsMonotone`
- **Group 1 (`MFG/Uniqueness` and `AnalysisBase/Domains`):**
  - `lasryLions_antitone_in_m`
  - `lasryLions_dpH_monotone_in_p`
  - `bregman_lasryLions_identity`
  - `bregman_lasryLions_nonneg`
  - `periodic_cell_laplacian_ibp_c2`
- **Group 2 (`MFG/Uniqueness` — Stationary Lasry–Lions Pairing & Representative Target):**
  - `stationary_lasryLions_pairing`
  - `stationary_mfg_unique_density` (exact Representative MFG Target of `plan.md` §14, lines 1000–1012)
- **Group 3 (`PDEBase/HamiltonJacobi` — Stationary Classical HJB Comparison & Ergodic Constant):**
  - `stationary_discounted_hjb_comparison`
  - `stationary_ergodic_hjb_unique_lambda`
- **Group 4 (`PDEBase/HamiltonJacobi` — Time-Dependent Classical HJB Comparison on the Cylinder):**
  - `cylinder_firstOrder_hjb_comparison`
  - `cylinder_firstOrder_hjb_unique`
- **Group 5 (`MFG/Uniqueness` — Time-Dependent Lasry–Lions Pairing on the Cylinder):**
  - `cylinder_firstOrder_lasryLions_pairing`

## What We Are Unsure Of

1. **Placement of `spatialGrad` and `spatialLaplacian`:**
   - Whether the owner prefers `spatialGrad` and `spatialLaplacian` (defined on
     `EuclideanSpace ℝ (Fin d) → ℝ`) to live in `AnalysisBase.Domains.TorusModel`, in
     `PDEBase.Elliptic` / `PDEBase.HamiltonJacobi`, or to be expanded inline in challenge statements
     so that no new definitions are needed in `Spec/` / `Interface/`.
2. **Preferred route for stationary uniqueness of $u$ up to additive constants (`plan.md` line 1011):**
   - Once $m_1 = m_2 = m$ and $\lambda_1 = \lambda_2$ are established in the stationary ergodic
     problem, whether the companion uniqueness of $u$ modulo constants should assume $m > 0$ and
     strict convexity of $p \mapsto H_0(x, p)$ (which follows immediately from the Bregman identity
     already proved in the Lasry–Lions pairing and works for both $\nu = 0$ and $\nu > 0$), or
     whether the owner also wants the second-order elliptic strong maximum principle / Poincaré
     route for $\nu > 0$ when $H_0$ is only weakly convex.

## Anything That Surprised Us

1. **Unification of separated and non-separated Lasry–Lions monotonicity via the Bregman identity:**
   - The separated Hamiltonian cross-term
     $(-H_0(x, p_1) + H_0(x, p_2))(m_1 - m_2) + \langle m_1 D_p H_0(x, p_1) - m_2 D_p H_0(x, p_2), p_1 - p_2 \rangle$
     is algebraically identical to the $m_1, m_2$-weighted sum of the two first-order Taylor
     remainders (Bregman divergences) of $H_0(x, \cdot)$ (`bregman_lasryLions_identity`). This single
     algebraic lemma bridges the separated setting of `plan.md` §14, `GomesPimentelSanchezMorgado2015/2016`,
     and `FerreiraGomesTada2021` with the non-separated `(hmon)` condition of
     `FerreiraGomesUcer2025` and `GomesUcer2026`.
2. **Classical HJB comparison on the compact torus needs no continuity or Lipschitz hypothesis on $H$:**
   - Unlike viscosity uniqueness on $\mathbb{R}^n$ (Evans §10.2 Theorem 1, which requires doubling
     of variables and the Lipschitz structure condition `(3)` on $H$), classical HJB comparison on
     the compact torus $\mathbb{T}^d$ or cylinder $[0, T] \times \mathbb{T}^d$ evaluates at a point
     where $Du_1 = Du_2$, so $H(t_0, x_0, Du_1) = H(t_0, x_0, Du_2)$ holds by congruence for an
     arbitrary function $H$, and first-order ($\nu = 0$) and second-order ($\nu > 0$) cases are
     handled simultaneously under $\nu \ge 0$.
3. **Both `GomesPimentelSanchezMorgado2015` (line 279) and `GomesPimentelSanchezMorgado2016` (line 271) cite Lasry–Lions for uniqueness without an inline proof:**
   - Having `cylinder_mfg_unique_classical` in `MFG/Uniqueness` will directly supply the formal
     uniqueness proof for both papers' main theorems (`Theorem 1.1` in each paper) as well as
     `FerreiraGomesTada2021` Proposition 7.3.
