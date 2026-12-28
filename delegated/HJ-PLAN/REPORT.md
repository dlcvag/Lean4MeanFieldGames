# Report: `HJ-PLAN` — Plan Hamilton–Jacobi Equations and Viscosity Solutions

## Summary of Work Completed

1. **Surveyed Paper and Textbook Requirements (`docs/HAMILTON_JACOBI_PLAN.md` §1)**:
   - Inspected `GomesUcer2026` (`literature/papers/GomesUcer2026/main.tex`), `GomesPimentelSanchezMorgado2016` (`literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`), `GomesPimentelSanchezMorgado2015` (`literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`), `FerreiraGomesUcer2025` (`examples/FerreiraGomesUcer2025/`), `GomesRicciardi2026` (`literature/papers/GomesRicciardi2026/final_version.tex`), `GomesPimentelVoskanyan2016` (Chapters 3 and 6), `Evans2010` (`evansPartialDifferentialEquations2010`, Section 3.3 and Chapter 10), and `Evans2010Adjoint` (`E3`, Sections 1–2).
   - Explicitly separated which parts of the corpus require Crandall–Lions viscosity solutions (`Evans2010` Ch. 10, `GomesPimentelVoskanyan2016` Ch. 3, and the optional uniform-limit identification step at the end of `GomesPimentelSanchezMorgado2015`/`2016`) and which do not (`GomesUcer2026`, `FerreiraGomesUcer2025`, `GomesRicciardi2026`, `Evans2010` §3.3, and the entire pre-limit smooth a priori estimate chain in `GomesPimentelSanchezMorgado2015`/`2016`).

2. **Audited Existing Mathlib, Repository, and Sibling Infrastructure (`docs/HAMILTON_JACOBI_PLAN.md` §2)**:
   - Catalogued existing Mathlib declarations (`IsLocalMax`, `IsLocalMin`, `IsMaxOn`, `IsCompact.exists_isMaxOn`, `IsLocalExtr.fderiv_eq_zero`, `Bornology.cobounded`), repository modules (`lean/AnalysisBase/Convex/Duality.lean`, `lean/AnalysisBase/Domains/TorusModel.lean`, `lean/AnalysisBase/Sobolev/Cylinder.lean`, `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`, and `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/PaperHJB.lean`), and read-only siblings (`TauCeti`, `EllipticPDE`, `vendor/`).

3. **Compiled Proposed First Useful Group of Lean 4 Statements (`docs/HAMILTON_JACOBI_PLAN.md` §3)**:
   - Tested 9 theorem statements and 3 proposed viscosity definitions with `lake env lean` (exit code 0, zero errors):
     - **Group 1 (6 theorems, no new definitions)**: `hopfLax_variational_identity`, `hopfLax_semigroup`, `hopfLax_lipschitz_and_periodic`, `hopfLax_eq_zero_of_differentiableAt`, `hopfLax_semiconcave_of_initial`, `hopfLax_semiconcave_of_stronglyConvex_hamiltonian`.
     - **Group 2 (2 theorems, no new definitions)**: `periodic_classical_hj_comparison`, `periodic_viscous_hj_comparison`.
     - **Group 3 (3 proposed definitions marked for owner approval + 1 theorem)**: `IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution`, and `periodic_viscosity_comparison`.

4. **Organized Deliverable Groups Mapped to `book/structure.toml` (`docs/HAMILTON_JACOBI_PLAN.md` §4) and Reported Source Subtleties (`docs/HAMILTON_JACOBI_PLAN.md` §5)**:
   - Defined 7 deliverable groups (`HJ-1` through `HJ-7`) of 4–6 results each, mapped to `PDEBase/HamiltonJacobi`, `PDEBase/Control`, `PDEBase/Parabolic`, `AnalysisBase/Lp`, `AnalysisBase/BoundedVariation`, and `MFG/FirstOrder`.
   - Documented 6 source subtleties neutrally for the owner.

## Verification

- Verified `git branch --show-current` is `work/HJ-PLAN`.
- Verified the proposed Lean 4 statements elaborate cleanly via `lake env lean` with zero errors.
- Verified `git status --short` shows only `docs/HAMILTON_JACOBI_PLAN.md` and `delegated/HJ-PLAN/REPORT.md`.
