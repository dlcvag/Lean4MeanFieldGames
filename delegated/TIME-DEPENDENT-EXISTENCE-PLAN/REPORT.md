# Report: TIME-DEPENDENT-EXISTENCE-PLAN

## Summary of Work

1. **Source Audit and Comparison (Section 1 of `docs/TIME_DEPENDENT_EXISTENCE_PLAN.md`):**
   - Surveyed `literature/books/GomesPimentelVoskanyan2016.pdf` (Chapters 1, 3, 4, 5, 6, 8, 9, 10, 11), `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex` (ll. 1–2670), and `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex` (ll. 1–1392), cross-referenced against `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` and `paper_registry/ROADMAP.md`.
   - Documented the shared hypotheses (A1–A8, A11–A12) and the four places where GPSM 2015 (subquadratic, $\gamma < 2$) and GPSM 2016 (superquadratic, $\gamma \ge 2$) diverge (Assumptions A9, A10, A13, A14), with exact line and page citations.
   - Mapped out the shared results between GPSM 2015 and GPSM 2016 vs. the regime-specific results across all stages: first-order energy and adjoint Lax–Hopf testing, second-order estimate, Fokker–Planck iterative $L^\infty_t L^r_x$ and polynomial drift $L^\infty_t L^\beta_x$ estimates, heat-kernel $L^\infty$ bounds on $u^\epsilon$, the subquadratic power-sum bootstrap vs. superquadratic Lipschitz/Bernstein single-step loop, existence for the $\epsilon$-regularized problem via Schaefer's fixed-point theorem, and the passage to the limit $\epsilon \to 0$.

2. **Existing Declarations in Mathlib, `lean/`, and Sibling Repositories (Section 2):**
   - Verified exact declaration names across `.lake/packages/mathlib`, `lean/AnalysisBase/`, and `<sibling folders>/WeakStrongUniqueness/WeakStrongMFG/`.
   - Highlighted that `lean/AnalysisBase/Sobolev/Cylinder.lean`, `CylinderGreen.lean` (`green_c1`, `spatial_green_c1`), `CylinderTraceTheorem.lean`, `CylinderPoincare.lean`, `CylinderRellich.lean`, and `PeriodicConvolution.lean` (`periodicConv`, `integral_mul_periodicConv_eq`, `eLpNorm_periodicConv_le`) already provide the exact space-time cylinder calculus and symmetric mollification bridge needed for Groups 1–3.

3. **Compiled Proposed Statements for Group 1 (Section 3):**
   - Proposed two new structures (explicitly flagged for owner approval): `C2PeriodicCylinder d` (extending `C1PeriodicTest d`) and `ClassicalTimeDependentMFGSolution d T ε H DpH V F uT m0`.
   - Wrote and compiled six exact Lean 4 theorem statements with `sorry` in `~/.gemini/antigravity/brain/e54d4dac-5617-4dbf-a8b8-4f281f4ac2a4/scratch/TimeDependentExistencePlanCheck.lean` via `lake env lean` (exit code 0, zero errors):
     - `fokkerPlanck_mass_conservation`
     - `fokkerPlanck_phi_entropy_identity`
     - `fokkerPlanck_shannon_entropy_bound`
     - `timeDependent_first_order_duality_identity`
     - `timeDependent_first_order_energy_bound`
     - `timeDependent_lasry_lions_uniqueness_identity`

4. **Deliverable Groups (Section 4):**
   - Organized the roadmap into 9 deliverable groups of 3–6 results each, smallest useful first, mapped to chapters in `book/structure.toml` (`MFG/Systems`, `PDEBase/FokkerPlanck`, `PDEBase/HamiltonJacobi`, `PDEBase/Parabolic`, `AnalysisBase/TimeSpaces`, `MFG/TimeDependentExistence`, `MFG/Uniqueness`, `Papers/GomesPimentelSanchezMorgado2015`, `Papers/GomesPimentelSanchezMorgado2016`).

5. **Neutral Observations on Source Imprecisions (Section 5):**
   - Documented six typographical/technical items in GPSM 2015, GPSM 2016, and GPV 2016 for owner review (including the statement of Lemma 8.3 / `l8421` in GPSM 2015 ll. 1545–1554, the exponent typo in GPSM 2015 Eq. `(19)` l. 1664, the sign typo in GPSM 2016 Prop. `emsupere` l. 618, the $\theta \beta_0$ factor in GPSM 2016 Prop. 6.2 l. 1138, the dual-space exponent in GPSM 2015 Section 13 l. 2219, and the cited external parabolic Schauder/Sobolev/comparison theorems from Ladyženskaja–Solonnikov–Ural'ceva and Lieberman).

## Uncertainties and Surprises

- **External Parabolic Regularity Dependencies:** While all energy identities, entropy dissipation estimates, iterative Sobolev/Moser bootstrap steps, heat-kernel $L^\infty$ bounds, Bernstein gradient bounds, and the $\epsilon \to 0$ limit passage are proved from first principles in GPSM 2015/2016 and GPV 2016, the existence of classical solutions for the $\epsilon$-regularized problem (Group 8) and the final regularity upgrade from bounded Lipschitz to $C^{2,\alpha}$ (Group 9) invoke classical parabolic $W^{2,1}_p$, $C^{1,\alpha}$, and $C^{2,\alpha}$ Schauder theorems and the Hopf lemma from Ladyženskaja–Solonnikov–Ural'ceva [LSU68] and Lieberman [Lie96]. Formalizing Group 1 through Group 7 and the $\epsilon \to 0$ passage to the limit (conditional on a well-posedness interface for linear/quasilinear parabolic equations on $[0, T] \times \mathbb{T}^d$) can proceed immediately without waiting for full parabolic Schauder theory.
- **Unification of GPSM 2015 and GPSM 2016:** Remarkably, Sections 3–8 of GPSM 2015 and Sections 3–5 of GPSM 2016 share almost identical proofs once the weighted drift-divergence hypothesis A9 is parameterized by $\mu \ge 0$ ($\mu = 0$ in GPSM 2015, $\mu = \frac{\gamma - 2}{\gamma} \ge 0$ in GPSM 2016) and the Fokker–Planck polynomial drift theorem is proved for both $p < \infty$ and $p = \infty$.
