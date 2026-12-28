# Report: `TRAN-ACTION-INEQUALITY`

## Summary

Both items requested in `TASK.md` from Chapter 6 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-convextorus.tex`, Lemma 6.14 and Remark 6.15, lines 741–790; Theorem 6.27, lines 1395–1440), together with an explicit interval-integrability lemma for the action integral along Lipschitz curves, have been stated in `docs/proposals/TRAN-ACTION-INEQUALITY.md` and proved without `sorry` in `lean/PDEBase/HamiltonJacobi/ActionInequality.lean` (namespace `PDEBase.HamiltonJacobi`).

## What Was Stated and Proved

1. **Integrability along Lipschitz curves** (implicit in Lemma 6.14):
   - `intervalIntegrable_lagrangian_comp_lipschitz`: for `H` satisfying `hH_bdd`, `hH_uc`, `hH_conv`, `hH_sup`, any `T > 0`, `c : ℝ`, and `M`-Lipschitz curve `γ` on `[-T, 0]`, `t ↦ lagrangianOfHamiltonian H (γ t) (deriv γ t) + c` is `IntervalIntegrable` on `(-T)..0`.
2. **Lemma 6.14 with Remark 6.15** (`chapter-convextorus.tex`, lines 741–790):
   - `action_inequality_of_isStaticViscositySubsolution`: if `v` is `K`-Lipschitz and is a static viscosity subsolution of `H(y, p + Dv) - c = 0` on `ℝⁿ`, then for every `T > 0` and every `M`-Lipschitz curve `γ` on `[-T, 0]`,
     `⟪p, γ(0) - γ(-T)⟫ + v(γ(0)) - v(γ(-T)) ≤ ∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c)`.
   - Follows the book's proof step by step: a.e. subsolution via Theorem 2.32 (`isStaticViscositySubsolution_iff_ae_of_convex`), mollification `vSeq k = ρ k ⋆ v` with `bumpKernel` and Jensen's inequality with modulus (`convexOn_map_gradient_mollify_modulus_le`) giving `H(y, p + ∇vSeq_k(y)) ≤ c + 1/(k + 1)`, Fenchel inequality along `γ`, Fundamental Theorem of Calculus for the absolutely continuous composition `t ↦ ⟪p, γ t⟫ + vSeq k (γ t)` (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`), and passage to the limit `k → ∞`.
3. **Theorem 6.27** (`chapter-convextorus.tex`, lines 1395–1440):
   - `isStaticViscositySubsolution_tfae_action_inequality`: `List.TFAE` of
     (i) `v` is a static viscosity subsolution of `H(y, p + Dv) - c = 0` on `ℝⁿ`;
     (ii) `H(y, p + ∇v(y)) ≤ c` for Lebesgue-almost every `y ∈ ℝⁿ`;
     (iii) the action inequality holds for every `T > 0` and every Lipschitz curve `γ` on `[-T, 0]`.
   - Follows the book's proof: `(i) ↔ (ii)` by Theorem 2.32 (`isStaticViscositySubsolution_iff_ae_of_convex` with `lam = 0`), `(i) → (iii)` by Lemma 6.14 + Remark 6.15, and `(iii) → (ii)` by testing with straight lines `γ(s) = x + s • e` at differentiability points `x` of `v` (Rademacher's theorem), dividing by `T`, letting `T → 0⁺`, and taking the supremum over `e ∈ ℝⁿ` via biconjugation (`lagrangianOfHamiltonian_biconjugate` + `lagrangianOfHamiltonian_eq_iSup`).

## Reuse of Existing Library & Mathlib

- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_ae_of_convex` (`ConvexSubsolutions.lean`, Theorem 2.32).
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`, `lagrangianOfHamiltonian_eq_iSup`, `convexOn_lagrangianOfHamiltonian`, `superlinear_lagrangianOfHamiltonian`, `lagrangianOfHamiltonian_biconjugate`, `lagrangianOfHamiltonian_bounded_on_ball`, `lagrangianOfHamiltonian_uniformContinuousOn_ball` (`LagrangianOfHamiltonian.lean`).
- `AnalysisBase.Lp.bumpKernel`, `bumpKernel_contDiff`, `bumpKernel_nonneg`, `tsupport_bumpKernel`, `integral_bumpKernel`, `hasCompactSupport_bumpKernel` (`BumpKernel.lean`).
- `AnalysisBase.Sobolev.contDiff_mollify_lipschitz`, `lipschitzWith_mollify`, `abs_mollify_sub_le`, `convexOn_map_gradient_mollify_modulus_le`, `lipschitz_weak_gradient` (`LipschitzMollification.lean`).
- Mathlib's `LipschitzWith.ae_differentiableAt` (Rademacher), `LipschitzOnWith.absolutelyContinuousOnInterval`, and `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` (FTC for absolutely continuous functions).

## New Definitions (Require Owner Approval)

None — no new public definitions were introduced (only private helper `clampIcc`).

## Modeling Choices and Deviations from Book Wording

- **Choice of `(H, L)` pair:** Used `lagrangianOfHamiltonian H` (`PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`), which matches Tran's Chapter 6 sign convention and provides biconjugation and `BUC` bounds directly.
- **Level `c` in place of `H̄(p)`:** Neither proof uses any property of `H̄(p)` beyond it being a real constant; noted in all docstrings.
- **Weakened hypotheses (stronger theorems):** Stated for `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` for all `R > 0`, convex in `p`, and uniformly superlinear, and `v` globally `K`-Lipschitz — strictly weaker than `C²`, `ℤⁿ`-periodic, uniformly convex `H` and periodic Lipschitz `v`.
- **Error term `1 / (k + 1)` instead of `C ε`:** Follows `ConvexSubsolutions.lean` (uniform continuity modulus of `H` gives error `1 / (k + 1) → 0` without requiring `C²`).

## Misprints Found

None found in `chapter-convextorus.tex`, lines 741–790 and 1395–1440.

## Remaining Work / Uncertainties

None.

## Verification

- `lake build PDEBase.HamiltonJacobi.ActionInequality check_axioms`: passed (0 errors, 0 linter warnings).
- `lake exe check_axioms PDEBase.HamiltonJacobi.ActionInequality`: `check_axioms: OK (359 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23522 declarations in 1062 modules)`, `check_axioms: OK (18809 declarations)`, `coherence: 986 notes, 0 problems`).
