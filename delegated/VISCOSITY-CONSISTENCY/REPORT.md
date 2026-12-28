# Report: `VISCOSITY-CONSISTENCY` (Viscosity solutions: definition and consistency)

- **Branch**: `work/VISCOSITY-CONSISTENCY`
- **Clone**: `~/WorkLocal/lean4mfg/delegated/VISCOSITY-CONSISTENCY`
- **Files created**:
  - `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean`
  - `docs/proposals/VISCOSITY-CONSISTENCY.md`
  - `delegated/VISCOSITY-CONSISTENCY/REPORT.md`

---

## 1. What Was Stated and Proved

Following L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), Section 10.1 (printed pp. 579–586 = PDF pp. 590–597, PDF offset `+11`), and the conventions of `docs/HAMILTON_JACOBI_PLAN.md` (Section 3, Group 3, lines 319–350), all definitions and theorems in `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean` (namespace `PDEBase.HamiltonJacobi`) were stated and proved in full with no `sorry`, no extra axioms, and exact signature parity with `docs/proposals/VISCOSITY-CONSISTENCY.md`:

1. **Definitions of viscosity subsolutions, supersolutions, and solutions** (Evans §10.1.1 (16)–(17), printed pp. 582–583, and §10.2, printed p. 586; `docs/HAMILTON_JACOBI_PLAN.md` lines 319–350):
   - `PDEBase.HamiltonJacobi.IsViscositySubsolution`
   - `PDEBase.HamiltonJacobi.IsViscositySupersolution`
   - `PDEBase.HamiltonJacobi.IsViscositySolution`
2. **Consistency (Direction 1): Classical solutions are viscosity solutions** (Evans §10.1.2, printed pp. 583–584):
   - `PDEBase.HamiltonJacobi.isViscositySubsolution_of_classical`
   - `PDEBase.HamiltonJacobi.isViscositySupersolution_of_classical`
   - `PDEBase.HamiltonJacobi.isViscositySolution_of_classical`
   Proved under pointwise joint differentiability `∀ t ∈ I, ∀ x, DifferentiableAt ℝ u (t, x)` (weaker than $C^1$), guaranteeing that both `deriv (fun s => u (s, x)) t` and `fderiv ℝ (fun y => u (t, y)) x` exist and are non-vacuous.
3. **Equivalence between $C^1$ and $C^\infty$ test functions** (bridging `docs/HAMILTON_JACOBI_PLAN.md`'s `ContDiff ℝ 1` test functions with Evans §10.1.1's $C^\infty$ domain test functions via the mollification argument of Evans §10.1.2, proof of Theorem 1, Step 2, printed pp. 585–586):
   - `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_contDiffOn_infty`
   - `PDEBase.HamiltonJacobi.isViscositySupersolution_iff_contDiffOn_infty`
   - `PDEBase.HamiltonJacobi.isViscositySolution_iff_contDiffOn_infty`
   Proved for any open time set `I ⊆ ℝ` when `u` is continuous on `I × ℝ^d` and `H` is jointly continuous on `I × ℝ^d × (ℝ^d →L[ℝ] ℝ)`.
4. **Lemma: Touching by a $C^1$ function** (Evans §10.1.2, Lemma, printed p. 584, and applied to $-u$ on printed p. 586):
   - `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above`
   - `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_below`
   Constructs $v \in C^1(\mathbb{R}^n)$ (`ContDiff ℝ 1 v`) with $u(x_0) = v(x_0)$ such that $u - v$ has a strict local maximum (respectively, strict local minimum) at $x_0$ (`∀ᶠ x in 𝓝[≠] x₀, u x - v x < u x₀ - v x₀`), valid in every dimension `n : ℕ` (including `n = 0`).
5. **Theorem 1: Consistency at points of differentiability** (Evans §10.1.2, Theorem 1, printed p. 585):
   - `PDEBase.HamiltonJacobi.viscositySubsolution_pde_le_zero_of_differentiableAt`
   - `PDEBase.HamiltonJacobi.viscositySupersolution_pde_ge_zero_of_differentiableAt`
   - `PDEBase.HamiltonJacobi.viscositySolution_pde_eq_zero_of_differentiableAt`
   - `PDEBase.HamiltonJacobi.pde_eq_zero_of_contDiffOn_infty_viscosity` (direct corollary combining `isViscositySolution_iff_contDiffOn_infty` with `viscositySolution_pde_eq_zero_of_differentiableAt` when $u$ is assumed only to satisfy the $C^\infty(I \times \mathbb{R}^d)$ test-function inequalities of Evans §10.1.1).

---

## 2. What Mathlib and `lean/` Already Had

Searches across `.lake/packages/mathlib/Mathlib` and `lean/` confirmed that neither viscosity solutions nor the $C^1$-touching lemma at a point of differentiability existed in Mathlib or `lean/` (`lean/PDEBase/HamiltonJacobi/` previously contained only `HopfLax.lean`).

Existing Mathlib infrastructure reused in the proofs:
- Local extrema and first-derivative tests: `IsLocalMax`, `IsLocalMin`, `IsLocalMaxOn`, `IsLocalMinOn`, `IsLocalMax.fderiv_eq_zero`, `IsLocalMin.fderiv_eq_zero`, `IsCompact.exists_isMaxOn` (`Mathlib.Topology.Order.LocalExtr`, `Mathlib.Analysis.Calculus.LocalExtr.Basic`).
- Smooth bump functions and $C^1$/$C^\infty$ convolutions on finite-dimensional real normed spaces: `ContDiffBump`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_right`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.convolution_tendsto_right`, and `toEuclidean` (`Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension`, `Mathlib.Analysis.Calculus.BumpFunction.Convolution`, `Mathlib.Analysis.Calculus.ContDiff.Convolution`).
- Calculus and FTC ingredients for the $C^1$-touching lemma: `Continuous.integral_hasStrictDerivAt`, `Convex.mul_sub_le_image_sub_of_le_deriv`, `Convex.image_sub_le_mul_sub_of_deriv_le`, `hasStrictFDerivAt_norm_sq`, and `contDiff_one_iff_fderiv`.

---

## 3. What Is Left

Nothing in the task was left unproved or omitted.

---

## 4. New Public Definitions Requiring Owner Approval

The following three public definitions in `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean` are new and **require the owner's approval** before being moved to `Spec/` or used in public challenges and vault notes:

1. `PDEBase.HamiltonJacobi.IsViscositySubsolution` (proposed note: `Viscosity-Subsolution`)
2. `PDEBase.HamiltonJacobi.IsViscositySupersolution` (proposed note: `Viscosity-Supersolution`)
3. `PDEBase.HamiltonJacobi.IsViscositySolution` (proposed note: `Viscosity-Solution`)

---

## 5. Convention Choices and Points for Owner Review

1. **Time-set parameter `I : Set ℝ` vs. finite horizon `T : ℝ`**:
   - `docs/HAMILTON_JACOBI_PLAN.md` (lines 319–350) wrote `IsViscositySubsolution {d : ℕ} (T : ℝ) H u` over `t₀ ∈ Set.Ioo 0 T` (motivated by finite-horizon comparison in Evans §10.2), whereas Evans §10.1 (pp. 579–585) works on the infinite horizon `(0, ∞)`. Parameterizing `IsViscositySubsolution`, `IsViscositySupersolution`, and `IsViscositySolution` by `(I : Set ℝ)` (`t₀ ∈ I`) covers both `Set.Ioi 0 = (0, ∞)` (Evans §10.1 and §10.3.4) and `Set.Ioo 0 T = (0, T)` (Evans §10.2 and `docs/HAMILTON_JACOBI_PLAN.md`) in a single definition without introducing two parallel sets of predicates.
2. **Space-time argument order and spatial derivative type**:
   - We followed `docs/HAMILTON_JACOBI_PLAN.md` (lines 319–350) and `AnalysisBase.Sobolev.Cylinder` in ordering space-time points as `(t, x) : ℝ × EuclideanSpace ℝ (Fin d)` and typing spatial gradients as continuous linear functionals `EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ` (with time-dependent `H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ`). Note that `lean/PDEBase/HamiltonJacobi/HopfLax.lean` and `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean` order points as `(x, t) : EuclideanSpace ℝ (Fin n) × ℝ`; the owner may wish to confirm when reviewing `Spec/` whether `(t, x)` (matching `Cylinder`) or `(x, t)` (matching `HopfLax`) should be canonical across `PDEBase.HamiltonJacobi`.
3. **Correction note on `docs/HAMILTON_JACOBI_PLAN.md` Section 4 (lines 421–422) and PDF offset**:
   - In `Evans2010.pdf`, Chapter 10 printed pages 579–586 appear at PDF pages 590–597 (an offset of `+11` in Chapter 10, rather than `+16`). Also, `docs/HAMILTON_JACOBI_PLAN.md` lines 421–422 (written earlier from `name-only` inventory entries) had misdescribed Evans §10.1.2 Lemma (p. 584) and Theorem 1 (p. 585) as uniform-convergence perturbation and vanishing viscosity; checking the book confirmed that `TASK.md` describes them accurately (touching by a $C^1$ function on p. 584, and consistency at points of differentiability on p. 585).

---

## 6. Verification Summary

All required checks passed in `~/WorkLocal/lean4mfg/delegated/VISCOSITY-CONSISTENCY`:
- `lake build PDEBase.HamiltonJacobi.ViscosityBasics check_axioms`: passed (0 errors, 0 linter warnings).
- `lake exe check_axioms PDEBase.HamiltonJacobi.ViscosityBasics`: `check_axioms: OK (37 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6875 declarations in 273 modules)`, `check_axioms: OK (6875 declarations)`, `coherence: 430 notes, 0 problems`).
