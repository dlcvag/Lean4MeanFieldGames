# Report: `TRAN-HOPF-LAX-ENVELOPE`

## Summary

All five items requested in `TASK.md` from Chapter 2 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 939–947 and 1382–1456), have been stated in `docs/proposals/TRAN-HOPF-LAX-ENVELOPE.md` and proved without `sorry` in `lean/PDEBase/HamiltonJacobi/HopfLaxEnvelope.lean` (namespace `PDEBase.HamiltonJacobi`).

## What Was Stated and Proved

1. **Example 2.27, first item** (`chapter2-HJ.tex`, lines 939–947):
   - `hopfLax_quadratic_isLeast`: For the quadratic Lagrangian `L(v) = ½‖v‖²` (the Legendre transform of `H(p) = ½‖p‖²`), `u₀` bounded and continuous, and `t > 0`, the Hopf–Lax value `hopfLax L u₀ x t` is the least element of `{‖x - y‖² / (2t) + u₀ y | y ∈ ℝⁿ}` (so the infimum is attained).
   - `hopfLax_quadratic_eq_iInf`: Consequently `hopfLax L u₀ x t = ⨅ y, ‖x - y‖² / (2t) + u₀ y`.
2. **Affine solutions** (`chapter2-HJ.tex`, lines 1382–1404):
   - `hopfLaxAffine_isClassicalSolution`: For any `H : ℝⁿ → ℝ`, `u₀ : ℝⁿ → ℝ`, and fixed `y, p ∈ ℝⁿ`, `φ^{y,p}(t, x) = u₀(y) + ⟨x - y, p⟩ - t H(p)` (`hopfLaxAffine H u₀ y p`) is a `C¹` classical solution (`IsClassicalSolution`) of `u_t + H(Du) = 0` on `ℝ × ℝⁿ`.
   - `hopfLaxAffine_isViscositySolution`: By `isViscositySolution_of_classical`, `hopfLaxAffine H u₀ y p` is a viscosity solution (`IsViscositySolution`) on `ℝ × ℝⁿ`.
3. **Envelope in `p`** (`chapter2-HJ.tex`, lines 1405–1423):
   - `hopfLaxFundamental_isGreatest_of_pos`: For convex superlinear `H` (with Lagrangian `L = lagrangianOfHamiltonian H`) and `t > 0`, `hopfLaxFundamental H u₀ y (t, x) = t L((x - y)/t) + u₀(y)` is the greatest element of `{φ^{y,p}(t, x) | p ∈ ℝⁿ}` (finite and attained).
   - `hopfLaxFundamental_eq_of_pos`: For `t > 0`, `hopfLaxFundamental H u₀ y (t, x) = ⨆ p, hopfLaxAffine H u₀ y p (t, x)`.
   - `hopfLaxFundamental_zero_self`: At `t = 0` and `x = y`, every affine function equals `u₀(y)` and the supremum is `u₀(y)`.
   - `hopfLaxFundamental_zero_not_bddAbove`: At `t = 0` and `x ≠ y`, the set `{φ^{y,p}(0, x) | p ∈ ℝⁿ}` is not bounded above (explicitly via `p = R • (x - y)`).
4. **Envelope in `y`** (`chapter2-HJ.tex`, lines 1430–1436):
   - `hopfLax_isLeast_fundamental`: For convex superlinear `H`, `L = lagrangianOfHamiltonian H`, `u₀` bounded and continuous, and `t > 0`, `hopfLax L u₀ x t` is the least element of `{hopfLaxFundamental H u₀ y (t, x) | y ∈ ℝⁿ}` (attained).
   - `hopfLax_eq_iInf_fundamental`: Consequently `hopfLax L u₀ x t = ⨅ y, hopfLaxFundamental H u₀ y (t, x)`.
5. **Corollary 2.37 (formula only)** (`chapter2-HJ.tex`, lines 1442–1456):
   - `hopfLax_compact_isLeast`: For compact nonempty `K ⊆ ℝⁿ`, `u₀` continuous on `K`, convex `L`, and `t > 0`, the minimum of `y ↦ t L((x - y)/t) + u₀(y)` over `y ∈ K` is attained (`IsLeast`).
   - `hopfLax_compact_eq_iInf_withTop`: The coerced minimum in `WithTop ℝ` equals `⨅ y : ℝⁿ, ((t L((x - y)/t) : ℝ) : WithTop ℝ) + (if y ∈ K then (u₀ y : WithTop ℝ) else ⊤)`. No viscosity-solution claim is made for the singular `WithTop ℝ` datum, matching `TASK.md`.

## Reuse of Existing Library & Mathlib

- `PDEBase.Spec.HamiltonJacobi.hopfLax` (used unchanged, never edited).
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`, `lagrangianOfHamiltonian_convexOn`, `lagrangianOfHamiltonian_superlinear`, `lagrangianOfHamiltonian_eq_sSup`, `lagrangianOfHamiltonian_attained` from `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian` (and `AnalysisBase.Convex.Conjugate` / `Duality`).
- `PDEBase.HamiltonJacobi.hopfLax_eq_sInf` and `hopfLax_exists_minimizer` from `PDEBase.HamiltonJacobi.HopfLax` and `PDEBase.HamiltonJacobi.HopfLaxSolution` (adapted to bounded continuous `u₀` via a self-contained coercivity/compactness attainment helper `hopfLax_attained_of_bdd_cont`, since `HopfLaxSolution.lean`'s `hopfLax_exists_minimizer` requires `LipschitzWith`).
- `PDEBase.HamiltonJacobi.IsClassicalSolution`, `IsViscositySolution`, `isViscositySolution_of_classical` from `PDEBase.HamiltonJacobi.ViscosityBasics`.
- `PDEBase.HamiltonJacobi.mechanicalHamiltonian_legendreTransform` (`MechanicalHamiltonian.lean`) was checked; since it uses `legendreTransform` on `Fin n → ℝ` / `EuclideanSpace ℝ (Fin n)` with `V = 0`, we directly connect `L(v) = ½‖v‖²` to `hopfLax` and verify convexity and superlinearity directly.
- Mathlib's `IsCompact.exists_isMinOn`, `ConvexOn.continuousOn`, `HasFDerivAt` / `HasDerivAt` rules, and `WithTop` conditionally complete lattice lemmas.

## New Definitions (Require Owner Approval)

Both definitions are placed in `lean/PDEBase/HamiltonJacobi/HopfLaxEnvelope.lean` (never under `Spec/`):
1. `PDEBase.HamiltonJacobi.hopfLaxAffine`:
   ```lean
   def hopfLaxAffine {n : ℕ} (H u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
       (y p : EuclideanSpace ℝ (Fin n)) (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
     u₀ y + @inner ℝ _ _ (z.2 - y) p - z.1 * H p
   ```
2. `PDEBase.HamiltonJacobi.hopfLaxFundamental`:
   ```lean
   noncomputable def hopfLaxFundamental {n : ℕ} (H u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
       (y : EuclideanSpace ℝ (Fin n)) (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
     z.1 * lagrangianOfHamiltonian H (z.1⁻¹ • (z.2 - y)) + u₀ y
   ```

## Notes on Book Proofs and Modeling Choices

- **Boundedness + continuity of `u₀`:** The book assumes `u₀ ∈ BUC(ℝⁿ)` (bounded and uniformly continuous). Boundedness and continuity suffice for all five items here (uniform continuity is only needed for `t → 0⁺` convergence to `u₀`, which is outside this task).
- **Item 2 (`(t, x)` convention):** `ViscosityBasics.lean` uses time-first `(t, x) : ℝ × E n` and `H : (E n →L[ℝ] ℝ) → ℝ`. We lift `H : E n → ℝ` via `(InnerProductSpace.toDual ℝ (E n)).symm`, matching the Riesz identification of `Du(t, x)` with the gradient vector `p`.
- **Item 5 (`WithTop ℝ`):** Uses `WithTop ℝ` for `u₀^K` (finite `u₀ y` on `K`, `⊤` off `K`) so `⨅ y` is well-defined via `ConditionallyCompleteLattice` without inventing a singular viscosity-solution definition.
- **No deviations from the book's proofs:** Every step follows Tran's Chapter 2 argument directly (coercive minimization on a closed ball for attainment, direct differentiation of affine functions, Legendre transform rescaling by `t > 0`, unboundedness along `p = R(x - y)` at `t = 0`, and compact continuous minimization for Corollary 2.37).

## Misprints Found

None found in `chapter2-HJ.tex`, lines 939–947 and 1382–1456.

## Remaining Work / Uncertainties

None — all five items are proved cleanly.

## Verification

- `lake build PDEBase.HamiltonJacobi.HopfLaxEnvelope check_axioms`: passed (0 errors, 0 linter warnings).
- `lake exe check_axioms PDEBase.HamiltonJacobi.HopfLaxEnvelope`: `check_axioms: OK (240 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23499 declarations in 1060 modules)`, `check_axioms: OK (18786 declarations)`, `coherence: 986 notes, 0 problems`).
