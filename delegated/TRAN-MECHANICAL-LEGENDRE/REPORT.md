# Report: `TRAN-MECHANICAL-LEGENDRE`

## Summary

Formalized Examples 2.1, 2.15, and 2.12 from Chapter 2 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`), in `lean/PDEBase/HamiltonJacobi/MechanicalHamiltonian.lean` (namespace `PDEBase.HamiltonJacobi`), and documented all proposals in `docs/proposals/TRAN-MECHANICAL-LEGENDRE.md`.

### Results stated and proved

1. **Example 2.1** (`chapter2-HJ.tex`, lines 31–41):
   - `mechanicalHamiltonian_eq_iSup`: for any `V : ℝⁿ → ℝ` and `x, p ∈ ℝⁿ`,
     `(1 / 2 : ℝ) * ‖p‖ ^ 2 + V x = ⨆ q, (inner ℝ p q - (1 / 2 : ℝ) * ‖q‖ ^ 2 + V x)`, proved by completing the square (`inner_sub_half_norm_sq`), showing the range is bounded above and attained at `q = p`.
2. **Example 2.15** (`chapter2-HJ.tex`, lines 502–514), stated with `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`:
   - `lagrangianOfHamiltonian_mechanical`: `lagrangianOfHamiltonian (fun y p => (1 / 2 : ℝ) * ‖p‖ ^ 2 + V y) x v = (1 / 2 : ℝ) * ‖v‖ ^ 2 - V x`, proved by the book's completing-the-square computation (`chapter2-HJ.tex`, lines 507–510).
   - `lagrangianOfHamiltonian_mechanical_biconjugate`: `lagrangianOfHamiltonian (lagrangianOfHamiltonian (fun y q => (1 / 2 : ℝ) * ‖q‖ ^ 2 + V y)) x p = (1 / 2 : ℝ) * ‖p‖ ^ 2 + V x`.
3. **Example 2.12** (`chapter2-HJ.tex`, lines 475–485; standing assumption (2.11), lines 466–472):
   - `powerHamiltonian_convexOn_iff`: for `n ≥ 1`, `m > 0`, and any `V : ℝⁿ → ℝ`, `ConvexOn ℝ Set.univ (fun p => ‖p‖ ^ m + V x) ↔ 1 ≤ m`.
   - `powerHamiltonian_uniform_superlinear`: for `m > 1` and bounded `V`, `∀ K, ∃ R, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ ‖p‖ ^ m + V x`.
   - `powerHamiltonian_tendsto_iInf_div_norm`: for `m > 1` and bounded `V`, `Filter.Tendsto (fun p => ⨅ x, (‖p‖ ^ m + V x) / ‖p‖) (Filter.comap norm Filter.atTop) Filter.atTop`.
   - `powerHamiltonian_one_coercive`: for `m = 1` and bounded `V`, `Filter.Tendsto (fun p => ⨅ x, (‖p‖ ^ (1 : ℝ) + V x)) (Filter.comap norm Filter.atTop) Filter.atTop`.
   - `powerHamiltonian_one_not_superlinear`: for `n ≥ 1`, `m = 1`, and bounded `V`, `¬ Filter.Tendsto (fun p => ⨅ x, (‖p‖ ^ (1 : ℝ) + V x) / ‖p‖) (Filter.comap norm Filter.atTop) Filter.atTop`.

### What Mathlib and the library already had

- `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian` provided `lagrangianOfHamiltonian` (Definition 2.13) and the conventions for uniform superlinearity (`lagrangianOfHamiltonian_uniform_superlinear`, `lagrangianOfHamiltonian_tendsto_iInf_div_norm`), which we reused directly.
- Mathlib provided `convexOn_rpow` and `norm_sub_sq_real`.

### Findings / Edge cases

1. **Dimension `n = 0` in Example 2.12:** Both "convex iff `m ≥ 1`" and "for `m = 1`, not superlinear" fail when `n = 0`:
   - In `ℝ⁰`, every function of `p` is constant and hence convex for all `m`.
   - In `ℝ⁰`, `Filter.comap norm Filter.atTop = ⊥` (since `‖p‖ = 0` for all `p`), so `Tendsto _ ⊥ atTop` holds vacuously for every function, including `m = 1`.
   Both theorems therefore require `1 ≤ n`.
2. **Exponent `m ≤ 0` in Example 2.12:** With `Real.rpow`, `0 ^ (0 : ℝ) = 1`, so `p ↦ ‖p‖ ^ (0 : ℝ) + V x = 1 + V x` is constant and convex despite `0 < 1` (and for `m < 0`, `‖0‖ ^ m = 0` creates a discontinuity at `0`). Thus `powerHamiltonian_convexOn_iff` is stated for `0 < m`.
3. **Weakening `V ∈ BUC(ℝⁿ)` to boundedness:** The book assumes `V ∈ BUC(ℝⁿ)` in Example 2.12, which implies boundedness (`∃ C, ∀ x, |V x| ≤ C`); boundedness alone suffices for superlinearity, coercivity, and non-superlinearity, and no assumption on `V` is needed for convexity or Examples 2.1 / 2.15.

### New definitions

- None.

### Misprints

- None found in Examples 2.1, 2.12, or 2.15.

## Verification

- `lake build PDEBase.HamiltonJacobi.MechanicalHamiltonian check_axioms`: succeeded with 0 errors and 0 style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.MechanicalHamiltonian`:
  `check_axioms: OK (166 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (22649 declarations in 1027 modules), in 244 s`
  - `check_axioms: OK (17936 declarations)`
  - `coherence: 986 notes, 0 problems`
