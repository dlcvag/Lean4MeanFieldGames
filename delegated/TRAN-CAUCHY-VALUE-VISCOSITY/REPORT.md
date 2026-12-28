# Report: `TRAN-CAUCHY-VALUE-VISCOSITY`

## Summary

Formalized Theorem 2.25 (`thm: optimal control formula for Cauchy problem`, `chapter2-HJ.tex`, lines 816–820; proof in `appendix-HJ-problems.tex`, lines 522–603, Solution to Exercise 2.22) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in `lean/PDEBase/HamiltonJacobi/CauchyValueViscosity.lean`, with proposal `docs/proposals/TRAN-CAUCHY-VALUE-VISCOSITY.md`.

## What was stated and proved

All public declarations live in `namespace PDEBase.HamiltonJacobi` inside `lean/PDEBase/HamiltonJacobi/CauchyValueViscosity.lean`:

1. `cauchyValue_isViscositySubsolution`: Subsolution half of Theorem 2.25 on `(0, ∞) × ℝⁿ`.
2. `cauchyValue_isViscositySupersolution`: Supersolution half of Theorem 2.25 on `(0, ∞) × ℝⁿ`.
3. `cauchyValue_isViscositySolution`: Full Theorem 2.25, combining `IsViscositySolution (Set.Ioi (0 : ℝ))` with the initial condition `∀ x, cauchyValue (lagrangianOfHamiltonian H) u₀ x 0 = u₀ x`.

## Reuse of Mathlib and existing library

- Reused `PDEBase.Control.cauchyValue`, `cauchyAction`, `CauchyAdmissible`, `cauchyAdmissible_zero`, `cauchyValue_zero`, `cauchyValue_le_action`, `cauchyAction_split`, and `cauchyValue_dpp` from `PDEBase.Control.CauchyValue`.
- Reused `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`, `lagrangianOfHamiltonian_eq_iSup`, `convexOn_lagrangianOfHamiltonian`, `superlinear_lagrangianOfHamiltonian`, `lagrangianOfHamiltonian_biconjugate`, `lagrangianOfHamiltonian_bounded_on_ball`, `lagrangianOfHamiltonian_uniformContinuousOn_ball`, and `lagrangianOfHamiltonian_uniform_superlinear` from `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`.
- Reused `IsViscositySubsolution`, `IsViscositySupersolution`, and `IsViscositySolution` from `PDEBase.Spec.HamiltonJacobi.Viscosity`, bridging the spatial gradient functional `D : E n →L[ℝ] ℝ` to Tran's vector `p ∈ ℝⁿ` via `(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm`, matching `PDEBase.HamiltonJacobi.HopfLaxViscosity`.
- Reused Mathlib's `Integrable.exists_hasCompactSupport_integral_sub_le` to prove the chain-rule FTC `integral_fderiv_comp_path` for `C¹` test functions along `L¹`-velocity paths `path x t ω`.
- No new definitions were introduced.

## Adherence to Tran's proof and regularity notes

- **Regularity of `u` and `u₀`:** Tran's standing assumption before Theorem 2.25 is `u₀ ∈ BUC(ℝⁿ)` (`chapter2-HJ.tex`, line 703), and he does not prove continuity of `u` prior to Theorem 2.25. His proof in `appendix-HJ-problems.tex` uses only uniform boundedness of `u₀` (which yields boundedness of `u` on `ℝⁿ × [0, t₀]`), and `IsViscositySolution` does not bundle continuity. Similarly, from `\eqref{optimal control L}`, only `H ∈ BUC(ℝⁿ × B(0, R))` for all `R > 0`, convexity in `p`, and uniform superlinearity in `p` enter the proof (`H ∈ C²` is unused).
- **Subsolution:** Follows Tran's `appendix-HJ-problems.tex` lines 526–550 using constant-velocity paths `γ(r) = x₀ + (r - t₀) • v`, `cauchyValue_dpp`, taking `h → 0⁺`, and evaluating at a velocity maximizer from `lagrangianOfHamiltonian_biconjugate`.
- **Supersolution:** Follows Tran's `appendix-HJ-problems.tex` lines 552–603 using nearly optimal velocities `ω` with `cauchyAction L u₀ x₀ t₀ ω < u(x₀, t₀) + ε` (`0 < ε < 1`), splitting at `s` close to `t₀`, bounding the displacement `‖path x₀ t₀ ω r - x₀‖ < δ` via uniform superlinearity of `L`, integrating `fderiv φ (r, γ r) (1, ω r)` via `integral_fderiv_comp_path`, and applying Fenchel's inequality and continuity of `∂_t φ + H(·, D_x φ)` at `(t₀, x₀)`.
- **Minor detail noted in Tran's proof (not a statement misprint):** In `appendix-HJ-problems.tex` line 591, Tran bounds `∫_F L(γ(r), γ'(r)) dr ≤ 2C + 1` as if `L ≥ 0` on `[0, t₀] \ F`; since `L` is only guaranteed to be bounded below by some `cL ∈ ℝ` (possibly negative), we shift by `+|cL|` and use `B = max (Cu + max M₀ 0 + 1 + |cL| * t₀) 1`, which handles negative values of `L` with no extra hypothesis. No misprint in the theorem statement was found.

## Verification

- `lake build PDEBase.HamiltonJacobi.CauchyValueViscosity check_axioms`: `Build completed successfully (9065 jobs)` with zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.CauchyValueViscosity`: `check_axioms: OK (287 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (22925 declarations in 1036 modules)`, `check_axioms: OK (18212 declarations)`, `coherence: 986 notes, 0 problems`).
