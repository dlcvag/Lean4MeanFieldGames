# Report: TRAN-STATIC-LIPSCHITZ

## Summary

Lemma 1.32 (`lemma upper gradient bound implies Lipschitz - u bounded`, `chapter1-HJ.tex`, lines 1602–1606; proof lines 1608–1629) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, together with the coercivity assumption `\eqref{con:H-coercive}` (lines 1506–1511) and the uniform bound `|u| ≤ sup_y |H(y, 0)|` (Exercise `exe:u-bounded`, invoked at line 1609), have been stated in `docs/proposals/TRAN-STATIC-LIPSCHITZ.md` and proved in `lean/PDEBase/HamiltonJacobi/StaticLipschitz.lean` (namespace `PDEBase.HamiltonJacobi`), with no `sorry`, no extra axioms, and no metaprogramming.

## What was stated and proved

In `lean/PDEBase/HamiltonJacobi/StaticLipschitz.lean` (matching the exact signatures in `docs/proposals/TRAN-STATIC-LIPSCHITZ.md`):

1. `IsCoerciveStaticHamiltonian.exists_norm_le_of_le`: for any `M : ℝ`, coercivity yields `C₁ : ℝ≥0` such that `H x p ≤ M → ‖p‖ ≤ C₁` for all `x, p ∈ ℝⁿ`.
2. `staticViscosity_abs_le_sup_zero` (Exercise `exe:u-bounded`, line 1609): under `IsCoerciveStaticHamiltonian H`, any bounded continuous static viscosity solution `u` of `u + H(x, Du) = 0` on `ℝⁿ` satisfies `|u x| ≤ ⨆ y, |H y 0|` for all `x ∈ ℝⁿ`.
3. `staticViscosity_lipschitzWith_of_coercive` (Lemma 1.32, explicit Lipschitz constant): for any `C₁ : ℝ≥0` satisfying `∀ x p, H x p ≤ (⨆ y, |H y 0|) → ‖p‖ ≤ C₁`, any bounded continuous static viscosity solution `u` of `u + H(x, Du) = 0` on `ℝⁿ` satisfies `LipschitzWith C₁ u`.
4. `staticViscosity_lipschitz_of_coercive` (Lemma 1.32, existential form): under `IsCoerciveStaticHamiltonian H`, any bounded continuous (in particular, bounded uniformly continuous) static viscosity solution `u` of `u + H(x, Du) = 0` on `ℝⁿ` is globally Lipschitz with a constant `C₁ : ℝ≥0` bounding the sublevel set `H x p ≤ ⨆ y, |H y 0|`.

## New definitions needing owner approval

One new structure is introduced in `lean/PDEBase/HamiltonJacobi/StaticLipschitz.lean` (none under `Spec/` or `Interface/`):

1. `PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian`: packages Tran's coercivity assumption `\eqref{con:H-coercive}` (`chapter1-HJ.tex`, lines 1506–1511): `bdd_ball` (bounded on `ℝⁿ × B(0, R)` for all `R > 0`), `uc_ball` (uniformly continuous on `ℝⁿ × B(0, R)` for all `R > 0`), and `coercive` (`Tendsto (fun p => ⨅ x, H x p) (Bornology.cobounded _) atTop`, where `bdd_ball` ensures `⨅ x, H x p` is never a junk value).

## What Mathlib and the library already had

- `PDEBase.HamiltonJacobi.StaticViscosity`: defines `IsStaticViscositySubsolution`, `IsStaticViscositySupersolution`, and `IsStaticViscositySolution`.
- `AnalysisBase.Convex.SupergradientLipschitz`: already proves Lemma 1.33 (`lipschitzWith_of_forall_isSupergradient_norm_le`), that any continuous `u` whose Fréchet supergradients satisfy `‖p‖ ≤ C₁` is `LipschitzWith C₁ u`.
- Mathlib: `Bornology.isBounded_compl_iff`, `IsCompact.exists_isMaxOn`, `HasFDerivAt.norm_sq`, `HasFDerivAt.isLittleO`, `Metric.uniformContinuousOn_iff`, `ciInf_le`, `le_ciSup`.

## Deviations from the book's proof

None in mathematical substance:
- We first prove the uniform bound `|u| ≤ C₀ := ⨆ y, |H y 0|` (Tran's Exercise `exe:u-bounded`, invoked at line 1609) by penalizing `u(y) ∓ ε‖y‖²` and using uniform continuity of `H` on `ℝⁿ × B(0, 1)`.
- From `-C₀ ≤ u(x)` and `u(x) + H(x, p) ≤ 0` for `p ∈ D⁺u(x)`, we get `H(x, p) ≤ C₀`, hence `‖p‖ ≤ C₁` by coercivity.
- For the final step (`‖p‖ ≤ C₁` for all `p ∈ D⁺u(x)` implies `LipschitzWith C₁ u`), we invoke the library's Lemma 1.33 (`AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le`), as instructed in `TASK.md`.
- Only `Continuous u` and `Bornology.IsBounded (Set.range u)` are needed (not `UniformContinuous u`), so the theorems are stated in this slightly more general form, which immediately applies to `u ∈ BUC(ℝⁿ)`.

## Misprints found

Two minor typographical misprints in `chapter1-HJ.tex`:
1. `chapter1-HJ.tex`, line 1612: prints `p \in Du^+(x)`; meant `p \in D^+u(x)`.
2. `chapter1-HJ.tex`, line 1633: prints `p \in Du^+(x)`; meant `p \in D^+u(x)`.

Our formalization uses `AnalysisBase.Convex.frechetSuperdiff u x` (`D⁺u(x)`).

## What is left / uncertainties

Nothing is left unproved for this packet.

## Verification

- `lake build PDEBase.HamiltonJacobi.StaticLipschitz check_axioms`: succeeded with zero errors and zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.StaticLipschitz`: `check_axioms: OK (78 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (22586 declarations in 1021 modules)`, `check_axioms: OK (17873 declarations)`, `coherence: 986 notes, 0 problems`, both book PDFs built).
