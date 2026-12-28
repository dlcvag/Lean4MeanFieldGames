# Report: `TRAN-MONOTONE-SCHEMES`

## Summary

Formalized Section 3.4 ("Monotone approximation schemes", Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter3-HJ.tex`, lines 815–905) in `lean/NumericsBase/Schemes/MonotoneSchemes.lean` (namespace `NumericsBase.Schemes`) and documented the API proposal in `docs/proposals/TRAN-MONOTONE-SCHEMES.md`.

### Definitions and theorems implemented

All definitions and theorems are in `NumericsBase.Schemes`:

1. **`IsLocallyFiniteSet`** (`X : Set (EuclideanSpace ℝ (Fin n))`): every compact set `K` has finite intersection `X ∩ K`.
2. **`IsDenseScheme`** (`U`, `X`): there exists a positive sequence `δ k → 0` such that every `x ∈ U` is within distance `< δ k` of some point in `X k ∩ U`.
3. **`IsDenseSchemeByProj`** (`U`, `X`, `π`): there exists a positive sequence `δ k → 0` such that for all `k` and `x ∈ U`, `π k x ∈ X k ∩ U`, `dist (π k x) x < δ k`, and `π k` fixes `X k ∩ U` (`∀ x ∈ X k ∩ U, π k x = x`).
4. **`IsLocalScheme`** (`U`, `X`, `M`): there exists a positive sequence `ε k → 0` such that `M k u x = M k v x` whenever `x ∈ X k ∩ U` and `u, v` agree on `X k ∩ Metric.ball x (ε k)`.
5. **`IsMonotoneScheme`** (`U`, `X`, `M`): for all `k`, `x ∈ X k ∩ U`, and `u, v` with `u x = v x` and `∀ y ∈ X k, v y ≤ u y` ("`u` touches `v` from above at `x`"), `M k u x ≤ M k v x`.
6. **`IsConsistentScheme`** (`U`, `F`, `X`, `M`): for every `C¹` function `φ` and `y ∈ U`, `M k (φ + c_k) (x_k) → F y (φ y) (gradient φ y)` whenever `x_k ∈ X k ∩ U`, `x_k → y`, and `c_k → 0`.
7. **`isDenseScheme_iff_isDenseSchemeByProj`**: equivalence of `IsDenseScheme U X` and `∃ π, IsDenseSchemeByProj U X π`.
8. **`exists_discrete_localMax_tendsto`**: discrete local-maximum extraction lemma — if `u_k ∘ π_k → u` locally uniformly on `U`, `u - φ` has a strict maximum on `Metric.closedBall y r₀ ⊆ U` at `y`, and `X_k` is locally finite and dense via `π_k`, then eventually there exist `x_k ∈ X_k ∩ closedBall y r₀` maximizing `u_k - φ` on `X_k ∩ closedBall y r₀` with `x_k → y` and `u_k x_k - φ x_k → u y - φ y`.
9. **`monotoneScheme_limit_isStaticViscositySolution`** (Theorem 3.16, `thm:monotone approximation`): if `(X_k, M_k)` is locally finite, dense via `π_k`, local, monotone, and consistent for `F(x, u, Du) = 0` in open `U ⊆ ℝⁿ`, `u_k` solves `M_k u_k = 0` on `X_k ∩ U`, and `u_k ∘ π_k → u` locally uniformly in `U` with `u` continuous on `U`, then `IsStaticViscositySolution U F u`.

### Library reuse

- Reuses `PDEBase.HamiltonJacobi.StaticViscosity` (`IsStaticViscositySolution`, `IsStaticViscositySubsolution`, `IsStaticViscositySupersolution`) directly as the conclusion of Theorem 3.16.
- Reuses `PDEBase.HamiltonJacobi.FrechetTouching` (`mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`, `mem_frechetSubdiff_iff_exists_contDiff_isLocalMin`) to pass between the Fréchet sub/superdifferential definition of `IsStaticViscositySolution` and smooth touching test functions, adding/subtracting `‖x - y‖ ^ 2` to obtain strict local extrema.

## New definitions awaiting owner approval

The following 6 new public definitions were introduced in `NumericsBase.Schemes` (see `docs/proposals/TRAN-MONOTONE-SCHEMES.md`):

- `NumericsBase.Schemes.IsLocallyFiniteSet`
- `NumericsBase.Schemes.IsDenseScheme`
- `NumericsBase.Schemes.IsDenseSchemeByProj`
- `NumericsBase.Schemes.IsLocalScheme`
- `NumericsBase.Schemes.IsMonotoneScheme`
- `NumericsBase.Schemes.IsConsistentScheme`

## Findings and misprints

1. **Operator codomain misprint (`chapter3-HJ.tex`, line 818):** The text prints `M_k : ℝ^{X_k} → ℝ` where `M_k : ℝ^{X_k} → ℝ^{X_k}` is meant, as immediately used in `M_k u(x)` (lines 833, 841, 849, 864). Formalized with codomain `EuclideanSpace ℝ (Fin n) → ℝ` (i.e., `M : ℕ → (E → ℝ) → E → ℝ`).
2. **Projection condition `∀ x ∈ X_k ∩ U, π_k x = x` (`chapter3-HJ.tex`, lines 825–831, 856–867):** In Theorem 3.16, the convergence hypothesis `u_k ∘ π_k → u` locally uniformly in `U` does not control the values of `u_k` on `(X_k ∩ U) \ range(π_k)` unless `π_k` fixes `X_k ∩ U`. Counterexample without this condition: take `U = ℝ`, `X_k = (1/k) ℤ`, let `π_k` send every `x ∈ ℝ` to the nearest even multiple of `1/k` (so `|π_k x - x| ≤ 1/k → 0`), and set `u_k(x) = 0` on even multiples of `1/k` and `u_k(x) = 1000` on odd multiples of `1/k`. Then `u_k ∘ π_k ≡ 0` uniformly on `ℝ`, yet `u_k` does not converge to `0` on `X_k` and discrete local maxima of `u_k - φ` lie on odd points where `u_k = 1000`. Requiring `∀ x ∈ X_k ∩ U, π_k x = x` in `IsDenseSchemeByProj` fixes this gap while preserving exact equivalence with `IsDenseScheme` (`isDenseScheme_iff_isDenseSchemeByProj`).
3. **Touching from above (`chapter3-HJ.tex`, line 841):** Not explicitly defined in §3.4; formalized as `u x = v x ∧ ∀ y ∈ X k, v y ≤ u y` (global on `X k`, matching the Barles–Souganidis monotonicity convention and combined with `IsLocalScheme` in Theorem 3.16).
4. **Positivity of locality radii (`chapter3-HJ.tex`, lines 832–837):** `IsLocalScheme` requires `∀ k, 0 < ε k` so that `x ∈ Metric.ball x (ε k)`.

## Verification

- `lake build NumericsBase.Schemes.MonotoneSchemes`: succeeded with 0 errors and 0 style warnings (only the standard `imports Mathlib` module-system notice).
- `lake exe check_axioms NumericsBase.Schemes.MonotoneSchemes`:
  `check_axioms: OK (74 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (22648 declarations in 1027 modules), in 253 s`
  - `check_axioms: OK (17935 declarations)`
  - `coherence: 986 notes, 0 problems`
