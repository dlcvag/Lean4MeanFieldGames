# Report: `TAUCETI-DIRICHLET-SPECTRUM-INTERFACE`

## Summary of results and verdicts

| Evans §§6.2 & 6.5 result / clause | Interface declaration (`PDEBase.Elliptic.*`) | Upstream (`TauCeti.PDE.*`) | Verdict |
|---|---|---|---|
| §6.2 Definition (p. 323) / §6.5 eq. (1) (p. 354), integral eigenvalue form | `isDirichletEigenvalue_iff_setIntegral` | `isDirichletEigenvalue_iff_setIntegral` | **more general** (arbitrary open `Ω`, any additive Haar measure `μ`, any coefficients) |
| §6.2 Definition (p. 323), homogeneous shifted-equation equivalence | `isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const` | `isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const` | **same** |
| §6.2 Theorem 5(i) (p. 323), solvability away from eigenvalues (`¬ IsDirichletEigenvalue → ∃!`) | `existsUnique_isWeakSolutionDirichlet_sub_const_of_not_isDirichletEigenvalue` | `existsUnique_isWeakSolutionDirichlet_sub_const_of_not_isDirichletEigenvalue` | **narrower** (assumes coercive base form; gives sufficiency `¬ IsDirichletEigenvalue → ∃!` only, without converse `iff` or countability of `Σ`) |
| §6.2 Theorem 5(i)–(ii) (p. 323), countability of `Σ`, full `iff`, and `λₖ → +∞` | — | — | **absent** |
| §6.5.1 Theorem 1 Proof Step 1 (p. 355), compactness of `S` | `isCompactOperator_dirichletSolutionOperator` | `isCompactOperator_dirichletSolutionOperator` | **more general** (bounded coercive form on bounded open `Ω`, no symmetry/smoothness/connectedness) |
| §6.5.1 Theorem 1 Proof Step 2 (pp. 355–356), symmetry of `S` | `isSymmetric_dirichletSolutionOperator` | `isSymmetric_dirichletSolutionOperator` | **more general** (any coercive symmetric energy form, no `C^∞` or connectedness needed) |
| §6.5.1 Theorem 1 Proof Step 3 (p. 356), positivity of `S` | `inner_dirichletSolutionOperator_self_nonneg` | `inner_dirichletSolutionOperator_self_nonneg` | **more general** (coercivity only) |
| §6.5.1 Theorem 1 Proof Step 3 (p. 356), reciprocal spectrum `κ ↔ κ⁻¹` | `isDirichletEigenvalue_iff_hasEigenvalue` | `isDirichletEigenvalue_iff_hasEigenvalue` | **more general** (no boundedness or symmetry required) |
| §6.5.1 Theorem 1(i) (p. 355), eigenvalues are real | — | — | **absent** for PDE (`IsDirichletEigenvalue` types `κ : ℝ`); Mathlib has abstract `LinearMap.IsSymmetric.conj_eigenvalue_eq_self` |
| §6.5.1 Theorem 1(ii) (p. 355), positivity of Dirichlet eigenvalues | `pos_of_isDirichletEigenvalue` | `pos_of_isDirichletEigenvalue` | **more general** (coercivity only; no boundedness, connectedness, or symmetry) |
| §6.5.1 Theorem 1(ii) (p. 355), finite multiplicity of nonzero eigenspaces | `finiteDimensional_eigenspace_dirichletSolutionOperator` | `finiteDimensional_eigenspace_dirichletSolutionOperator` | **more general** (bounded coercive form on bounded open `Ω`, no symmetry/smoothness, via `S` at `ν = κ⁻¹ ≠ 0`) |
| §6.5.1 Theorem 1(ii) (p. 355), infinite sequence `0 < λ₁ ≤ λ₂ ≤ … → ∞` | — | — | **absent** |
| §6.5.1 Theorem 1(iii) (p. 355), orthonormal basis of eigenfunctions in `L²(Ω)` | `exists_hilbertBasis_forall_isDirichletEigenvalue` | `exists_hilbertBasis_forall_isDirichletEigenvalue` | **narrower** / **more general** (indexed by `s : Set (L²)` rather than `ℕ` paired with `λₖ → ∞`, omits `C^∞` regularity; conversely drops smoothness/connectedness and includes the `HasSum` expansion of `S`) |
| §6.5.1 Theorem 1(iii) remark (p. 355), `w_k ∈ C^∞(U)` / `C^∞(Ū)` | — | — | **absent** |
| §6.5.1 Theorem 2(ii) (p. 356), attainment of `firstDirichletEigenvalue` | `isDirichletEigenvalue_first` | `TauCeti.PDE.isDirichletEigenvalue_first` | **narrower** (attains `firstDirichletEigenvalue` by a nonzero `H¹₀` eigenfunction without positivity `w₁ > 0`; conversely drops smoothness/connectedness) |
| §6.5.1 Theorem 2(ii) (p. 356), positivity `w₁ > 0` of principal eigenfunction | — | — | **absent** |
| §6.5.1 Definition (p. 356), positivity of `firstDirichletEigenvalue` | `firstDirichletEigenvalue_pos` | `firstDirichletEigenvalue_pos` | **more general** |
| §6.5.1 Theorem 1(ii) & Definition (pp. 355–356), minimality of `firstDirichletEigenvalue` | `firstDirichletEigenvalue_le` | `firstDirichletEigenvalue_le` | **more general** |
| §6.5.1 Theorem 2(i) (p. 356), Poincaré inequality `λ₁ ‖u‖²_{L²} ≤ B[u, u]` | `firstDirichletEigenvalue_mul_norm_value_sq_le` | `firstDirichletEigenvalue_mul_norm_value_sq_le` | **more general** (no boundedness or nonemptiness of `Ω`) |
| §6.5.1 Theorem 2(i) & Remark (ii) (pp. 356–357), Rayleigh quotient minimum | `isLeast_rayleighQuotient_firstDirichletEigenvalue` | `isLeast_rayleighQuotient_firstDirichletEigenvalue` | **more general** (homogeneous Rayleigh quotient over `L²`-nonzero `H¹₀(Ω)`, bounded coercive symmetric form, no smoothness/connectedness) |
| §6.5.1 Theorem 2(i) (p. 356), optimal Poincaré constant `IsGreatest` | `isGreatest_firstDirichletEigenvalue` | `isGreatest_firstDirichletEigenvalue` | **more general** (no boundedness of `Ω`) |
| §6.5.1 Theorem 2(iii) & Remark (i) (pp. 356–357), simplicity of `λ₁` (`λ₁ < λ₂`) | — | — | **absent** |

## TauCeti modules imported

- `TauCeti.Analysis.PDE.Spectrum.Basic` (plus `PDEBase.Interface.DirichletProblem`, which re-exports `energyIntegrand`, `energyFormH1`, `energyFormH1L0`, and `IsWeakSolutionDirichlet`)

## New definitions (`abbrev`s requiring owner approval)

- `PDEBase.Elliptic.dirichletSolutionOperator` ← `TauCeti.PDE.dirichletSolutionOperator`
- `PDEBase.Elliptic.IsDirichletEigenvalue` ← `TauCeti.PDE.IsDirichletEigenvalue`
- `PDEBase.Elliptic.firstDirichletEigenvalue` ← `TauCeti.PDE.firstDirichletEigenvalue`

Note: no Rayleigh quotient `def`/`abbrev` exists upstream in TauCeti; `isLeast_rayleighQuotient_firstDirichletEigenvalue` writes the quotient inline as `energyFormH1 a b c u u / ‖TauCeti.W1p.value u‖ ^ 2`.

## Readability and gaps

- **Readability:** Every statement is typed over TauCeti's Sobolev spaces `TauCeti.W1p mu Omega 2` and `TauCeti.W1p0 mu Omega 2` and `energyFormH1` / `energyFormH1L0` from `PDEBase.Interface.DirichletProblem`. Unfolding `TauCeti.W1p`, `TauCeti.W1p0`, `energyIntegrand`, `energyFormH1`, `energyFormH1L0`, `IsWeakSolutionDirichlet`, `dirichletSolutionOperator`, `IsDirichletEigenvalue`, and `firstDirichletEigenvalue` is needed to compare directly with Evans §§6.2 and 6.5.
- **Searched and confirmed absent:** Searched `TauCeti/Analysis/PDE/Spectrum/Basic.lean`, `Spectrum/Interval.lean`, `InnerProductSpace/Variational/Spectrum.lean`, `InnerProductSpace/Variational/Rayleigh.lean`, `InnerProductSpace/Spectrum.lean`, `Normed/Operator/Compact/`, `PDE/MaximumPrinciple/`, `PDE/Regularity/`, and Mathlib (`InnerProductSpace/Spectrum.lean`, `InnerProductSpace/Rayleigh.lean`). Absent from both TauCeti and Mathlib:
  - Countability of `Σ`, full `iff` in §6.2 Theorem 5(i), and infinite nondecreasing enumeration `0 < λ₁ ≤ λ₂ ≤ … → +∞` (§6.2 Theorem 5(i)–(ii), §6.5.1 Theorem 1(ii)).
  - Complex-operator formulation giving reality of PDE eigenvalues (Evans §6.5.1 Theorem 1(i); TauCeti fixes `κ : ℝ`, while Mathlib has abstract `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`).
  - Smoothness `wₖ ∈ C^∞(U)` / `C^∞(Ū)` of Dirichlet eigenfunctions (Evans §6.5.1 Theorem 1(iii) remark).
  - Strict positivity `w₁ > 0` of the principal eigenfunction (Evans §6.5.1 Theorem 2(ii)).
  - Simplicity of the principal eigenvalue / `λ₁ < λ₂` (Evans §6.5.1 Theorem 2(iii) & Remark (i)).

## Checks run

- Proposal signature and note-name check (`docs/proposals/TAUCETI-DIRICHLET-SPECTRUM-INTERFACE.md` vs `lean/PDEBase/Interface/DirichletSpectrum.lean` and `vault/`): 16/16 exact signature matches (`Missing: []`, `Extra: []`, `Mismatched: []`), 0 duplicate names, 0 vault collisions.
- `python3 tools/mfg.py preflight`: exited 0 (`Pre-flight: no problems found`).
- `mfg` static checks (`source_problems`, `import_problems`, `structure_problems`, `trusted_layer_problems`): all returned `[]`.
- `python3 tools/mfg.py with-slot --light --purpose "Verify DirichletSpectrum" -- sh -c 'lake build PDEBase.Interface.DirichletSpectrum check_axioms && lake exe check_axioms PDEBase.Interface.DirichletSpectrum'`: exited 0 (`Build completed successfully (9127 jobs)`, zero tactic/linter warnings on `DirichletSpectrum.lean`, `check_axioms: OK (61 declarations)`).
- Full `python3 tools/mfg.py check` is deferred to landing because it rebuilds the full repository and paper packages and refreshes generated files outside `allowed_paths`.

## Uncertainties

- None.
