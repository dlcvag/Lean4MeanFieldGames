# Fidelity Audit Comparison: Backward-Characteristic-Rate

- **Note:** `Backward-Characteristic-Rate` (`vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean` (lines 44–56)
- **Specs:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`, `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Fingerprint:** `44a01f543e494e7836633aa6a605564ddc2e93f6ecf80e3982762844e46e11bd`
- **Source:** `literature/books/Tran2021/chapter-convextorus.tex`, Theorem 6.17 (`thm: quantitative large time average of backward characteristics`, lines 845–854; proof lines 857–880), condition `(eq: H Tonelli)` (lines 629–635), chapter standing conditions (lines 19–23); `docs/SPEC_CHANGES.md` (13 December 2026).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

Verdict: PASS
Rechecked on 13 December 2026 (following commit `02dc1dc6c` on `fix/tran-objections-b` and `docs/SPEC_CHANGES.md` of 13 December 2026): the quantifier-scope defect of the earlier FAIL at `14e935b0` has been fixed. `∃ C : ℝ` now precedes `v`, `x`, `ξ`, and `t`, matching Tran's `C = C(p) > 0 depending on H, H̄, p`, and `vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate.md` (both `## Statement` and `## Fidelity`) matches the updated challenge verbatim.

## Premises from source

In `literature/books/Tran2021/chapter-convextorus.tex` (lines 845–854), Theorem 6.17 states:
- Assume `(eq: H Tonelli)` (`H ∈ C²(𝕋ⁿ × ℝⁿ)` and `θ I_n ≤ D²ₚₚ H(y, p) ≤ θ⁻¹ I_n` for some `θ > 0`) together with the chapter standing conditions on `H` (continuity, `ℤⁿ`-periodicity in `y`, coercivity in `p`).
- Fix `p ∈ ℝⁿ`, and assume the effective Hamiltonian `H̄` is twice differentiable at `p` (in the Alexandrov second-order Taylor expansion sense invoked at line 840).
- Then there exists a constant `C = C(p) > 0` depending only on `H, H̄, p` (independent of `v`, `x`, `ξ`, and `t`) such that for every solution `v ∈ Lip(𝕋ⁿ)` to the cell problem `(eq:E-p)`, every starting point `x ∈ 𝕋ⁿ`, every backward characteristic `ξ` of `v` starting from `x`, and all `t < 0`,
  `‖(ξ(t) - ξ(0)) / t - D H̄(p)‖ ≤ C / sqrt (-t)`
  (correcting the book's printed `ξ(t)/t`, which fails as `t → 0⁻` when `ξ(0) ≠ 0`, logged in `paper_registry/misprints/Tran2021.md` row 50).

## Binder-by-binder and hypothesis comparison

Every binder, hypothesis, conclusion quantifier, and field of `IsPeriodicCoerciveHamiltonian` and `IsTonelliHamiltonian` in `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder` (`Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean:44-56`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Dimension of ambient Euclidean space `ℝⁿ` and torus `𝕋ⁿ`. |
| `{θ : ℝ}` | source | Uniform ellipticity / convexity constant `θ` in `(eq: H Tonelli)`. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian `H(y, q)`. |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | standing | Standing continuity of `H` (also implied by `hT.contDiff`). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ k y p, H (y + k) p = H y p` | source | `ℤⁿ`-periodicity of `H` in `y` (`𝕋ⁿ × ℝⁿ` in `eq: H Tonelli`). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M, ∃ R, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | standing | Standing coercivity of `H` (also implied by `hT` and `hH.periodic`). |
| `(hT : IsTonelliHamiltonian H θ)` — field `theta_pos : 0 < θ` | source | `θ > 0` in `(eq: H Tonelli)`. |
| `(hT : IsTonelliHamiltonian H θ)` — field `contDiff : ContDiff ℝ 2 (Function.uncurry H)` | source | `H ∈ C²` jointly in `(y, p)` (`eq: H Tonelli`, line 632). |
| `(hT : IsTonelliHamiltonian H θ)` — field `hessian_lower : ∀ y p w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H y)) p w w` | source | Lower bound `θ I_n ≤ D²ₚₚ H(y, p)` (`eq: H Tonelli`, line 633). |
| `(hT : IsTonelliHamiltonian H θ)` — field `hessian_upper : ∀ y p w, fderiv ℝ (fderiv ℝ (H y)) p w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | Upper bound `D²ₚₚ H(y, p) ≤ θ⁻¹ I_n` (`eq: H Tonelli`, line 633). |
| `{p : EuclideanSpace ℝ (Fin n)}` | source | Fixed momentum `p ∈ ℝⁿ`. |
| `{g : EuclideanSpace ℝ (Fin n)}` | source | Gradient `D H̄(p)` in the second-order Taylor expansion `h2` at `p`. |
| `{A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}` | source | Continuous bilinear Hessian form `D² H̄(p)` in the second-order Taylor expansion `h2` at `p`. |
| `(h2 : (fun q => effectiveHamiltonian hH q - effectiveHamiltonian hH p - ⟪g, q - p⟫ - (1 / 2) * A (q - p) (q - p)) =o[𝓝 p] (fun q => ‖q - p‖ ^ 2))` | source | Twice differentiability of `H̄` at `p` in the Alexandrov Peano-expansion sense (lines 840, 847). |
| `v : EuclideanSpace ℝ (Fin n) → ℝ`, `Continuous v`, `IsPeriodic v`, `IsCellSolution H p (effectiveHamiltonian hH p) v` (inside `∃ C`) | source | Universally quantified inside `∃ C`: any continuous periodic viscosity solution of `(eq:E-p)` (automatically Lipschitz by coercivity). |
| `x : EuclideanSpace ℝ (Fin n)`, `ξ : ℝ → EuclideanSpace ℝ (Fin n)`, `IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ` (inside `∃ C`) | source | Universally quantified inside `∃ C`: any starting point `x` and backward characteristic `ξ` of `v` from `x` at level `H̄(p)`. |
| `t : ℝ`, `t < 0` (inside `∃ C`) | source | All negative times `t < 0` (line 852). |

No `excess` hypotheses appear in the statement.

## Constants, witnesses, and comparison with source

- **Constants and witness dependencies:** `∃ C : ℝ` is quantified before `v`, `x`, `ξ`, and `t`, so `C` may depend only on `n`, `θ`, `H`, `p`, `g`, and `A` (where `g` and the symmetric part of `A` are determined by `H̄` and `p`, and `H̄` is determined by `H`). This matches Tran's `C = C(p) > 0 depending on H, H̄, p` (line 850) exactly. The bound is true uniformly in `(v, x, ξ)` because `hH` gives a uniform Lipschitz and oscillation bound on all periodic cell solutions `v`, and `hT` with calibration gives a uniform velocity bound on `ξ'` for `-1 ≤ t < 0` as well as the `|t|^{-1/2}` estimate for `t < -1`.
- **Misprint (`row 50` of `paper_registry/misprints/Tran2021.md`):** Replacing `ξ(t)/t` by `t⁻¹ • (ξ t - ξ 0)` is properly documented in `## Fidelity` item 2 and the challenge docstring, matching Tran's proof (`chapter-convextorus.tex:862-875`).
- **Note against Lean:** `vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate.md` (`summary`, `## Statement`, `## Proof idea`, `## Fidelity`) matches `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean:44-56` verbatim.
- **Vacuity and junk values:** Non-vacuous (`H(y, q) = (1 / 2) * ‖q‖ ^ 2`, `θ = 1`, `H̄(q) = (1 / 2) * ‖q‖ ^ 2`, `g = p`, `A u w = ⟪u, w⟫`, `v = 0`, `ξ(t) = x + t • p`, `C = 0`). For `t < 0`, `-t > 0`, so `Real.sqrt (-t) > 0` and `t⁻¹` is non-degenerate. `IsBackwardCharacteristic` carries both `BddAbove` and `IntervalIntegrable`, so no junk values enter.
- **Challenge configuration and mechanical warnings:** Listed in `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.json` with standard `permitted_axioms`; `python3 tools/mfg.py coherence` reports `1517 notes, 0 problems` with zero mechanical warnings.

Verdict: PASS
