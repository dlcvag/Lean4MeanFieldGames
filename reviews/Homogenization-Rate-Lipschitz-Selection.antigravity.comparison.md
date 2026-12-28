# Fidelity Audit Comparison: Homogenization-Rate-Lipschitz-Selection

- **Note:** `Homogenization-Rate-Lipschitz-Selection` (`vault/PDEBase/HamiltonJacobi/Homogenization-Rate-Lipschitz-Selection.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.homogenization_rate_sqrt_of_lipschitz_selection`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/HomogenizationRate.lean` (lines 74–96) and `.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, `lean/PDEBase/Spec/HamiltonJacobi/HomogenizationRate.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Fingerprint:** `d3bd6db8e6cf3c274614079155e47d24b0e3d69dadf440bf076daef4379091e3`
- **Source:** `literature/books/Tran2021/chapter-periodic.tex`, Section 4.7.2, condition `eq:Lipschitz selection of cell problems` (lines 2607–2612) and Theorem 4.40 (`thm:CDI rate improvement`, lines 2618–2629; proof lines 2632–2713).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises from source

In `literature/books/Tran2021/chapter-periodic.tex` (Section 4.7.2, lines 2607–2629):
- Dimension `n`, Hamiltonian `H ∈ C¹(ℝⁿ × ℝⁿ)` satisfying `(H periodic)` and `(H coercive)`, with effective Hamiltonian `H̄`.
- Assume `eq:Lipschitz selection of cell problems`: for each `p ∈ ℝⁿ` one can pick a continuous `ℤⁿ`-periodic viscosity solution `v(y, p)` of the cell problem `H(y, p + Dv) = H̄(p)` in `𝕋ⁿ` such that `p ↦ v(·, p)` is Lipschitz (uniformly in `y ∈ 𝕋ⁿ`, i.e., `|v(y, p) - v(y, q)| ≤ L |p - q|` as used in lines 2655 and 2676).
- Initial condition `u₀ ∈ BUC(ℝⁿ) ∩ Lip(ℝⁿ)`.
- For `ε > 0`, `u^ε` is the unique viscosity solution of `u^ε_t + H(x/ε, Du^ε) = 0` in `ℝⁿ × (0, ∞)` with `u^ε(x, 0) = u₀(x)`, and `u` is the unique viscosity solution of `u_t + H̄(Du) = 0` in `ℝⁿ × (0, ∞)` with `u(x, 0) = u₀(x)` (both bounded and Lipschitz on every strip `[0, T] × ℝⁿ`).
- Conclusion: for each `T > 0`, there exists `C > 0` dependent on `H`, `u₀`, `T` (and the Lipschitz selection constant) such that `‖u^ε - u‖_{L^∞(ℝⁿ × [0, T])} ≤ C ε^{1/2}` for all `ε > 0`.

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Spatial dimension `n` of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian `H(y, p)`. |
| `hH.continuous : Continuous (Function.uncurry H)` | source | Continuity of `H` (`IsPeriodicCoerciveHamiltonian`). |
| `hH.periodic` | source | `ℤⁿ`-periodicity of `H` in `y` (`(H periodic)`). |
| `hH.coercive` | source | Uniform coercivity of `H` in `p` (`(H coercive)`). |
| `(hC1 : ContDiff ℝ 1 (Function.uncurry H))` | source | `H ∈ C¹(ℝⁿ × ℝⁿ)` (`chapter-periodic.tex:2619`). |
| `{v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Cell-problem selection `(y, p) ↦ v y p` (`eq:Lipschitz selection of cell problems`, lines 2607–2611). |
| `{L : ℝ}` | source | Lipschitz constant for `p ↦ v(·, p)`. |
| `(hv_cont : ∀ p, Continuous (fun y => v y p))` | source | Continuity of each cell corrector `v(·, p)` (`v(·, p) ∈ Lip(𝕋ⁿ)`). |
| `(hv_per : ∀ p, IsPeriodic (fun y => v y p))` | source | `ℤⁿ`-periodicity of `v(·, p)` in `y`. |
| `(hv_cell : ∀ p, IsCellSolution H p (effectiveHamiltonian hH p) (fun y => v y p))` | source | Each `v(·, p)` is a viscosity solution of `(E-p)`. |
| `(hv_lip : ∀ y p q, abs (v y p - v y q) ≤ L * ‖p - q‖)` | source | Uniform-norm Lipschitz continuity of `p ↦ v(·, p)`, matching the exact bound `|v(ξ, p) - v(ξ, q)| ≤ C |p - q|` used in lines 2655 and 2676. |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Initial datum `u₀`. |
| `(hu₀b : Bornology.IsBounded (Set.range u₀))` | source | Boundedness of `u₀` (`BUC(ℝⁿ)` boundedness). |
| `{K : ℝ≥0}` | source | Lipschitz constant parameter of `u₀`. |
| `(hu₀L : LipschitzWith K u₀)` | source | `u₀ ∈ Lip(ℝⁿ)` (which together with `hu₀b` matches `u₀ ∈ BUC(ℝⁿ) ∩ Lip(ℝⁿ)`). |
| `{uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | source | Oscillating solutions `u^ε(t, x)` for `ε > 0`. |
| `{u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | source | Effective solution `u(t, x)`. |
| `(hsol : ∀ ε > 0, IsViscositySolution (Ioi 0) ... (uE ε))` | source | Viscosity sub- and supersolution property of `u^ε` for `∂ₜ u + H(x/ε, Du) = 0` on `(0, ∞) × ℝⁿ`, matching `Viscosity.lean` (`InnerProductSpace.toDual`). |
| `(hinit : ∀ ε > 0, ∀ x, uE ε (0, x) = u₀ x)` | source | Initial condition `u^ε(0, x) = u₀(x)`. |
| `(hstrip : ∀ ε > 0, IsBoundedLipschitzOnStrips (uE ε))` | source | Uniqueness and strip-regularity class of `u^ε`. |
| `(hu : IsViscositySolution (Ioi 0) ... u)` | source | Viscosity sub- and supersolution property of `u` for `∂ₜ u + H̄(Du) = 0` on `(0, ∞) × ℝⁿ`. |
| `(hu_init : ∀ x, u (0, x) = u₀ x)` | source | Initial condition `u(0, x) = u₀(x)`. |
| `(hu_strip : IsBoundedLipschitzOnStrips u)` | source | Uniqueness and strip-regularity class of `u`. |
| `{T : ℝ}` | source | Time horizon `T` (`chapter-periodic.tex:2625`). |
| `(hT : 0 < T)` | source | `T > 0`. |

## Quantifier order, constants, and mathematical details

1. **Quantifiers and constants/witnesses:**
   - `∃ C : ℝ` is chosen after `H, v, L, u₀, uE, u, T` and **before** `ε > 0`, `t ∈ [0, T]`, and `x ∈ ℝⁿ`, matching line 2625 (`C > 0` independent of `ε, t, x`, depending only on `H`, `u₀`, `T`, and the Lipschitz selection constant). Requiring `C` nonnegative (`C > 0` via `max C 1`) is equivalent since `|uE ε (t, x) - u (t, x)| ≥ 0`.
   - `hv_lip` uses the uniform norm `sup_y |v y p - v y q| ≤ L ‖p - q‖` (`L ≥ 0` follows automatically when `n ≥ 1` and `p ≠ q`), which is the exact norm required in lines 2655 and 2676 of Tran's proof (`|v(ξ, p) - v(ξ, q)| ≤ C |p - q|`).

2. **Exponent, endpoints, and junk values:**
   - Real exponent `ε ^ ((1 : ℝ) / 2)` with `0 < ε` avoids integer division (`1 / 2 = 0`) or negative-base `rpow` junk. Bound holds for `ε ≥ 1` as well via the `ε`-independent a priori time-Lipschitz bound.
   - Domain `(0, ∞)` (`Ioi 0`) is open in time, so `IsViscositySolution` matches Evans / Tran identically.

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Satisfiable (take `H(y, p) = ‖p‖ ^ 2`, `v = 0`, `L = 0`, `u₀ = 0`, `uE ε = u = 0`, `C = 0`; also non-trivial for any `x`-independent `H ∈ C¹` with `v = 0`). Holds cleanly at `n = 0` (`uE ε = u`).
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Homogenization-Rate-Lipschitz-Selection.md` (`## Statement`, `## Proof idea`, `## Fidelity`) matches `homogenization_rate_sqrt_of_lipschitz_selection` accurately.
- **Readability:** Clear, idiomatic Lean using `ContDiff ℝ 1`, `IsCellSolution`, `LipschitzWith`, and `IsBoundedLipschitzOnStrips`.
- **Coherence:** `python3 tools/mfg.py coherence` passed (`1421 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
