# Fidelity Audit Comparison: Homogenization-Rate-Cube-Root

Rechecked on 13 December 2026; the statement is unchanged. (The earlier editorial typo in Proof idea has been fixed to θ = β = 1/3.)

- **Note:** `Homogenization-Rate-Cube-Root` (`vault/PDEBase/HamiltonJacobi/Homogenization-Rate-Cube-Root.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.homogenization_rate_cube_root`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/HomogenizationRate.lean` (lines 44–62) and `.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, `lean/PDEBase/Spec/HamiltonJacobi/HomogenizationRate.lean`
- **Fingerprint:** `f4616f1a3b93dd61b1dd384a2f048cbc4ec0338928ceb49938737b936a0d59f1`
- **Source:** `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.37 (`thm:CDI rate`, statement lines 2386–2408; a priori reduction lines 2409–2424; proof lines 2493–2576).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises from source

In `literature/books/Tran2021/chapter-periodic.tex` (Theorem 4.37, lines 2386–2408):
- Dimension `n`, Hamiltonian `H ∈ C¹(ℝⁿ × ℝⁿ)` satisfying `(H periodic)` (`ℤⁿ`-periodic in `y`) and `(H coercive)` (`H(y, p) → +∞` as `|p| → ∞` uniformly in `y`), with effective Hamiltonian `H̄`.
- Initial condition `u₀ ∈ BUC(ℝⁿ) ∩ Lip(ℝⁿ)`.
- For each `ε > 0`, `u^ε` is the unique viscosity solution of `u^ε_t + H(x/ε, Du^ε) = 0` in `ℝⁿ × (0, ∞)` with `u^ε(x, 0) = u₀(x)`, and `u` is the unique viscosity solution of `u_t + H̄(Du) = 0` in `ℝⁿ × (0, ∞)` with `u(x, 0) = u₀(x)` (both belonging to the bounded Lipschitz class `BUC(ℝⁿ × [0, T]) ∩ Lip(ℝⁿ × [0, T])` on every strip `[0, T]` per lines 2410–2416).
- Conclusion: for each `T > 0`, there exists a constant `C > 0` dependent only on `H`, `u₀`, and `T` such that `‖u^ε - u‖_{L^∞(ℝⁿ × [0, T])} ≤ C ε^{1/3}` for all `ε > 0`.

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Spatial dimension `n` of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian `H(y, p)`. |
| `hH.continuous : Continuous (Function.uncurry H)` | source | Continuity of `H` (`IsPeriodicCoerciveHamiltonian`; implied by `hC1` and Chapter 4 standing conditions). |
| `hH.periodic` | source | `ℤⁿ`-periodicity of `H` in `y` (`(H periodic)`). |
| `hH.coercive` | source | Uniform coercivity of `H` in `p` (`(H coercive)`). |
| `(hC1 : ContDiff ℝ 1 (Function.uncurry H))` | source | `H ∈ C¹(ℝⁿ × ℝⁿ)` (`chapter-periodic.tex:2387`). |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Initial datum `u₀`. |
| `(hu₀b : Bornology.IsBounded (Set.range u₀))` | source | Boundedness of `u₀` (`BUC(ℝⁿ)` boundedness). |
| `{K : ℝ≥0}` | source | Global Lipschitz constant parameter of `u₀`. |
| `(hu₀L : LipschitzWith K u₀)` | source | `u₀ ∈ Lip(ℝⁿ)` (implies uniform continuity, so `hu₀b` + `hu₀L` matches `u₀ ∈ BUC(ℝⁿ) ∩ Lip(ℝⁿ)`). |
| `{uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | source | Family `ε ↦ u^ε(t, x)` (totalized on `ℝ × (ℝ × ℝⁿ)`). |
| `{u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | source | Effective solution `u(t, x)` (totalized on `ℝ × ℝⁿ`). |
| `(hsol : ∀ ε > 0, IsViscositySolution (Ioi 0) ... (uE ε))` | source | Viscosity sub- and supersolution property of `u^ε` for `∂ₜ u + H(x/ε, Du) = 0` on `(0, ∞) × ℝⁿ`, turning `D_x φ` into a vector via Riesz isomorphism (`InnerProductSpace.toDual`). |
| `(hinit : ∀ ε > 0, ∀ x, uE ε (0, x) = u₀ x)` | source | Initial data `u^ε(0, x) = u₀(x)`. |
| `(hstrip : ∀ ε > 0, IsBoundedLipschitzOnStrips (uE ε))` | source | Uniqueness and regularity class (`BUC ∩ Lip` on every `[0, T] × ℝⁿ`) identifying `u^ε` as the unique viscosity solution (`chapter-periodic.tex:2410–2416`). |
| `(hu : IsViscositySolution (Ioi 0) ... u)` | source | Viscosity sub- and supersolution property of `u` for `∂ₜ u + H̄(Du) = 0` on `(0, ∞) × ℝⁿ`. |
| `(hu_init : ∀ x, u (0, x) = u₀ x)` | source | Initial data `u(0, x) = u₀(x)`. |
| `(hu_strip : IsBoundedLipschitzOnStrips u)` | source | Uniqueness and regularity class identifying `u` as the unique viscosity solution. |
| `{T : ℝ}` | source | Time horizon `T` (`chapter-periodic.tex:2404`). |
| `(hT : 0 < T)` | source | `T > 0`. |

## Quantifier order, constants, and mathematical details

1. **Quantifiers and constants/witnesses:**
   - `∃ C : ℝ` is chosen after `H, u₀, uE, u, T` and **before** `ε > 0`, `t ∈ [0, T]`, and `x ∈ ℝⁿ`. Because `uE ε` and `u` are uniquely determined by `(H, u₀)` in the `IsBoundedLipschitzOnStrips` class, `C` depends only on `H`, `u₀`, and `T`, matching `chapter-periodic.tex:2404`. Requiring `C` nonnegative (`C > 0` up to `max C 1`) is automatic since the left-hand side `|uE ε (t, x) - u (t, x)| ≥ 0` and `ε ^ (1 / 3) > 0`.
   - `∀ ε > 0`: matches "for each `ε > 0`" / all `ε > 0`; for `ε ≥ 1` the bound holds automatically from the `ε`-independent a priori Lipschitz bound `|u^ε(t, x) - u(t, x)| ≤ 2 C₀ T ≤ 2 C₀ T ε^{1/3}`.

2. **Exponent, endpoints, and `IsViscositySolution` conventions:**
   - `ε ^ ((1 : ℝ) / 3)` uses real division (`(1 : ℝ) / 3`) and positive base `0 < ε`, avoiding integer division `0` or negative-base `rpow` junk.
   - Domain `(0, ∞)` (`Ioi 0`) is open in time, so `IsViscositySolution` agrees exactly with Evans / Tran's ambient viscosity solution definition (`Viscosity.lean:17-19`). Space-time ordering `(t, x)` is consistent across `hsol`, `hinit`, `hstrip`, `hu`, `hu_init`, `hu_strip`, and the conclusion.

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Satisfiable (take `H(y, p) = ‖p‖ ^ 2`, `u₀ = 0`, `uE ε = 0`, `u = 0`, `C = 0`; also non-trivial for any `H, u₀` satisfying the hypotheses by Perron/comparison). Holds cleanly even at `n = 0` (`uE ε = u`).
- **Junk values:** None — `0 < ε`, `(1 : ℝ) / 3`, and `uE, u` depend only on `[0, ∞) × ℝⁿ`.
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Homogenization-Rate-Cube-Root.md` (`## Statement` and `## Fidelity`) matches `homogenization_rate_cube_root` accurately.
  *(The earlier editorial typo in `## Proof idea` line 25 has been fixed: it now matches `chapter-periodic.tex:2565` with `θ = β = 1/3`.)*
- **Readability:** Clear, idiomatic Lean using `ContDiff ℝ 1`, `Bornology.IsBounded`, `LipschitzWith`, and `IsBoundedLipschitzOnStrips`.
- **Coherence:** `python3 tools/mfg.py coherence` passed (`1517 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
