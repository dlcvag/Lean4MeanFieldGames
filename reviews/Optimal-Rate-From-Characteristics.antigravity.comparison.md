# Fidelity Audit Comparison: `Optimal-Rate-From-Characteristics`

Rechecked and revised on 13 December 2026 after `PDEBase.HamiltonJacobi.IsBackwardCharacteristic` in `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean` was strengthened with the pointwise finiteness clause `∀ t < 0, BddAbove (range fun q => ⟪q, deriv ξ t⟫ - H (ξ t) q)`.

- **Note:** `Optimal-Rate-From-Characteristics` (`vault/PDEBase/HamiltonJacobi/Optimal-Rate-From-Characteristics.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.upper_rate_of_backwardCharacteristic_rate`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean` (lines 43–66) and `Challenges/PDEBase/HamiltonJacobi/OptimalRate.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, `lean/PDEBase/Spec/HamiltonJacobi/HomogenizationRate.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Fingerprint:** `93ada7b9692ec44ce55cbec42e101303487b7a5a6c79f8a3cb742799570fb7dc`
- **Source:** `literature/books/Tran2021/chapter-convextorus.tex`, Corollary 6.21 (`cor:optimal-rate`, lines 1169–1179), Section 6.4 standing assumptions (lines 921–953), Lemma 6.20 (`lem:rate-connection`, lines 1100–1164).
- **Auditor:** `antigravity` (`antigravity-audit-1`), 2026-12-13

## Premises from source

In `literature/books/Tran2021/chapter-convextorus.tex` (Section 6.4, lines 921–953 and Corollary 6.21, lines 1169–1179):
- Standing Section 6.4 premises: dimension `n`, Hamiltonian `H(y, p)` periodic in `y`, coercive in `p`, and satisfying `eq: H Tonelli` (with uniform convexity constant `θ > 0`), fixed initial datum `u₀ ∈ BUC(ℝⁿ) ∩ Lip(ℝⁿ)`, and unique viscosity solutions `u^ε` (`ε > 0`) of `u^ε_t + H(x/ε, Du^ε) = 0` and `u` of `u_t + H̄(Du) = 0` in `ℝⁿ × (0, ∞)` with `u^ε(·, 0) = u(·, 0) = u₀`.
- Corollary 6.21 hypotheses: `H̄ ∈ C¹(ℝⁿ)`, and there exists `C > 0` independent of `p` such that for every `‖p‖ ≤ ‖Du₀‖_{L^∞(ℝⁿ)}`, there exist a viscosity solution `v_p ∈ Lip(𝕋ⁿ)` of `(E-p)` and a backward characteristic `ξ : (-∞, 0] → ℝⁿ` of `v_p` satisfying `‖(ξ(s) - ξ(0))/s - D H̄(p)‖ ≤ C / (-s)` for all `s < 0`.
- Conclusion: there exists `C' > 0` independent of `ε`, `t`, and `x` such that `u^ε(x, t) ≤ u(x, t) + C' ε` for all `ε > 0` and `(x, t) ∈ ℝⁿ × [0, ∞)`.

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Spatial dimension `n` of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`). |
| `{θ : ℝ}` | standing | Tonelli uniform-convexity parameter `θ` from `eq: H Tonelli` (Section 6.4 lines 922–923). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | standing | Hamiltonian `H(y, p)` (Section 6.4). |
| `hH.continuous : Continuous (Function.uncurry H)` | standing | Continuity of `H` (`IsPeriodicCoerciveHamiltonian`). |
| `hH.periodic` | standing | `ℤⁿ`-periodicity of `H` in `y` (`IsPeriodicCoerciveHamiltonian`). |
| `hH.coercive` | standing | Uniform coercivity of `H` in `p` (`IsPeriodicCoerciveHamiltonian`). |
| `hT.theta_pos : 0 < θ` | standing | `θ > 0` in `eq: H Tonelli` (`IsTonelliHamiltonian`). |
| `hT.contDiff : ContDiff ℝ 2 (Function.uncurry H)` | standing | `H ∈ C²` in `eq: H Tonelli` (`IsTonelliHamiltonian`). |
| `hT.hessian_lower` | standing | `θ ‖w‖² ≤ D²ₚₚ H(y, p)(w, w)` (`IsTonelliHamiltonian`). |
| `hT.hessian_upper` | standing | `D²ₚₚ H(y, p)(w, w) ≤ θ⁻¹ ‖w‖²` (`IsTonelliHamiltonian`). |
| `(hHbar : ContDiff ℝ 1 (effectiveHamiltonian hH))` | source | `H̄ ∈ C¹(ℝⁿ)` (`chapter-convextorus.tex:1170`). |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | standing | Initial datum `u₀` (Section 6.4 lines 935, 951). |
| `(hu₀b : Bornology.IsBounded (Set.range u₀))` | standing | Boundedness part of `u₀ ∈ BUC(ℝⁿ) ∩ Lip(ℝⁿ)`. |
| `{K : ℝ≥0}` | standing | Lipschitz constant `K` of `u₀` (matches `‖Du₀‖_∞`; any valid `K` gives an equivalent theorem). |
| `(hu₀L : LipschitzWith K u₀)` | standing | `u₀ ∈ Lip(ℝⁿ)` (which together with `hu₀b` implies `u₀ ∈ BUC(ℝⁿ) ∩ Lip(ℝⁿ)`). |
| `(hchar : ∃ C, ∀ p, ‖p‖ ≤ K → ∃ v x ξ, Continuous v ∧ IsPeriodic v ∧ IsCellSolution H p (effectiveHamiltonian hH p) v ∧ IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ ∧ ∀ s < 0, ‖s⁻¹ • (ξ s - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ C / (-s))` | source | Quantitative `O(1/(-s))` rate of backward characteristics for every `p` with `‖p‖ ≤ K`, with `C` independent of `p` (`chapter-convextorus.tex:1171–1174`). The newly added `BddAbove` finiteness clause inside `IsBackwardCharacteristic` holds automatically for every curve under `hT : IsTonelliHamiltonian H θ` (since `H(y, q) ≥ H(y, 0) + ⟪D_p H(y, 0), q⟫ + (θ/2) ‖q‖²`), so it adds zero excess assumption. |
| `{uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | standing | Family `ε ↦ u^ε(t, x)` (Section 6.4 lines 928–952). |
| `{u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | standing | Effective solution `u(t, x)` (Section 6.4 lines 936–953). |
| `(hsol : ∀ ε > 0, IsViscositySolution (Ioi 0) ... (uE ε))` | standing | `u^ε` is a viscosity solution of `∂ₜ u + H(x/ε, Du) = 0` on `(0, ∞) × ℝⁿ` (`InnerProductSpace.toDual`). |
| `(hinit : ∀ ε > 0, ∀ x, uE ε (0, x) = u₀ x)` | standing | Initial value `u^ε(0, x) = u₀(x)`. |
| `(hstrip : ∀ ε > 0, IsBoundedLipschitzOnStrips (uE ε))` | standing | Uniqueness and regularity class (`BUC ∩ Lip` on strips `[0, T] × ℝⁿ`) identifying `u^ε`. |
| `(hu : IsViscositySolution (Ioi 0) ... u)` | standing | `u` is a viscosity solution of `∂ₜ u + H̄(Du) = 0` on `(0, ∞) × ℝⁿ`. |
| `(hu_init : ∀ x, u (0, x) = u₀ x)` | standing | Initial value `u(0, x) = u₀(x)`. |
| `(hu_strip : IsBoundedLipschitzOnStrips u)` | standing | Uniqueness and regularity class identifying `u`. |
| `ε > 0`, `t ≥ 0`, `x : EuclideanSpace ℝ (Fin n)` (in conclusion) | source | Universal quantifiers inside `∃ C'` (`chapter-convextorus.tex:1177`). |

## Quantifier order, constants, and mathematical details

1. **Quantifiers and constants/witnesses:**
   - Inside `hchar`, `∃ C : ℝ` precedes `∀ p` (and inside `∀ p` sit `∃ v x ξ`), matching line 1171 (`C` independent of `p`; nonnegativity `0 ≤ C` follows from `0 ≤ ‖...‖` at `p = 0`, `s = -1`).
   - In the conclusion, `∃ C' : ℝ` sits outside `∀ ε > 0, ∀ t ≥ 0, ∀ x`, so `C'` is independent of `ε`, `t`, and `x` (and may depend on `H`, `K`, `u₀`, `uE`, `u`, and `hchar`), matching Corollary 6.21's printed statement (`chapter-convextorus.tex:1169–1179`, which fixes `u₀` and does not assert uniformity over `u₀`, unlike Theorems 6.22 and 6.26). At `t = 0`, `uE ε (0, x) = u₀ x = u (0, x)`, so any `C' ≥ 0` satisfies the bound at `t = 0` as well as `t > 0` (where Lemma 6.20 with `α = 1` gives `t ^ (1 - 1) = 1`).

2. **Strengthened `IsBackwardCharacteristic`, exactness, and freedom from junk values:**
   - `IsBackwardCharacteristic` now requires `∀ t < 0, BddAbove (range fun q => ⟪q, deriv ξ t⟫ - H (ξ t) q)` so that `lagrangianOfHamiltonian H (ξ t) (deriv ξ t)` never evaluates to Mathlib's junk value `0` for an infinite supremum. Under `hT : IsTonelliHamiltonian H θ` (`θ > 0`), uniform convexity in `p` gives `H(y, q) ≥ H(y, 0) + ⟪D_p H(y, 0), q⟫ + (θ / 2) * ‖q‖ ^ 2`, which bounds `⟪q, v⟫ - H(y, q)` above for every `y, v` and all `q ∈ ℝⁿ`. Hence the new clause is automatically satisfied for every curve under `hT` and leaves `hchar` logically equivalent to the original version.
   - Replacing `‖Du₀‖_∞` with any `K : ℝ≥0` satisfying `LipschitzWith K u₀` yields a mathematically equivalent theorem (choosing the minimal Lipschitz constant recovers the book's exact hypothesis, while a larger `K` only requires `hchar` on a larger ball).
   - `hHbar : ContDiff ℝ 1 (effectiveHamiltonian hH)` guarantees `effectiveHamiltonian hH` is continuously differentiable everywhere, so `gradient (effectiveHamiltonian hH) p` is never a junk value.
   - Inside `hchar`, `∀ s < 0` ensures `s ≠ 0` and `-s > 0`, so `s⁻¹` and `C / (-s)` never divide by `0`.

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Satisfiable (take `H(y, q) = (1 / 2) * ‖q‖ ^ 2`, `θ = 1`, `H̄(p) = (1 / 2) * ‖p‖ ^ 2`, `v = 0`, `ξ(s) = s • p`, `C = 0`, `u₀ = 0`, `uE ε = u = 0`, `C' = 0`); also holds at `n = 0`.
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Optimal-Rate-From-Characteristics.md` (`## Statement`, `## Proof idea`, `## Fidelity`) and `vault/PDEBase/HamiltonJacobi/Backward-Characteristic.md` accurately match `upper_rate_of_backwardCharacteristic_rate` and `IsBackwardCharacteristic`, and document the Section 6.4 standing assumptions and the role of `K`.
- **Readability:** Clear, idiomatic Lean using standard `Spec/` predicates and Mathlib regularity.
- **Coherence:** `python3 tools/mfg.py coherence` reports zero mechanical warnings for `Optimal-Rate-From-Characteristics` (only two unrelated whole-repo built-book-edition notices on `main` because PDFs are built separately).

Verdict: PASS
