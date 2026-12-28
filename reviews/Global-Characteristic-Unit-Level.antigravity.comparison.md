# Fidelity Audit Comparison: `Global-Characteristic-Unit-Level`

Rechecked and revised on 13 December 2026 after `PDEBase.HamiltonJacobi.IsGlobalCharacteristic` in `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean` was strengthened (adding continuity of `t ↦ gradient v (ξ t)` and differentiability of `H (ξ t)` at `p + gradient v (ξ t)`).

- **Note:** `Global-Characteristic-Unit-Level` (`vault/PDEBase/HamiltonJacobi/Global-Characteristic-Unit-Level.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.exists_globalCharacteristic_bound_of_unit_level`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean` (lines 78–90) and `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Fingerprint:** `61934f15fd9025329edbc86496459b17ef5ff11f70d8b7495a622abcbaab40cb`
- **Source:** `literature/books/Tran2021/appendix-2d-rate.tex`, Lemma G.1 (`lem:2d-rotation-rate`, lines 57–62; context lines 19–54; proof lines 64–119); `literature/books/Tran2021/chapter-convextorus.tex`, Theorem 6.26 (lines 1354–1363); `paper_registry/misprints/Tran2021.md` row 51 (`TRAN-THM-6-26-TONELLI-HOMOGENEOUS`).
- **Auditor:** `antigravity` (`antigravity-audit-1`), 2026-12-13

## Premises from source

In `literature/books/Tran2021/appendix-2d-rate.tex` (lines 19–62) and `chapter-convextorus.tex` (lines 1354–1363):
- Dimension `n = 2`.
- Hamiltonian `H : 𝕋² × ℝ² → ℝ` satisfies the intended hypotheses of Theorem 6.26 (`condition H convex in torus`, i.e., continuous, `ℤ²`-periodic in `y`, uniformly coercive and convex in `p`, replacing the incompatible `eq: H Tonelli` per `paper_registry/misprints/Tran2021.md` row 51, `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`), positive homogeneity of degree `k ≥ 1` in `p` (`H(y, λp) = λ^k H(y, p)` for `λ ≥ 0`), smoothness away from the origin (`C²` in `(y, p)` away from `p = 0`), and strict convexity of the unit level curve `{p ∈ ℝ² : H(y, p) = 1}` for each `y ∈ 𝕋²` (`appendix-2d-rate.tex:19–24`).
- On `S₁ = {p ∈ ℝ² : H̄(p) = 1}`, `H̄` is `C¹` (`appendix-2d-rate.tex:31`), and there exists a constant `C > 0` independent of `p ∈ S₁`, the continuous `ℤ²`-periodic cell solution `v` of `H(y, p + Dv) = H̄(p) = 1`, and `t ∈ ℝ`, such that a global characteristic `ξ : ℝ → ℝ²` (an orbit of the projected Mather set of the auxiliary smooth strictly convex Hamiltonian `exp(H - 1)` where `H ≥ 1/2`, along which `v` is `C¹` and `ξ'(t) = D_p H(ξ(t), p + Dv(ξ(t)))`) satisfies:
  `‖ξ(t) - ξ(0) - t D H̄(p)‖ ≤ C` for all `t ∈ ℝ`.

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{k : ℝ}` | source | Homogeneity degree `k` (`chapter-convextorus.tex:1357`). |
| `{H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}` | source | Two-dimensional Hamiltonian `H(y, p)` (`n = 2`, `chapter-convextorus.tex:1355`). |
| `hH.continuous : Continuous (Function.uncurry H)` | source | Joint continuity of `H` (`IsPeriodicCoerciveHamiltonian`; intended condition in row 51 `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`). |
| `hH.periodic` | source | `ℤ²`-periodicity of `H` in `y` (`IsPeriodicCoerciveHamiltonian`). |
| `hH.coercive` | source | Uniform coercivity of `H` in `p` (`IsPeriodicCoerciveHamiltonian`; intended condition in row 51). |
| `(hconv : ∀ y, ConvexOn ℝ Set.univ (H y))` | source | Convexity of `p ↦ H(y, p)` (`condition H convex in torus`, replacing incompatible `eq: H Tonelli` per row 51 `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`). |
| `(hk : 1 ≤ k)` | source | `k ≥ 1` (`chapter-convextorus.tex:1357`; valid at `k = 1` as well as `k > 1`). |
| `(hhom : ∀ (lam : ℝ), 0 ≤ lam → ∀ y p, H y (lam • p) = lam ^ k * H y p)` | source | Positive homogeneity of degree `k` (`chapter-convextorus.tex:1357`; at `lam = 0`, `0 ^ k = 0` since `k ≥ 1`). |
| `(hsmooth : ContDiffOn ℝ 2 (Function.uncurry H) (Set.univ ×ˢ {0}ᶜ))` | source | `C²` regularity away from `p = 0` (`appendix-2d-rate.tex:20, 36`; needed so the auxiliary Hamiltonian `exp(H - 1)` is `C²` where `H ≥ 1/2`). |
| `(hstrict : ∀ y, StrictConvex ℝ (sublevel set q with H y q ≤ 1))` | source | Strict convexity of `{q : H y q ≤ 1}` for each `y` (`appendix-2d-rate.tex:20–24`: strictly convex level curve `{H(y, p) = 1}`, since `interior {q : H y q ≤ 1} = {q : H y q < 1}` for continuous coercive convex `k`-homogeneous `H`). |
| `p : EuclideanSpace ℝ (Fin 2)` and `effectiveHamiltonian hH p = 1` | source | Momentum `p ∈ S₁ = {p ∈ ℝ² : H̄(p) = 1}` (`appendix-2d-rate.tex:28, 32, 58`), quantified inside `∃ C`. |
| `v : EuclideanSpace ℝ (Fin 2) → ℝ` | source | Cell-problem solution `v` at `p` (`appendix-2d-rate.tex:32–35`). |
| `Continuous v` and `IsPeriodic v` | source | Continuous `ℤ²`-periodic representation of `v` on `𝕋²` (automatically Lipschitz under uniform coercivity). |
| `IsCellSolution H p 1 v` | source | `v` solves `H(y, p + Dv) = H̄(p) = 1` in `𝕋²` (`appendix-2d-rate.tex:34`). |
| `t : ℝ` | source | Time parameter `t ∈ ℝ` in `‖ξ t - ξ 0 - t • gradient H̄ p‖ ≤ C` (`appendix-2d-rate.tex:60`). |

## Quantifier order, constants, and mathematical details

1. **Quantifiers and constants/witnesses:**
   - `∃ C` is placed **before** `∀ p`, `∀ v`, `∃ ξ`, `∀ t : ℝ`, matching `appendix-2d-rate.tex:58` (`C` depends only on `H`, independent of `p ∈ S₁`, the cell solution `v`, `ξ`, and `t ∈ ℝ`).
   - `∃ ξ` sits inside `∀ p` and `∀ v`, matching `appendix-2d-rate.tex:44–62` without needing Mather-set machinery in `Spec/`, as documented in `## Fidelity` item 2.

2. **Strengthened `IsGlobalCharacteristic`, differentiability, and absence of junk values:**
   - `DifferentiableAt ℝ (effectiveHamiltonian hH) p` is concluded directly (`appendix-2d-rate.tex:31`: `S₁` is `C¹` and `H̄` is `C¹` away from `0`; since `H̄(p) = 1 ≠ 0 = H̄(0)`, `p ≠ 0`). Thus `gradient (effectiveHamiltonian hH) p` is never a junk value.
   - `IsGlobalCharacteristic H p v ξ` now requires `ContDiff ℝ 1 ξ`, `Continuous (fun t => gradient v (ξ t))`, and for every `t`, `DifferentiableAt ℝ v (ξ t)`, `DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t))`, and `deriv ξ t = gradient (H (ξ t)) (p + gradient v (ξ t))`. Both added clauses hold for the Mather-set orbit `ξ` of `exp(H - 1)` even at `k = 1`: `v` is `C¹` along `ξ` (`appendix-2d-rate.tex:47`), and `H(ξ t, p + Dv(ξ t)) = 1 > 0 = H(ξ t, 0)` (since `k ≥ 1` implies `0 ^ k = 0`), forcing `p + gradient v (ξ t) ≠ 0`, where `H` is `C²` (`hsmooth`) and therefore differentiable.

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Satisfiable via `H(y, p) = ‖p‖ ^ 2` with `k = 2` (or `H(y, p) = ‖p‖` with `k = 1`, where `‖·‖` is `C²` away from `0` and the closed unit disk is strictly convex). `S₁` is nonempty (`p = (1, 0)`), every continuous periodic cell solution `v` is constant, and `ξ(t) = 2 t • p` (resp. `t • p`) gives `C = 0`.
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Global-Characteristic-Unit-Level.md` (`## Statement`, `## Proof idea`, `## Fidelity`) and `vault/PDEBase/HamiltonJacobi/Global-Characteristic.md` accurately reflect `exists_globalCharacteristic_bound_of_unit_level`, `IsGlobalCharacteristic`, the approximation hypotheses, and misprint row 51.
- **Readability:** Clear, idiomatic Lean using standard Mathlib `ConvexOn`, `StrictConvex`, `ContDiffOn`, `DifferentiableAt`, and `gradient`.
- **Coherence:** `python3 tools/mfg.py coherence` reports zero mechanical warnings for `Global-Characteristic-Unit-Level` (only two unrelated whole-repo built-book-edition notices on `main` because PDFs are built separately).

Verdict: PASS
