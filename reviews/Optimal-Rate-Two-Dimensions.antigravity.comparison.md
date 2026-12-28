# Fidelity Audit Comparison: Optimal-Rate-Two-Dimensions

- **Note:** `Optimal-Rate-Two-Dimensions` (`vault/PDEBase/HamiltonJacobi/Optimal-Rate-Two-Dimensions.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.homogenization_rate_two_dim`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean` (lines 47–65) and `.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, `lean/PDEBase/Spec/HamiltonJacobi/HomogenizationRate.lean`
- **Fingerprint:** `a06634c6d4f4626ffc157724ab65de236681563dec9d5aa4ae5e9e94c4c0a236`
- **Source:** `literature/books/Tran2021/chapter-convextorus.tex`, Theorem 6.26 (`thm:rate 2d`, lines 1354–1363), Appendix G (`appendix-2d-rate.tex`, lines 15–178), `paper_registry/misprints/Tran2021.md` row 51 (`TRAN-THM-6-26-TONELLI-HOMOGENEOUS`), and `docs/SPEC_CHANGES.md` (13 December 2026).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

Verdict: PASS
Rechecked on 13 December 2026 (following commit `02dc1dc6c` on `fix/tran-objections-b` and `docs/SPEC_CHANGES.md` of 13 December 2026): the quantifier-scope defect of the earlier FAIL at `9302d858` has been resolved. `(K : ℝ≥0)` is now an explicit parameter before `∃ C : ℝ`, while `u₀`, its boundedness and `K`-Lipschitz hypotheses, `uE`, `u`, and all PDE/initial/strip hypotheses are quantified inside `∃ C : ℝ`, matching Tran's `C > 0 depending only on H and ‖Dg‖_{L^∞(ℝ²)}`. `vault/PDEBase/HamiltonJacobi/Optimal-Rate-Two-Dimensions.md` (`## Statement` and `## Fidelity` item 3) matches the updated challenge verbatim.

## Premises from source

In `literature/books/Tran2021/chapter-convextorus.tex` (Theorem 6.26, lines 1354–1363) and `appendix-2d-rate.tex`:
- Dimension `n = 2`.
- Intended Hamiltonian assumptions (per `paper_registry/misprints/Tran2021.md` row 51, `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`, replacing incompatible `eq: H Tonelli` when `k ≠ 2`): `H` satisfies `condition H convex in torus` (continuous, `ℤ²`-periodic in `y`, coercive and convex in `p`) and is positively homogeneous of degree `k ≥ 1` in `p`, i.e. `H(y, λp) = λ^k H(y, p)` for all `(λ, y, p) ∈ [0, ∞) × 𝕋² × ℝ²`.
- Given a Lipschitz bound `K ≥ 0`, there exists a constant `C > 0` **depending only on `H` and `K`** (corresponding to `H` and `‖Dg‖_{L^∞(ℝ²)}`, independent of `g`, `‖g‖_∞`, `ε`, `t`, `x`) such that for every initial datum `g ∈ BUC(ℝ²) ∩ Lip(ℝ²)` with Lipschitz constant `K` (called `u₀` in Lean), and viscosity solutions `u^ε` of `(Op-Ce)` and `u` of `(Op-EE)` with initial value `g` (bounded and Lipschitz on strips `[0, T] × ℝ²`),
  `|u^ε(x, t) - u(x, t)| ≤ C ε` for all `(x, t) ∈ ℝ² × [0, ∞)` and `ε > 0`.

## Binder-by-binder and hypothesis comparison

Every binder, hypothesis, conclusion quantifier, and field of `IsPeriodicCoerciveHamiltonian` in `PDEBase.HamiltonJacobi.homogenization_rate_two_dim` (`Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean:47-65`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{k : ℝ}` | source | Homogeneity degree `k` (`n = 2` fixed from `Let n = 2`, line 1355). |
| `{H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}` | source | Two-dimensional Hamiltonian `H(y, p)`. |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | standing | Continuity of `H` (`condition H convex in torus`, row 51 `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ k y p, H (y + k) p = H y p` | standing | `ℤ²`-periodicity of `H` in `y`. |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M, ∃ R, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | standing | Uniform coercivity of `H` in `p`. |
| `(hconv : ∀ y, ConvexOn ℝ Set.univ (H y))` | source | Convexity of `p ↦ H(y, p)` (`condition H convex in torus`, replacing incompatible `eq: H Tonelli` per row 51 `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`). |
| `(hk : 1 ≤ k)` | source | `k ≥ 1` (`chapter-convextorus.tex:1357`). |
| `(hhom : ∀ (lam : ℝ), 0 ≤ lam → ∀ y p, H y (lam • p) = lam ^ k * H y p)` | source | Positive homogeneity of degree `k` in `p` (`chapter-convextorus.tex:1357`). |
| `(K : ℝ≥0)` | source | Global Lipschitz bound `K` of `u₀` (parameterizing `‖Dg‖_{L^∞(ℝ²)}`, bound before `∃ C`). |
| `u₀ : EuclideanSpace ℝ (Fin 2) → ℝ`, `Bornology.IsBounded (Set.range u₀)`, `LipschitzWith K u₀` (inside `∃ C`) | source | Universally quantified inside `∃ C`: any bounded `K`-Lipschitz initial datum `g ∈ BUC(ℝ²) ∩ Lip(ℝ²)`. |
| `uE : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ`, `hsol`, `hinit`, `hstrip` (inside `∃ C`) | source | Universally quantified inside `∃ C`: viscosity solutions `u^ε` of `(Op-Ce)` on `(0, ∞) × ℝ²` with datum `u₀`, bounded and Lipschitz on every strip `[0, T] × ℝ²`. |
| `u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ`, `hu`, `hu_init`, `hu_strip` (inside `∃ C`) | source | Universally quantified inside `∃ C`: viscosity solution `u` of `(Op-EE)` on `(0, ∞) × ℝ²` with datum `u₀`, bounded and Lipschitz on every strip `[0, T] × ℝ²`. |
| `ε : ℝ`, `0 < ε`, `t : ℝ`, `0 ≤ t`, `x : EuclideanSpace ℝ (Fin 2)` (inside `∃ C`) | source | All `ε > 0` and `(t, x) ∈ [0, ∞) × ℝ²` (line 1360). |

No `excess` hypotheses appear in the statement.

## Constants, witnesses, and comparison with source

- **Constants and witness dependencies:** `∃ C : ℝ` is quantified immediately after `{k}`, `{H}`, `hH`, `hconv`, `hk`, `hhom`, and `(K : ℝ≥0)`, and before `u₀`, `uE`, `u`, `ε`, `t`, and `x`. Thus `C` depends only on `H` (including its homogeneity degree `k`) and `K`, matching Tran's `C > 0 depending only on H and ‖Dg‖_{L^∞(ℝ²)}` (line 1362) exactly. Both halves of the argument (lower bound via `u₀ - u₀(0)` and upper bound via Appendix G Lemma G.2 + Corollary 6.21) yield a constant uniform over all bounded `K`-Lipschitz data.
- **Misprint (`row 51` of `paper_registry/misprints/Tran2021.md`):** Replacing `eq: H Tonelli` with `IsPeriodicCoerciveHamiltonian` + `ConvexOn` + `hhom` (`k ≥ 1`) matches the logged correction (`TRAN-THM-6-26-TONELLI-HOMOGENEOUS`) and is thoroughly documented in `## Fidelity` item 2 and the module docstring.
- **Note against Lean and source:** Exact match between Tran Theorem 6.26 (with logged misprint 51), `vault/PDEBase/HamiltonJacobi/Optimal-Rate-Two-Dimensions.md`, and `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean:47-65`.
- **Vacuity and junk values:** Non-vacuous (`H(y, p) = ‖p‖ ^ k`, `K = 0`, `u₀ = 0`, `uE ε = u = 0`, `C = 0`). `ε⁻¹ • x` is evaluated only for `0 < ε`; `0 ≤ t`; `lam ^ k` with `0 ≤ lam` and `1 ≤ k` has `0 ^ k = 0`; open `(0, ∞)` domain in `IsViscositySolution`; no junk values enter.
- **Challenge configuration and mechanical warnings:** Listed in `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.json` with standard `permitted_axioms`; `python3 tools/mfg.py coherence` reports `1517 notes, 0 problems` with zero mechanical warnings.

Verdict: PASS
