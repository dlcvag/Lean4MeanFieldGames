# Fidelity Audit Comparison: Optimal-Rate-One-Dimension

- **Note:** `Optimal-Rate-One-Dimension` (`vault/PDEBase/HamiltonJacobi/Optimal-Rate-One-Dimension.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.homogenization_rate_one_dim`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean` (lines 76–93) and `.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, `lean/PDEBase/Spec/HamiltonJacobi/HomogenizationRate.lean`
- **Fingerprint:** `f06067eaaf86651dd137dfb396f4c69f3cacc9bd8730d6474bac6b12969ec6f6`
- **Source:** `literature/books/Tran2021/chapter-convextorus.tex`, Theorem 6.22 (`thm:rate 1d`, lines 1194–1203; proof lines 1207–1222), together with Section 6.4 standing assumptions (lines 921–953), lower-bound proof (lines 1036–1090), and Lemma 6.20 proof (lines 1116–1148); `docs/SPEC_CHANGES.md` (13 December 2026).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

Verdict: PASS
Rechecked on 13 December 2026 (following commit `02dc1dc6c` on `fix/tran-objections-b` and `docs/SPEC_CHANGES.md` of 13 December 2026): the quantifier-scope defect of the earlier FAIL at `66313bbb` has been fixed. `(K : ℝ≥0)` is now an explicit parameter before `∃ C : ℝ`, while `u₀`, its boundedness and `K`-Lipschitz hypotheses, `uE`, `u`, and all PDE/initial/strip hypotheses are quantified inside `∃ C : ℝ`, matching Tran's `C > 0 dependent only on H and ‖Du₀‖_{L^∞(ℝ)}`. `vault/PDEBase/HamiltonJacobi/Optimal-Rate-One-Dimension.md` (`## Statement`, `## Fidelity`, and `ℝ` on line 15) matches the updated challenge verbatim.

## Premises from source

In `literature/books/Tran2021/chapter-convextorus.tex` (Theorem 6.22, lines 1194–1203):
- Dimension `n = 1`.
- Hamiltonian `H` satisfies `eq: H Tonelli` (and Chapter 4/6 periodicity and coercivity assumptions).
- Given a Lipschitz bound `K ≥ 0`, there exists a constant `C > 0` **dependent only on `H` and `K`** (corresponding to `H` and `‖Du₀‖_{L^∞(ℝ)}`, independent of `u₀`, `‖u₀‖_∞`, `ε`, `t`, `x`) such that for every initial datum `u₀ ∈ BUC(ℝ) ∩ Lip(ℝ)` with Lipschitz constant `K`, and viscosity solutions `u^ε` of `(Op-Ce)` and `u` of `(Op-EE)` with initial value `u₀` (bounded and Lipschitz on strips `[0, T] × ℝ`),
  `‖u^ε - u‖_{L^∞(ℝ × [0, ∞))} ≤ C ε` for all `ε > 0`.

## Binder-by-binder and hypothesis comparison

Every binder, hypothesis, conclusion quantifier, and field of `IsPeriodicCoerciveHamiltonian` and `IsTonelliHamiltonian` in `PDEBase.HamiltonJacobi.homogenization_rate_one_dim` (`Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean:76-93`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{θ : ℝ}` | source | Uniform convexity parameter `θ` from `eq: H Tonelli` (with `n = 1` fixed from `Let n = 1`, line 1195). |
| `{H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}` | source | One-dimensional Hamiltonian `H(y, p)`. |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | standing | Standing continuity of `H` (also implied by `hT.contDiff`). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ k y p, H (y + k) p = H y p` | standing | `ℤ`-periodicity of `H` in `y` (`𝕋 × ℝ` in `eq: H Tonelli`). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M, ∃ R, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | standing | Uniform coercivity of `H` in `p` (also implied by `hT` and `hH.periodic`). |
| `(hT : IsTonelliHamiltonian H θ)` — field `theta_pos : 0 < θ` | source | `θ > 0` in `eq: H Tonelli`. |
| `(hT : IsTonelliHamiltonian H θ)` — field `contDiff : ContDiff ℝ 2 (Function.uncurry H)` | source | `H ∈ C²` in `eq: H Tonelli`. |
| `(hT : IsTonelliHamiltonian H θ)` — field `hessian_lower : ∀ y p w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H y)) p w w` | source | `θ ‖w‖² ≤ D²ₚₚ H(y, p)(w, w)` in `eq: H Tonelli`. |
| `(hT : IsTonelliHamiltonian H θ)` — field `hessian_upper : ∀ y p w, fderiv ℝ (fderiv ℝ (H y)) p w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | `D²ₚₚ H(y, p)(w, w) ≤ θ⁻¹ ‖w‖²` in `eq: H Tonelli`. |
| `(K : ℝ≥0)` | source | Global Lipschitz bound `K` for `u₀` (parameterizing `‖Du₀‖_{L^∞(ℝ)}`, bound before `∃ C`). |
| `u₀ : EuclideanSpace ℝ (Fin 1) → ℝ`, `Bornology.IsBounded (Set.range u₀)`, `LipschitzWith K u₀` (inside `∃ C`) | source | Universally quantified inside `∃ C`: any bounded `K`-Lipschitz initial datum `u₀ ∈ BUC(ℝ) ∩ Lip(ℝ)`. |
| `uE : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ`, `hsol`, `hinit`, `hstrip` (inside `∃ C`) | source | Universally quantified inside `∃ C`: viscosity solutions `u^ε` of `(Op-Ce)` on `(0, ∞) × ℝ` with datum `u₀`, bounded and Lipschitz on every strip `[0, T] × ℝ`. |
| `u : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ`, `hu`, `hu_init`, `hu_strip` (inside `∃ C`) | source | Universally quantified inside `∃ C`: viscosity solution `u` of `(Op-EE)` on `(0, ∞) × ℝ` with datum `u₀`, bounded and Lipschitz on every strip `[0, T] × ℝ`. |
| `ε : ℝ`, `0 < ε`, `t : ℝ`, `0 ≤ t`, `x : EuclideanSpace ℝ (Fin 1)` (inside `∃ C`) | source | All `ε > 0` and `(t, x) ∈ [0, ∞) × ℝ` (line 1201). |

No `excess` hypotheses appear in the statement.

## Constants, witnesses, and comparison with source

- **Constants and witness dependencies:** `∃ C : ℝ` is quantified immediately after `{θ}`, `{H}`, `hH`, `hT`, and `(K : ℝ≥0)`, and before `u₀`, `uE`, `u`, `ε`, `t`, and `x`. Thus `C` depends only on `H` (with its Tonelli parameter `θ`) and the Lipschitz bound `K`, matching Tran's `C > 0 dependent only on H and ‖Du₀‖_{L^∞(ℝ)}` (line 1199) exactly. Both halves of the proof (Theorem 6.19(i) via `u₀ - u₀(0)` and Corollary 6.21 + Lemma 6.23) produce a constant uniform over all bounded `K`-Lipschitz data.
- **Note against Lean and source:** Exact match between Tran Theorem 6.22, `vault/PDEBase/HamiltonJacobi/Optimal-Rate-One-Dimension.md`, and `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean:76-93`.
- **Vacuity and junk values:** Non-vacuous (`H(y, q) = (1 / 2) * ‖q‖ ^ 2`, `θ = 1`, `K = 0`, `u₀ = 0`, `uE ε = u = 0`, `C = 0`). `ε⁻¹ • x` is evaluated only for `0 < ε`; `0 ≤ t`; open `(0, ∞)` domain in `IsViscositySolution`; no junk values enter.
- **Challenge configuration and mechanical warnings:** Listed in `Challenges/PDEBase/HamiltonJacobi/OptimalRate.json` with standard `permitted_axioms`; `python3 tools/mfg.py coherence` reports `1517 notes, 0 problems` with zero mechanical warnings.

Verdict: PASS
