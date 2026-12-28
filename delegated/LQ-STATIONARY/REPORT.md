# Report: `LQ-STATIONARY` — Explicit Linear-Quadratic and Torus Quadratic Mean-Field Games

## 1. Summary of Completed Work

All 10 public theorems across Group LQ1 (`lean/MFG/LinearQuadratic/StationaryIsotropic.lean`, 6
theorems) and Group LQ2 (`lean/MFG/LinearQuadratic/TorusQuadratic.lean`, 4 theorems) of
`docs/LQ_PLAN.md` have been stated in `docs/proposals/LQ-STATIONARY.md` and proved in Lean with
character-for-character matching signatures, zero `sorry`s, and standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`):

### Group LQ1 (`lean/MFG/LinearQuadratic/StationaryIsotropic.lean`)
1. `MFG.LinearQuadratic.gaussian_boltzmann_stationary_fp` (`GPV` §2.3, printed p. 16): `C²`
   regularity, pointwise zero-flux identity `ν • ∇m + m • ∇u = 0`, and classical stationary
   Fokker–Planck identity `-ν Δm - div(m ∇u) = 0` on `EuclideanSpace ℝ (Fin d)` for
   `m(x) = c exp(-u(x) / ν)`.
2. `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_exists` (`GPV` §2.3, eq. (2.8), printed
   p. 16): explicit smooth (`ContDiff ℝ ∞`) normalized positive Gaussian-quadratic solution
   `(u, m, Hbar)` in `ℝᵈ` (`d ≥ 1`) for confining quadratic potential `β ‖x‖²` (`β < 0`) and
   logarithmic coupling `σ log m`, with explicit `Integrable m` and `∫ m = 1`.
3. `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_iff` (`GPV` §2.3, eq. (2.8), printed
   p. 16): sharp equivalence (`β < 0`) and uniqueness of `(α, μ, Hbar)` for normalized positive
   Gaussian-quadratic solutions in `ℝᵈ` (`d ≥ 1`).
4. `MFG.LinearQuadratic.ergodic_lqg_mfg_isotropic_exists` (`MR2928378` §3, pp. 247–251; `BP` §3,
   pp. 3028–3033): explicit smooth positive Gaussian-quadratic equilibrium `(u, m, lam)` in `ℝᵈ`
   (`d ≥ 1`) with integrable mass and first moment `∫ m(x) • x dx = x₀` whenever `q + κ > 0`.
5. `MFG.LinearQuadratic.mean_quadratic_coupling_lasry_lions_identity` (`MR2928378` §2–3,
   pp. 246–250; `GPV` §1.1.5, eq. (1.22), printed p. 13): exact Lasry–Lions pairing integrability
   (requiring only integrable mass and first moments, with `‖x‖²` cancelling pointwise) and
   evaluation `-κ ‖m̄₁ - m̄₂‖²` for empirical-mean quadratic coupling.
6. `MFG.LinearQuadratic.ergodic_lqg_mfg_equilibrium_iff` (`MR2928378` §3, Theorem 3.1, pp. 248–251;
   `BP` §3–4, pp. 3028–3035): complete classification (`0 < q + κ ∧ p = √(q + κ) ∧ q • (c - x₀) = 0
   ∧ lam = ν d p`) of centered quadratic-Gaussian equilibria, capturing uniqueness for `q ≠ 0`,
   the `d`-parameter continuum of equilibria at `q = 0, κ > 0`, and non-existence for `q + κ ≤ 0`.

### Group LQ2 (`lean/MFG/LinearQuadratic/TorusQuadratic.lean`)
1. `MFG.LinearQuadratic.torus_first_order_quadratic_gibbs_exists` (`GPV` §2.1, eqs. (2.1)–(2.2),
   printed p. 15): explicit smooth periodic solution `(u, m, Hbar)` on `euclideanCell d` for the
   first-order quadratic MFG with conservative drift `∇ψ` and logarithmic coupling.
2. `MFG.LinearQuadratic.torus_second_order_quadratic_gibbs_exists` (`GPV` §2.1, p. 15, §2.3, p. 16,
   and §6.1, eq. (6.1), p. 61): explicit smooth periodic solution `(u, m, Hbar)` and matched
   periodic potential `V` for the reversible second-order quadratic MFG on `euclideanCell d`.
3. `MFG.LinearQuadratic.torus_quadratic_hopf_cole_fp_reduction` (`GPV` §2.2, eqs. (2.4)–(2.7),
   printed p. 16): `C²` periodic Hopf–Cole reduction showing `m = exp((v - u) / 2)` solves
   `-Δm - div(m(P + ∇u)) = 0` and `(u, m)` solves `-Δu + (1/2)‖P + ∇u‖² + V = log m` whenever
   `(u, v)` solves the coupled semilinear elliptic system.
4. `MFG.LinearQuadratic.torus_quadratic_mfg_uniqueness` (`GPV` §1.1.5, Theorem 1.3, printed p. 13,
   and §6.1, eq. (6.1), printed p. 61): classical stationary Lasry–Lions uniqueness
   `m₁ = m₂ ∧ u₁ = u₂ ∧ Hbar₁ = Hbar₂` on `euclideanCell d` for first- and second-order (`ν ≥ 0`)
   periodic quadratic MFGs with drift `P`, potential `V`, and strictly monotone coupling `F`.

## 2. What Mathlib and `lean/` Already Had

- **Mathlib:** Provided `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add` and
  `GaussianFourier.integral_rexp_neg_mul_sq_norm` for normalized Gaussian integrals on
  `EuclideanSpace ℝ (Fin d)`; `gradient`, `fderiv`, `LinearMap.trace`, `LinearMap.trace_eq_sum_inner`,
  and `EuclideanSpace.basisFun` for classical Euclidean differential operators;
  `_root_.is_const_of_fderiv_eq_zero` for constancy from vanishing gradient; and
  `MeasureTheory.Measure.eqOn_open_of_ae_eq` and `integral_add_right_eq_self` for positivity and
  vanishing of continuous periodic cell integrands.
- **`lean/` (`AnalysisBase.Domains`):** `AnalysisBase.Spec.Domains.Torus` and
  `AnalysisBase.Domains.TorusModel` already provided `IsPeriodic`, `euclideanCell`, `partialDeriv`,
  `torusMeasure`, `torusQuotient`, `torusSection`, `integral_lift`, `integrableOn_euclideanCell`,
  `IsPeriodic.periodize_restrict`, `IsPeriodic.partialDeriv`, and
  `periodic_cell_integration_by_parts` on `main`. None of the 10 target MFG theorems existed in
  Mathlib or `lean/`.

## 3. What Was Left Out

Nothing from Group LQ1 or Group LQ2 was left out.

## 4. New Public Definitions

None. No public definitions were added in `MFG.LinearQuadratic` or `Spec/`: all statements use
Mathlib's `gradient`, `fderiv`, `LinearMap.trace`, and `Integrable` together with existing
`AnalysisBase.Domains` torus specifications (`IsPeriodic`, `euclideanCell`).

## 5. Source Observations and Uncertainties

No mathematical uncertainties remain. Three minor source-wording alignments (all documented in
`docs/proposals/LQ-STATIONARY.md` and in the theorem docstrings) were verified against the PDFs:
1. In `GomesPimentelVoskanyan2016` §2.3, eq. (2.8) (printed p. 16), line 191 poses the problem in
   `ℝᵈ` (`d ≥ 1`), while line 204 prints `∫_ℝ m dx = 1`; `LQ1.2` and `LQ1.3` integrate over
   `EuclideanSpace ℝ (Fin d)`, and `0 < d` is genuinely required in `LQ1.3` because on the
   0-dimensional space `‖x‖² = 0` identically.
2. In `GomesPimentelVoskanyan2016` §2.1, eq. (2.1) (printed p. 15), the system is first displayed
   in 1D notation before switching to `ψ : 𝕋ᵈ → ℝ` on line 117; `LQ2.1` states the `d`-dimensional
   version directly in terms of a smooth `ℤᵈ`-periodic potential `ψ` with conservative drift
   `gradient ψ`.
3. In `GomesPimentelVoskanyan2016` §1.1.5, Theorem 1.3 (printed p. 13), eqs. (1.22)–(1.24) mix
   `ℝᵈ` and `𝕋ᵈ` integration domains when integrating by parts without boundary terms; `LQ2.4`
   states the stationary periodic theorem uniformly on `euclideanCell d`.

## 6. Verification

- `lake build MFG.LinearQuadratic.StationaryIsotropic MFG.LinearQuadratic.TorusQuadratic check_axioms`: passed.
- `lake exe check_axioms MFG.LinearQuadratic.StationaryIsotropic MFG.LinearQuadratic.TorusQuadratic`: `OK (133 declarations)`.
- `python3 tools/mfg.py check`: passed.
