Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `IsLinearFilteringProblemMultidim` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026).

# Fidelity audit: `Kalman-Bucy-Filter-Multidim`

**Note:** `vault/AnalysisBase/Stochastic/Kalman-Bucy-Filter-Multidim.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.KalmanBucyFilterMultidim`
**Declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim.exists_continuous_condExp_state`, `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim.kalmanBucy_filter`, `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim.riccati_integral`, `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim.hasDerivWithinAt_riccati`
**Source:** Øksendal (6th edition, `MR2001996`), Theorem 6.3.1, (6.3.1)–(6.3.4), printed pp. 107–108.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 6.3, Theorem 6.3.1 (printed pp. 107–108):

- Multidimensional linear system `dX_t = F(t) X_t dt + C(t) dU_t` (6.3.1) in `ℝ^n` and linear observations `dZ_t = G(t) X_t dt + D(t) dV_t`, `Z_0 = 0` (6.3.2) in `ℝ^m`, with `(U, V)` a `(p + r)`-dimensional Brownian motion started at `0`, `X_0` Gaussian and independent of `(U, V)`, measurable coefficients bounded on bounded intervals, and `D(t) D(t)^T` invertible for all `t` with `(D D^T)^{-1}` bounded on bounded intervals.
- `𝒢_t = σ(Z_s ; s ≤ t)`, `X̂_t = E[X_t | 𝒢_t]`, and `S(t) = E[(X_t - X̂_t)(X_t - X̂_t)^T] ∈ ℝ^{n×n}`.
- Conclusions:
  1. `X̂` admits a jointly measurable version with continuous paths.
  2. `dX̂_t = (F - S G^T (D D^T)^{-1} G) X̂_t dt + S G^T (D D^T)^{-1} dZ_t`, `X̂_0 = E[X_0]` (6.3.3) in integral form.
  3. `dS/dt = F S + S F^T - S G^T (D D^T)^{-1} G S + C C^T`, `S(0) = E[(X_0 - E[X_0])(X_0 - E[X_0])^T]` (6.3.4) in integral form.
  4. When `F, C, G, D` are continuous, `S` satisfies (6.3.4) classically at every `t ≥ 0` (right derivative at `t = 0`).

## Lean signatures reviewed

All 4 declarations in `Challenges/AnalysisBase/Stochastic/KalmanBucyFilterMultidim.lean`:

- `IsLinearFilteringProblemMultidim.exists_continuous_condExp_state`
- `IsLinearFilteringProblemMultidim.kalmanBucy_filter`
- `IsLinearFilteringProblemMultidim.riccati_integral`
- `IsLinearFilteringProblemMultidim.hasDerivWithinAt_riccati`

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{P : Measure Ω}` `[IsProbabilityMeasure P]` | source | Probability space `(Ω, ℱ, P)`. |
| `{n m p r : ℕ}` | source | Dimensions of `X`, `Z`, `U`, `V` in (6.3.1)–(6.3.2). |
| `{X}`, `{Z}`, `{U}`, `{V}`, `{F}`, `{C}`, `{G}`, `{D}` | source | Processes and matrix coefficients of the multidimensional linear filtering problem. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `(U, V)` is a Brownian motion and `X, Z` are adapted. |
| `IsLinearFilteringProblemMultidim.brownian` | ruled (docs/SPEC_CHANGES.md) | `(U, V)` is a `(p + r)`-dimensional `IsFilteredPreBrownianMotion` for `ℱ`. |
| `IsLinearFilteringProblemMultidim.ae_continuous_U`, `ae_continuous_V` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motions `U` and `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `IsLinearFilteringProblemMultidim.system`, `observation` | ruled (docs/SPEC_CHANGES.md) | `IsItoProcessMultidim` specifications for (6.3.1)–(6.3.2). |
| `IsLinearFilteringProblemMultidim.measurable_state`, `adapted_state`, `ae_continuous_state`, `measurable_observation`, `adapted_observation`, `ae_continuous_observation` | ruled (docs/SPEC_CHANGES.md) | Joint measurability, adaptedness, and a.s. path continuity of `X` and `Z` (ST4); `adapted_state` + `brownian.indep_sub` imply `X 0` is independent of `(U, V)`. |
| `IsLinearFilteringProblemMultidim.observation_zero` | source | `Z_0 = 0`. |
| `IsLinearFilteringProblemMultidim.hasGaussianLaw_initial` | source | `X_0` is normally distributed (extended sense). |
| `IsLinearFilteringProblemMultidim.measurable_F`, `measurable_C`, `measurable_G`, `measurable_D` | standing | Measurability of coefficients (tacit in Øksendal, needed for the integrals). |
| `IsLinearFilteringProblemMultidim.bounded` | source | Boundedness of `F, C, G, D` on bounded intervals (p. 88). |
| `IsLinearFilteringProblemMultidim.isUnit_mul_transpose`, `bounded_inv` | source | `D(t) D(t)^T` invertible for all `t` with inverse bounded on bounded intervals (p. 107). |
| `(hZm : ∀ t, StronglyMeasurable (Z t))` | standing | Needed to form `Filtration.natural Z hZm`. |
| `{Xhat}`, `hXhatm`, `hXhat` (thms 2–4) | source | Any jointly measurable version of `X̂_t = E[X_t \mid 𝒢_t]` (exists by thm 1). |
| `{S}`, `hS` (thms 2–4) | source | Definition of `S(t) = E[(X_t - X̂_t)(X_t - X̂_t)^T]`. |
| `hF`, `hC`, `hG`, `hD : Continuous ...` (thm 4) | source | Continuity of coefficients for pointwise differentiation of the Riccati equation. |
| `t : ℝ≥0`, `i j : Fin n` | source | Time and coordinate / matrix-entry indices. |

## Conclusion, edge cases, and junk values

- **Matrix inverse `(D s * (D s)ᵀ)⁻¹`:** `isUnit_mul_transpose` guarantees Mathlib's `Matrix.inv` is the genuine two-sided inverse for every `s`, and `bounded_inv` ensures local boundedness (and measurability follows from `measurable_D` and Cramer's rule / adjugate formula).
- **Kalman–Bucy integral form (thm 2):** Writing `∫_0^t K dZ` as `∫_0^t K G X ds + ∑_l ∫_0^t (K D)_{il} dV^l` matches (6.3.2) and Definition 3.3.1, with `K` deterministic, measurable, and locally bounded, so the `itoIntegral` takes no junk value.
- **Matrix Riccati equation (thms 3–4):** Entry-by-entry integral equation avoids choosing a matrix norm; thm 4 uses `HasDerivWithinAt` on `Set.Ici 0`, giving the two-sided derivative for `t > 0` and right-hand derivative at `t = 0`.
- **Dimensions `0`:** When `n = 0` or `m = 0`, sums are empty and matrix inverse on `0 × 0` is trivial (`1`), so all four theorems hold.
- **Witness dependence:** `Xhat` in thm 1 depends on the filtering problem data and is unique up to indistinguishability by continuity.

## Fidelity section check

The note's Fidelity section accurately documents the setting, the arbitrary jointly measurable version `Xhat`, the integral forms, the expansion of `∫ K dZ`, the entrywise derivative, and `Filtration.natural Z hZm`.

## Verdict

PASS. All four theorems faithfully formalize Øksendal's Theorem 6.3.1.
