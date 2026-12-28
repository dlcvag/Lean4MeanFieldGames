Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `IsLinearFilteringProblem` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026).

# Fidelity audit: `Kalman-Bucy-Filter`

**Note:** `vault/AnalysisBase/Stochastic/Kalman-Bucy-Filter.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.KalmanBucyFilter`
**Declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_continuous_condExp_state`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.kalmanBucy_filter`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.riccati_integral`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.hasDerivWithinAt_riccati`
**Source:** Øksendal (6th edition, `MR2001996`), Theorem 6.2.8, (6.2.28)–(6.2.29), printed pp. 101–102.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 6.2, Theorem 6.2.8 (printed pp. 101–102):

- One-dimensional linear filtering problem (6.2.3)–(6.2.4): `dX_t = F(t) X_t dt + C(t) dU_t`, `dZ_t = G(t) X_t dt + D(t) dV_t`, `Z_0 = 0`, with `(U, V)` a 2-dimensional Brownian motion started at `0`, `X_0` Gaussian and independent of `(U, V)`, measurable coefficients bounded on bounded intervals, and `|D|` bounded away from `0` on bounded intervals.
- `𝒢_t = σ(Z_s ; s ≤ t)`, `X̂_t = E[X_t | 𝒢_t]`, and `S(t) = E[(X_t - X̂_t)^2]`.
- Conclusions:
  1. `X̂` admits a jointly measurable version with continuous paths.
  2. `dX̂_t = (F - G^2 S / D^2) X̂_t dt + (G S / D^2) dZ_t`, `X̂_0 = E[X_0]` (6.2.28) in integral form.
  3. `dS/dt = 2 F S - (G^2 / D^2) S^2 + C^2`, `S(0) = E[(X_0 - E[X_0])^2]` (6.2.29) in integral form.
  4. When `F, C, G, D` are continuous, `S` satisfies (6.2.29) classically at every `t ≥ 0` (right derivative at `t = 0`).

## Lean signatures reviewed

All 4 declarations in `Challenges/AnalysisBase/Stochastic/KalmanBucyFilter.lean`:

- `IsLinearFilteringProblem.exists_continuous_condExp_state`
- `IsLinearFilteringProblem.kalmanBucy_filter`
- `IsLinearFilteringProblem.riccati_integral`
- `IsLinearFilteringProblem.hasDerivWithinAt_riccati`

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{P : Measure Ω}` `[IsProbabilityMeasure P]` | source | Probability space `(Ω, ℱ, P)`. |
| `{X Z U V : ℝ≥0 → Ω → ℝ}` `{F C G D : ℝ≥0 → ℝ}` | source | Processes and scalar coefficients of (6.2.3)–(6.2.4). |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `(U, V)` is a Brownian motion and `X, Z` are adapted. |
| `IsLinearFilteringProblem.brownian` | ruled (docs/SPEC_CHANGES.md) | `(U, V)` is a 2-dimensional `IsFilteredPreBrownianMotion` for `ℱ`. |
| `IsLinearFilteringProblem.ae_continuous_U`, `ae_continuous_V` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motions `U` and `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `IsLinearFilteringProblem.system`, `observation` | ruled (docs/SPEC_CHANGES.md) | `IsContinuousItoProcess` specifications for (6.2.3)–(6.2.4) (ST4). |
| `IsLinearFilteringProblem.observation_zero` | source | `Z_0 = 0`. |
| `IsLinearFilteringProblem.hasGaussianLaw_initial` | source | `X_0` is normally distributed (extended sense). |
| `IsLinearFilteringProblem.measurable_F`, `measurable_C`, `measurable_G`, `measurable_D` | standing | Measurability of coefficients (tacit in Øksendal, needed for the integrals). |
| `IsLinearFilteringProblem.bounded` | source | Boundedness of `F, C, G, D` on bounded intervals (p. 88). |
| `IsLinearFilteringProblem.bounded_away_D` | source | `D` is bounded away from `0` on bounded intervals (p. 88). |
| `(hZm : ∀ t, StronglyMeasurable (Z t))` | standing | Needed to form `Filtration.natural Z hZm`. |
| `{Xhat}`, `hXhatm`, `hXhat` (thms 2–4) | source | Any jointly measurable version of `X̂_t = E[X_t \mid 𝒢_t]` (exists by thm 1). |
| `{S}`, `hS` (thms 2–4) | source | Definition of `S(t) = E[(X_t - X̂_t)^2]`. |
| `hF`, `hC`, `hG`, `hD : Continuous ...` (thm 4) | source | Continuity of coefficients for pointwise differentiation of (6.2.29). |
| `t : ℝ≥0` | source | Time parameter `t ≥ 0`. |

## Conclusion, edge cases, and junk values

- **No division by zero:** `bounded_away_D` guarantees `δ ≤ |D s|` for some `δ > 0` on every `[0, T]`, so `D s ^ 2 > 0` everywhere and `(G s * S s / D s ^ 2)` is well-defined and locally bounded.
- **No junk values:** `∫_0^t f dZ` is expanded as `∫_0^t f G X ds + itoIntegral V ℱ P 0 t (fun s _ ↦ f s * D s)`. Since `S` is measurable and bounded on `[0, t]`, `G s * S s / D s ^ 2 * D s` is deterministic, measurable, and bounded on `[0, t]`, so `itoIntegral` takes no junk value.
- **Integral and classical Riccati (thms 3–4):** Integral form matches measurable locally bounded coefficients; thm 4 recovers the pointwise derivative on `Set.Ici 0` (right derivative at `t = 0`) for continuous coefficients.
- **Witness dependence:** `Xhat` in thm 1 depends on the filtering problem data.

## Fidelity section check

The note's Fidelity section accurately documents the setting, the arbitrary jointly measurable version `Xhat`, the integral forms, the expansion of `∫ f dZ`, the `Set.Ici 0` derivative, and `Filtration.natural Z hZm`.

## Verdict

PASS. All four theorems faithfully formalize Øksendal's Theorem 6.2.8.
