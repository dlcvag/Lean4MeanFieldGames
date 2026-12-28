Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `IsLinearFilteringProblem` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026).

# Fidelity audit: `Linear-Filtering-Estimate-Representation`

**Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Estimate-Representation.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringRepresentation`
**Declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.ae_differentiableAt_integral_mul_normalizedInnovation`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.memLp_deriv_integral_mul_normalizedInnovation`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.starProjection_state_ae_eq`
**Source:** Øksendal (6th edition, `MR2001996`), Lemma 6.2.7, (6.2.15), printed p. 97.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Lemma 6.2.7 (printed p. 97):

- One-dimensional linear filtering problem (6.2.3)–(6.2.4) (`IsLinearFilteringProblem`).
- `X̂` is a version of the estimate `X̂_s = P_{L(Z, s)}(X_s)`, and `R` is the normalized innovation process `dR_t = D(t)^{-1} dN_t`, `R_0 = 0` (6.2.14).
- For `t ≥ 0`:
  1. `s ↦ E[X_t R_s]` is differentiable at almost every `s ∈ [0, t]`;
  2. `s ↦ ∂/∂s E[X_t R_s]` lies in `L^2[0, t]`;
  3. `P_{L(Z, t)}(X_t) = E[X_t] + ∫_0^t (∂/∂s E[X_t R_s]) dR_s` almost surely (6.2.15).

## Lean signatures reviewed

All 3 declarations in `Challenges/AnalysisBase/Stochastic/LinearFilteringRepresentation.lean`:

- `IsLinearFilteringProblem.ae_differentiableAt_integral_mul_normalizedInnovation`
- `IsLinearFilteringProblem.memLp_deriv_integral_mul_normalizedInnovation`
- `IsLinearFilteringProblem.starProjection_state_ae_eq`

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{P : Measure Ω}` `[IsProbabilityMeasure P]` | source | Probability space `(Ω, ℱ, P)`. |
| `{X Z U V : ℝ≥0 → Ω → ℝ}` `{F C G D : ℝ≥0 → ℝ}` `{ℱ : Filtration ℝ≥0 mΩ}` | source | Data of the one-dimensional linear filtering problem. |
| `h : IsLinearFilteringProblem X Z U V F C G D ℱ P` (`brownian`, `ae_continuous_U`, `ae_continuous_V`, `system`, `observation`, `observation_zero`, `hasGaussianLaw_initial`, `measurable_F`, `measurable_C`, `measurable_G`, `measurable_D`, `bounded`, `bounded_away_D`) | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean` (`ae_continuous_U` and `ae_continuous_V` added per ST7). |
| `h.ae_continuous_U`, `h.ae_continuous_V` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motions `U` and `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `{Xhat}` `hXhat : IsFilteringEstimate X Z Xhat P` (`measurable`, `ae_eq_starProjection`) | ruled (docs/SPEC_CHANGES.md) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean`. |
| `{R}` `hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) + itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω` | source | Integrated form of (6.2.14) via (6.2.13). |
| `{ℋ : Filtration ℝ≥0 mΩ}` `hRℋ : IsFilteredPreBrownianReal R ℋ P` (`toIsPreBrownianReal`, `adapted`, `indep_sub`) (thm 3) | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `R` is a Brownian motion (such as `Filtration.natural R`); `ℱ` itself is not used because `R` is not a Brownian motion for `ℱ`. |
| `t : ℝ≥0` | source | Time horizon `t ≥ 0`. |
| `{Y : Lp ℝ 2 P}` `hY : (Y : Ω → ℝ) =ᵐ[P] X t` (thm 3) | typing | `L^2(P)` class of `X t` so `starProjection` applies cleanly. |

## Conclusion, edge cases, and junk values

- **No division by zero:** `bounded_away_D` ensures `D s ≠ 0` everywhere, so `(D s)⁻¹ * D s = 1`.
- **No junk value in `deriv` or `itoIntegral`:** Thms 1 and 2 establish that `s ↦ E[X_t R_{s.toNNReal}]` is differentiable a.e. on `[0, t]` (where `s = 0` is a null set for `timeVolume 0 t`) and its `deriv` (always Borel measurable in Mathlib) is in `MemLp 2 (timeVolume 0 t)`. Hence `fun s _ ↦ deriv ... s` belongs to `itoClass = elementaryClosure` for `(R, ℋ, P)`, and `itoIntegral` takes no junk value.
- **Exact `X̂_t`:** `starProjection_state_ae_eq` applies to `P_{L(Z, t)}(X_t)` itself for every `t`, not merely a version agreeing for a.e. `t`.
- **Witness dependence:** No existential witnesses in conclusions.

## Fidelity section check

The note's Fidelity section accurately documents the setting, the projection `P_{L(Z, t)}(X_t)`, the explicit a.e. differentiability and `L^2` integrability targets, the `r.toNNReal` encoding for `deriv`, and the filtration `ℋ` for `R`.

## Verdict

PASS. All three theorems faithfully formalize Øksendal's Lemma 6.2.7.
