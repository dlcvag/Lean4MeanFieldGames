Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `IsLinearFilteringProblem` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026).

# Fidelity audit: `Linear-Filtering-Innovation-Brownian`

**Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Innovation-Brownian.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovationBrownian`
**Declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.innovation_ae_eq`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_continuous_normalizedInnovation`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.isBrownianReal_normalizedInnovation`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_normalizedInnovation_eq`
**Source:** Øksendal (6th edition, `MR2001996`), Section 6.2, (6.2.13), (6.2.14), Lemma 6.2.6, printed pp. 94–97.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 6.2 (printed pp. 94–97):

- One-dimensional linear filtering problem (6.2.3)–(6.2.4) (`IsLinearFilteringProblem`), a version `X̂` of `P_{L(Z, s)}(X_s)`, and the innovation process `N_t = Z_t - ∫_0^t G(s) X̂_s ds` (6.2.12).
- **(6.2.13):** `dN_t = G(t)(X_t - X̂_t) dt + D(t) dV_t`, i.e., `N_t = ∫_0^t G(s)(X_s - X̂_s) ds + ∫_0^t D(s) dV_s` a.s.
- **(6.2.14):** `R_t = ∫_0^t D(s)^{-1} dN_s = ∫_0^t D(s)^{-1} G(s)(X_s - X̂_s) ds + ∫_0^t D(s)^{-1} D(s) dV_s` a.s., `R_0 = 0`; a continuous jointly measurable version exists.
- **Lemma 6.2.6:** Every such `R` with a.s. continuous paths is a 1-dimensional Brownian motion.
- **p. 97:** `L(R, t) = L(N, t)` for all `t ≥ 0`.

## Lean signatures reviewed

All 4 declarations in `Challenges/AnalysisBase/Stochastic/LinearFilteringInnovationBrownian.lean`:

- `IsLinearFilteringProblem.innovation_ae_eq`
- `IsLinearFilteringProblem.exists_continuous_normalizedInnovation`
- `IsLinearFilteringProblem.isBrownianReal_normalizedInnovation`
- `IsLinearFilteringProblem.linearClosedSpan_normalizedInnovation_eq`

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{P : Measure Ω}` `[IsProbabilityMeasure P]` | source | Probability space `(Ω, ℱ, P)`. |
| `{X Z U V : ℝ≥0 → Ω → ℝ}` `{F C G D : ℝ≥0 → ℝ}` `{ℱ : Filtration ℝ≥0 mΩ}` | source | Data of the one-dimensional linear filtering problem. |
| `h : IsLinearFilteringProblem X Z U V F C G D ℱ P` (`brownian`, `ae_continuous_U`, `ae_continuous_V`, `system`, `observation`, `observation_zero`, `hasGaussianLaw_initial`, `measurable_F`, `measurable_C`, `measurable_G`, `measurable_D`, `bounded`, `bounded_away_D`) | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean` (`ae_continuous_U` and `ae_continuous_V` added per ST7). |
| `h.ae_continuous_U`, `h.ae_continuous_V` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motions `U` and `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `{Xhat}` `hXhat : IsFilteringEstimate X Z Xhat P` (`measurable`, `ae_eq_starProjection`) | ruled (docs/SPEC_CHANGES.md) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean`. |
| `{R}` `hR` (thms 3, 4) | source | Integrated form of (6.2.14) via (6.2.13). |
| `(hRc : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω)` (thm 3) | source | Path continuity of `R` required for `IsBrownianReal` (exists by thm 2). |
| `t : ℝ≥0` (thms 1, 4) | source | Time parameter `t ≥ 0`. |

## Conclusion, edge cases, and junk values

- **No division by zero:** `bounded_away_D` ensures `D s ≠ 0` everywhere, so `(D s)⁻¹ * D s = 1` and `(D s)⁻¹ * G s` is measurable and bounded on every `[0, t]`.
- **No junk values in `itoIntegral`:** Both `D` and `(D s)⁻¹ * D s = 1` are deterministic, measurable, and bounded on `[0, t]`, hence in `itoClass = elementaryClosure`.
- **Non-vacuity of Lemma 6.2.6:** Thm 2 explicitly establishes the existence of a jointly measurable continuous version `R`, so thm 3 is non-vacuous.
- **Brownian motion:** Mathlib's `IsBrownianReal R P` combines `IsPreBrownianReal` (mean `0`, covariance `min s t`, Gaussian, started at `0`) with a.s. continuous paths.
- **Witness dependence:** `R` in thm 2 depends on `X, Z, U, V, F, C, G, D, ℱ, P, Xhat`.

## Fidelity section check

The note's Fidelity section delegates the setting to `[[Linear-Filtering-Problem]]` and `[[Linear-Filtering-Innovation-Process]]` and accurately documents the expansion of `∫ D⁻¹ dN` via (6.2.13), `IsBrownianReal`, and the fact that `L(R, t) = L(N, t)` requires no path continuity. (Note: one sentence under Proof sketch still predates ST7's addition of `ae_continuous_V` to `IsLinearFilteringProblem`, which does not affect the formal statement or Fidelity section.)

## Verdict

PASS. All four theorems faithfully formalize Øksendal's (6.2.13), (6.2.14), Lemma 6.2.6, and `L(R, t) = L(N, t)`.
