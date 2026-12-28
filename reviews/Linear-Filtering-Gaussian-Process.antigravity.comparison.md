Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `IsLinearFilteringProblem` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026).

# Fidelity audit: `Linear-Filtering-Gaussian-Process`

**Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Gaussian-Process.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringGaussian`
**Declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess`
**Source:** Øksendal (6th edition, `MR2001996`), Lemma 6.2.3, printed p. 92.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Lemma 6.2.3 (printed p. 92):

- One-dimensional linear filtering problem (6.2.3)–(6.2.4) (`dX_t = F(t) X_t dt + C(t) dU_t`, `dZ_t = G(t) X_t dt + D(t) dV_t`, `Z_0 = 0`, `(U, V)` a 2-dimensional Brownian motion, `X_0` normal and independent of `(U, V)`, coefficients bounded on bounded intervals, `D` bounded away from `0` on bounded intervals).
- Conclusion: `M_t = (X_t, Z_t)^T ∈ ℝ^2` is a Gaussian process (in the extended sense of Appendix A).

## Lean signature reviewed

```lean
theorem IsLinearFilteringProblem.isGaussianProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) :
    IsGaussianProcess (fun t ω ↦ (X t ω, Z t ω)) P
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{P : Measure Ω}` `[IsProbabilityMeasure P]` | source | Probability space `(Ω, ℱ, P)`. |
| `{X Z U V : ℝ≥0 → Ω → ℝ}` `{F C G D : ℝ≥0 → ℝ}` | source | Processes and scalar coefficients of (6.2.3)–(6.2.4). |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `(U, V)` is a Brownian motion and `X, Z` are adapted. |
| `h.brownian` | ruled (docs/SPEC_CHANGES.md) | `(U, V)` is a 2-dimensional `IsFilteredPreBrownianMotion` for `ℱ`. |
| `h.ae_continuous_U`, `h.ae_continuous_V` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motions `U` and `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `h.system`, `h.observation` | ruled (docs/SPEC_CHANGES.md) | `IsContinuousItoProcess` specifications for (6.2.3)–(6.2.4) (ST4); adaptedness of `X` implies `X 0` is `ℱ 0`-measurable and hence independent of `(U, V)`. |
| `h.observation_zero` | source | `Z_0 = 0`. |
| `h.hasGaussianLaw_initial` | source | `X_0` is normally distributed (extended sense). |
| `h.measurable_F`, `measurable_C`, `measurable_G`, `measurable_D` | standing | Measurability of coefficients (tacit in Øksendal). |
| `h.bounded`, `h.bounded_away_D` | source | Conditions from p. 88 (`bounded_away_D` is part of the bundled setting). |

## Conclusion, edge cases, and junk values

- **Gaussian process definition:** Mathlib's `IsGaussianProcess` requires that for every finite index set `I : Finset ℝ≥0`, the finite family `(M_t)_{t ∈ I}` has a Gaussian law (`HasGaussianLaw`, allowing singular covariance matrices, matching Appendix A).
- **Encoding of `ℝ^2`:** `ℝ × ℝ` is linearly homeomorphic to `EuclideanSpace ℝ (Fin 2)`.
- **No junk values:** `h.system` and `h.observation` ensure `X, Z` are measurable, adapted, and a.s. continuous.
- **Witness dependence:** No existential witnesses.

## Fidelity section check

The note's Fidelity section accurately documents the `IsLinearFilteringProblem` setting, Mathlib's `IsGaussianProcess`, and the `ℝ × ℝ` encoding.

## Verdict

PASS. `IsLinearFilteringProblem.isGaussianProcess` faithfully formalizes Øksendal's Lemma 6.2.3.
