Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `IsLinearFilteringProblem` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026).

# Fidelity audit: `Linear-Filtering-Innovation-Span`

**Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Innovation-Span.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovationSpace`
**Declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_eq`
**Source:** Øksendal (6th edition, `MR2001996`), Lemma 6.2.5 (iii), printed p. 94.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Lemma 6.2.5 (iii) (printed p. 94):

- One-dimensional linear filtering problem (6.2.3)–(6.2.4), a version `X̂` of `P_{ℒ(Z, s)}(X_s)`, and the innovation process `N_t = Z_t - ∫_0^t G(s) X̂_s ds` (6.2.12).
- Conclusion: `ℒ(N, t) = ℒ(Z, t)` for all `t ≥ 0`.

## Lean signature reviewed

```lean
theorem IsLinearFilteringProblem.linearClosedSpan_innovation_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    linearClosedSpan (innovation Z Xhat G) P t = linearClosedSpan Z P t
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{P : Measure Ω}` `[IsProbabilityMeasure P]` | source | Probability space `(Ω, ℱ, P)`. |
| `{X Z U V : ℝ≥0 → Ω → ℝ}` `{F C G D : ℝ≥0 → ℝ}` `{ℱ : Filtration ℝ≥0 mΩ}` | source | Data of the one-dimensional linear filtering problem. |
| `h : IsLinearFilteringProblem X Z U V F C G D ℱ P` (`brownian`, `ae_continuous_U`, `ae_continuous_V`, `system`, `observation`, `observation_zero`, `hasGaussianLaw_initial`, `measurable_F`, `measurable_C`, `measurable_G`, `measurable_D`, `bounded`, `bounded_away_D`) | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean` (`ae_continuous_U` and `ae_continuous_V` added per ST7). |
| `h.ae_continuous_U`, `h.ae_continuous_V` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motions `U` and `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `{Xhat}` `hXhat : IsFilteringEstimate X Z Xhat P` (`measurable`, `ae_eq_starProjection`) | ruled (docs/SPEC_CHANGES.md) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean`. |
| `t : ℝ≥0` | source | Time horizon `t ≥ 0`. |

## Conclusion, edge cases, and junk values

- **Exact submodule equality:** `linearClosedSpan` gives closed submodules of `Lp ℝ 2 P`; equality of submodules matches `ℒ(N, t) = ℒ(Z, t)` exactly.
- **Case `t = 0`:** `N 0 = Z 0 = 0`, so both sides equal the span of `1`.
- **Non-vacuity:** A version `Xhat` exists by `exists_isFilteringEstimate` (`Linear-Filtering-Innovation`).
- **Witness dependence:** No existential witnesses.

## Fidelity section check

The note's Fidelity section accurately documents the setting, the submodule equality, and why (iii) is separated into its own challenge.

## Verdict

PASS. `IsLinearFilteringProblem.linearClosedSpan_innovation_eq` faithfully formalizes Øksendal's Lemma 6.2.5 (iii).
