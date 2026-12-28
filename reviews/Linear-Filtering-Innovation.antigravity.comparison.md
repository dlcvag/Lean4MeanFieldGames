Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `IsLinearFilteringProblem` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026).

# Fidelity audit: `Linear-Filtering-Innovation`

**Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Innovation.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovation`
**Declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_isFilteringEstimate`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.memLp_innovation`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_increment_mul_eq_zero`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_sq`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_le`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess_innovation`
**Source:** Øksendal (6th edition, `MR2001996`), Lemma 6.2.5 (i), (ii), inclusion of (iii), (iv), printed pp. 89, 94.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Lemma 6.2.5 (printed pp. 89, 94):

- One-dimensional linear filtering problem (6.2.3)–(6.2.4), a version `X̂` of `P_{ℒ(Z, s)}(X_s)`, and the innovation process `N_t = Z_t - ∫_0^t G(s) X̂_s ds` (6.2.12).
- Conclusions:
  - A jointly measurable version `X̂` exists.
  - `N_t ∈ L^2(P)` for every `t ≥ 0`.
  - (i) `E[(N_{t_1} - N_{s_1})(N_{t_2} - N_{s_2})] = 0` for non-overlapping intervals `[s_1, t_1]`, `[s_2, t_2]`.
  - (ii) `E[N_t^2] = ∫_0^t D^2(s) ds`.
  - (iii) (inclusion) `ℒ(N, t) ⊆ ℒ(Z, t)` (equality is `Linear-Filtering-Innovation-Span`).
  - (iv) `N` is a Gaussian process.

## Lean signatures reviewed

All 6 declarations in `Challenges/AnalysisBase/Stochastic/LinearFilteringInnovation.lean`:

- `IsLinearFilteringProblem.exists_isFilteringEstimate`
- `IsLinearFilteringProblem.memLp_innovation`
- `IsLinearFilteringProblem.integral_innovation_increment_mul_eq_zero`
- `IsLinearFilteringProblem.integral_innovation_sq`
- `IsLinearFilteringProblem.linearClosedSpan_innovation_le`
- `IsLinearFilteringProblem.isGaussianProcess_innovation`

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{P : Measure Ω}` `[IsProbabilityMeasure P]` | source | Probability space `(Ω, ℱ, P)`. |
| `{X Z U V : ℝ≥0 → Ω → ℝ}` `{F C G D : ℝ≥0 → ℝ}` `{ℱ : Filtration ℝ≥0 mΩ}` | source | Data of the one-dimensional linear filtering problem. |
| `h : IsLinearFilteringProblem X Z U V F C G D ℱ P` (`brownian`, `ae_continuous_U`, `ae_continuous_V`, `system`, `observation`, `observation_zero`, `hasGaussianLaw_initial`, `measurable_F`, `measurable_C`, `measurable_G`, `measurable_D`, `bounded`, `bounded_away_D`) | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean` (`ae_continuous_U` and `ae_continuous_V` added per ST7). |
| `h.ae_continuous_U`, `h.ae_continuous_V` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motions `U` and `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `{Xhat}` `hXhat : IsFilteringEstimate X Z Xhat P` (`measurable`, `ae_eq_starProjection`) (thms 2–6) | ruled (docs/SPEC_CHANGES.md) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean`. |
| `t : ℝ≥0` (thms 2, 4, 5) | source | Time horizon `t ≥ 0`. |
| `{s₁ t₁ s₂ t₂ : ℝ≥0}` `h₁ : s₁ ≤ t₁` `h₂ : s₂ ≤ t₂` `hdisj : t₁ ≤ s₂ ∨ t₂ ≤ s₁` (thm 3) | source | Non-overlapping intervals (may share an endpoint) matching p. 89. |

## Conclusion, edge cases, and junk values

- **Non-vacuity:** Thm 1 proves existence of a jointly measurable `Xhat` satisfying `IsFilteringEstimate`, so thms 2–6 are non-vacuous.
- **No junk values:** Thm 2 establishes `MemLp (innovation Z Xhat G t) 2 P`, guaranteeing that the products and squares in thms 3 and 4 are integrable (no Bochner `0` junk values). Also `D` is measurable and locally bounded, so `∫ s, D s ^ 2 ∂(timeVolume 0 t)` is genuine.
- **Shared endpoint in (i):** When `t₁ = s₂` or `s₁ = t₁`, `h₁, h₂, hdisj` hold cleanly and match orthogonal increments.
- **Gaussian process (iv):** Mathlib's `IsGaussianProcess` allows singular covariance, matching Appendix A.
- **Witness dependence:** `Xhat` in thm 1 depends on `X, Z, P`.

## Fidelity section check

The note's Fidelity section accurately documents the setting, the split of (iii), the non-overlapping condition, `IsGaussianProcess`, and the added `L^2` target.

## Verdict

PASS. All six theorems faithfully formalize Øksendal's Lemma 6.2.5 (i), (ii), the inclusion of (iii), and (iv).
