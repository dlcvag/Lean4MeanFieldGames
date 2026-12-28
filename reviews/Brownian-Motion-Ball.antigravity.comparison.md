Verdict: PASS

# Fidelity audit: `Brownian-Motion-Ball`

**Note:** `vault/AnalysisBase/Stochastic/Brownian-Motion-Ball.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionBall`
**Declarations:** `AnalysisBase.Stochastic.ae_firstExitTime_ball_add_brownian_ne_top`, `AnalysisBase.Stochastic.lintegral_firstExitTime_ball_add_brownian`, `AnalysisBase.Stochastic.ae_exists_add_brownian_mem_ball`, `AnalysisBase.Stochastic.measure_exists_add_brownian_mem_ball`
**Source:** Øksendal (6th edition, `MR2001996`), Example 7.4.2, printed pp. 127–128, (7.4.2) and (7.4.5).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Lean signatures reviewed

```lean
theorem ae_firstExitTime_ball_add_brownian_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 0 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (ha : ‖a‖ < R) :
    ∀ᵐ ω ∂P, firstExitTime (Metric.ball 0 R) 0 (fun t ↦ a + B t ω) ≠ ⊤

theorem lintegral_firstExitTime_ball_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 0 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (ha : ‖a‖ < R) :
    ∫⁻ ω, (firstExitTime (Metric.ball 0 R) 0 (fun t ↦ a + B t ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal ((R ^ 2 - ‖a‖ ^ 2) / n)

theorem ae_exists_add_brownian_mem_ball {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    (ha : R < ‖a‖) : ∀ᵐ ω ∂P, ∃ t > 0, a + B t ω ∈ Metric.ball 0 R

theorem measure_exists_add_brownian_mem_ball {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 2 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (ha : R < ‖a‖) :
    P {ω | ∃ t > 0, a + B t ω ∈ Metric.ball 0 R} =
      ENNReal.ofReal ((‖a‖ / R) ^ (2 - (n : ℤ)))
```

## Source comparison

Øksendal's Example 7.4.2 studies `n`-dimensional Brownian motion started at `a ∈ ℝⁿ` relative to the open ball `K = {x ; ‖x‖ < R}` (printed as `|x| < R`):

- For `a ∈ K`, letting `τ_K = inf {t > 0 ; B_t ∉ K}`, the example derives `E^a[τ_K] = (R^2 - |a|^2) / n` (7.4.2), which also yields `τ_K < ∞` a.s. (printed pp. 127–128).
- For `|a| > R > 0` (the book writes `b`), letting `T_K = inf {t > 0 ; B_t ∈ K}`, the example proves `P^b[T_K < ∞] = 1` for `n = 2` (7.4.5) and `P^b[T_K < ∞] = (|b| / R)^(2 - n)` for `n > 2` (printed p. 128).

All four Lean theorems match these statements directly:

1. `ae_firstExitTime_ball_add_brownian_ne_top`: `firstExitTime (Metric.ball 0 R) 0 (fun t ↦ a + B t ω) ≠ ⊤` a.s. matches `τ_K < ∞` a.s.
2. `lintegral_firstExitTime_ball_add_brownian`: `∫⁻ ω, (firstExitTime (Metric.ball 0 R) 0 (fun t ↦ a + B t ω) : ℝ≥0∞) ∂P = ENNReal.ofReal ((R ^ 2 - ‖a‖ ^ 2) / n)` matches (7.4.2). Since `0 ≤ ‖a‖ < R` and `0 < n`, `(R ^ 2 - ‖a‖ ^ 2) / n > 0`, so `ENNReal.ofReal` does not truncate.
3. `ae_exists_add_brownian_mem_ball`: `∃ t > 0, a + B t ω ∈ Metric.ball 0 R` is equivalent to `T_K < ∞` (since `T_K = inf {t > 0 ; a + B_t ∈ K}` is finite iff the set is nonempty). Matches (7.4.5) for `n = 2`.
4. `measure_exists_add_brownian_mem_ball`: `P {ω | ∃ t > 0, a + B t ω ∈ Metric.ball 0 R} = ENNReal.ofReal ((‖a‖ / R) ^ (2 - (n : ℤ)))` matches the `n > 2` formula. Since `0 < R < ‖a‖` and `2 - (n : ℤ) < 0`, the right-hand side is strictly in `(0, 1)`.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra for the probability space. |
| `{n : ℕ}` | source | Dimension `n` of Euclidean space `ℝⁿ` in Example 7.4.2 (`Fin 2` in part 3). |
| `(hn : 0 < n)` (parts 1, 2) | source | Example 7.4.2 considers `n ≥ 1`; prevents division by `0` in `(R ^ 2 - ‖a‖ ^ 2) / n` and trivial `n = 0`. |
| `(hn : 2 < n)` (part 4) | source | The transience case is explicitly `n > 2`. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | `n`-dimensional stochastic process representing Brownian motion started at `0`. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Filtered Brownian motion formulation from `AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim`: any filtration for which `B` is adapted with independent increments (generalizes the canonical Brownian filtration). |
| `{P : Measure Ω}` | source | Underlying measure of the probability space (`IsProbabilityMeasure P` is implied by `hB : IsFilteredPreBrownianMotion B ℱ P`). |
| `(hB : IsFilteredPreBrownianMotion B ℱ P)` | ruled (docs/SPEC_CHANGES.md) | Standard specification of an `n`-dimensional Brownian motion started at `0` for filtration `ℱ` (independent coordinates, adapted, increments independent of `ℱ s`). |
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of Brownian motion (Øksendal p. 15 standing convention). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | ruled (docs/SPEC_CHANGES.md) | Almost-sure path continuity of Brownian motion (Øksendal p. 15; matches `docs/STOCHASTIC_PLAN.md` §0 / ST4). |
| `{a : EuclideanSpace ℝ (Fin n)}` | source | Starting point of the Brownian motion `a + B_t`. |
| `{R : ℝ}` | source | Radius of the open ball `Metric.ball 0 R`. |
| `(ha : ‖a‖ < R)` (parts 1, 2) | source | Starting point lies inside the open ball `K`; implies `0 < R`. |
| `(hR : 0 < R)` (parts 3, 4) | source | Non-empty open ball radius for the hitting problem; prevents division by `0` in `‖a‖ / R`. |
| `(ha : R < ‖a‖)` (parts 3, 4) | source | Starting point lies outside the closed ball of radius `R`. |

## Edge cases and junk values

- **Starting point:** `B 0 =ᵐ[P] 0` follows from `IsFilteredPreBrownianMotion`, so `a + B_t` starts at `a` almost surely; `∀ᵐ ω ∂P`, `∫⁻`, and outer measure `P {ω | ...}` are unaffected on null sets.
- **No `untopA` or Bochner junk values:** Part 2 uses the Lebesgue integral `∫⁻` on `ℝ≥0∞` (coercing `WithTop ℝ≥0` to `ℝ≥0∞`), which handles `⊤` natively with no `untopA` or integrability side condition. Part 4 uses the measure `P` directly (outer measure if needed, though the event agrees a.s. with a measurable event).
- **Arithmetic bounds:** In parts 1–2, `0 ≤ ‖a‖ < R` implies `R > 0` and `R^2 - ‖a‖^2 > 0`, and `hn : 0 < n` avoids division by `0`. In parts 3–4, `0 < R < ‖a‖` ensures `‖a‖ / R > 1` and `(‖a‖ / R)^(2 - n) ∈ (0, 1)`.
- **Recurrence/transience phrasing:** `∃ t > 0, a + B t ω ∈ Metric.ball 0 R` matches `T_K < ∞` for `T_K = inf {t > 0 ; a + B_t ∈ K}` without needing to introduce a separate hitting-time definition.

## Fidelity section check

The note's Fidelity section accurately documents the use of `a + B_t`, `IsFilteredPreBrownianMotion` with joint measurability and a.s. continuity, the `∫⁻` formulation of `E^a[τ_K]`, the reading of `T_K < ∞` as `∃ t > 0, a + B t ω ∈ Metric.ball 0 R`, and the omission of the intermediate identity (7.4.3). No undisclosed weakening or excess hypothesis was found.

## Verdict

PASS. Every declaration faithfully formalizes Øksendal's Example 7.4.2 with no missing or spurious hypotheses and no junk-value pitfalls.
