Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and the `HasCharacteristicOperatorAt` conclusion of `hasCharacteristicOperatorAt_brownian_circle` is strengthened with `lintegral_firstExitTime_pos` (ST8) and `ae_firstExitTime_ne_top` (ST10) per `docs/SPEC_CHANGES.md` (20 Dec 2026).

# Fidelity audit: `Brownian-Motion-Circle-Characteristic-Operator`

**Note:** `vault/AnalysisBase/Stochastic/Brownian-Motion-Circle-Characteristic-Operator.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.CharacteristicOperatorCircle`
**Declarations:** `AnalysisBase.Stochastic.isItoDiffusion_brownian_circle`, `AnalysisBase.Stochastic.hasCharacteristicOperatorAt_brownian_circle`
**Source:** Øksendal (6th edition, `MR2001996`), Example 7.5.5, printed p. 130 (citing Example 5.1.4 and (5.1.13)).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Example 7.5.5 ("Brownian motion on the unit circle", printed p. 130), Øksendal considers:

- A 1-dimensional Brownian motion `B` (under Øksendal's standing convention from p. 15: adapted to a filtration, jointly measurable, a.s. continuous paths, `B_0 = 0` a.s., probability space `(Ω, ℱ, P)`).
- The 2-dimensional process `Y = (Y_1, Y_2)^T` from Example 5.1.4 satisfying (5.1.13):
  `dY_1 = -(1/2) Y_1 dt - Y_2 dB`, `dY_2 = -(1/2) Y_2 dt + Y_1 dB`.
  Equivalently `dY = b(Y) dt + σ(Y) dB` with `b(y_1, y_2) = (-(1/2) y_1, -(1/2) y_2)^T` and `σ(y_1, y_2) = (-y_2, y_1)^T` (so `a = (1/2) σ σ^T = (1/2) [[y_2^2, -y_1 y_2], [-y_1 y_2, y_1^2]]`).
- For starting point `y = (1, 0)` this is `(cos B_t, sin B_t)`; for any `y ∈ ℝ^2` the rotation of `y` by angle `B_t`, namely `(y_1 cos B_t - y_2 sin B_t, y_1 sin B_t + y_2 cos B_t)`, satisfies the same linear SDE started at `y`.
- For any `C^2` function `f : ℝ^2 → ℝ` (by Theorem 7.5.4), the characteristic operator `𝒜 f(y_1, y_2)` is defined and equals
  `(1/2) (y_2^2 ∂_11 f - 2 y_1 y_2 ∂_12 f + y_1^2 ∂_22 f - y_1 ∂_1 f - y_2 ∂_2 f)`.

## Lean signatures reviewed

```lean
theorem isItoDiffusion_brownian_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (y : EuclideanSpace ℝ (Fin 2)) :
    IsItoDiffusion
      (fun t ω ↦ !₂[y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0),
        y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0)])
      (fun z ↦ (-(1 / 2) : ℝ) • z) (fun z i _ ↦ ![-z 1, z 0] i) 0 y B ℱ P

theorem hasCharacteristicOperatorAt_brownian_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {y : EuclideanSpace ℝ (Fin 2)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY : IsItoDiffusion Y (fun z ↦ (-(1 / 2) : ℝ) • z) (fun z i _ ↦ ![-z 1, z 0] i) 0 y B ℱ P)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) :
    HasCharacteristicOperatorAt Y P f y
      ((y 1 ^ 2 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 0 1)) y
            (EuclideanSpace.single 0 1) -
          2 * y 0 * y 1 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 1 1)) y
            (EuclideanSpace.single 0 1) +
          y 0 ^ 2 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 1 1)) y
            (EuclideanSpace.single 1 1) -
          y 0 * fderiv ℝ f y (EuclideanSpace.single 0 1) -
          y 1 * fderiv ℝ f y (EuclideanSpace.single 1 1)) / 2)
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}` | source | 1-dimensional Brownian motion `B` in (5.1.13) and Example 7.5.5. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is adapted with independent increments (generalizes the canonical Brownian filtration). |
| `{P : Measure Ω}` | source | Probability measure (probability-space property is carried by `hB` / `hY.brownian`). |
| `(hB : IsFilteredPreBrownianMotion B ℱ P)` (`toIsPreBrownianMotion`: probability measure, `B 0 =ᵐ 0`, independent real pre-Brownian coordinates) | ruled (docs/SPEC_CHANGES.md) | `AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim` formalization of Brownian motion started at `0`. |
| `IsFilteredPreBrownianMotion.adapted` | standing | `B_t` is `ℱ_t`-measurable (Øksendal Section 3.3 / 4.2). |
| `IsFilteredPreBrownianMotion.indep_sub` | standing | Increment `B_t - B_s` is independent of `ℱ_s` for `s ≤ t`. |
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of `B` (Øksendal p. 15). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | ruled (docs/SPEC_CHANGES.md) | Almost-sure path continuity of `B` (Øksendal p. 15; ST4). |
| `y : EuclideanSpace ℝ (Fin 2)` | source | Starting point in `ℝ^2`; generalizes `(1, 0)` to arbitrary `y ∈ ℝ^2` (as Example 7.5.5 writes the formula for general `(y_1, y_2)`). |
| `{Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}` (thm 2) | source | The 2-dimensional diffusion process `Y` of Example 7.5.5. |
| `(hY : IsItoDiffusion Y ... 0 y B ℱ P)` (`exists_lipschitz`) | source | (7.1.5): linear `b(z) = -(1/2) z` and `σ(z) = (-z_1, z_0)^T` satisfy the Lipschitz bound. |
| `IsItoDiffusion.brownian` (and `measurable_brownian`, `ae_continuous_brownian`) | ruled (docs/SPEC_CHANGES.md) | Standard specification fields for `B` in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`. |
| `IsItoDiffusion.measurable`, `IsItoDiffusion.adapted` | standing | (5.2.4): joint measurability and adaptedness of the diffusion `Y`. |
| `IsItoDiffusion.ae_continuousOn` | standing | Almost-sure path continuity of `Y` on `[0, ∞)`. |
| `IsItoDiffusion.lintegral_sq_lt_top` | standing | (5.2.5): finite `L^2` energy `E ∫_0^T ‖Y_t‖^2 dt < ∞` for every `T`. |
| `IsItoDiffusion.ae_eq` | source | Integrated form of (5.1.13) / (7.1.4) started at `y` at time `0`. |
| `{f : EuclideanSpace ℝ (Fin 2) → ℝ}` (thm 2) | source | Test function on `ℝ^2` in Example 7.5.5. |
| `(hf : ContDiff ℝ 2 f)` (thm 2) | source | Theorem 7.5.4 hypothesis `f ∈ C^2` applied in Example 7.5.5. |

## Conclusion, edge cases, and junk values

- **Itô formula check for thm 1:** For `g_0(x) = y_0 cos x - y_1 sin x` and `g_1(x) = y_0 sin x + y_1 cos x`, we have `g_0' = -g_1`, `g_0'' = -g_0`, `g_1' = g_0`, `g_1'' = -g_1`. By Itô's formula, `d(g_0(B_t)) = -(1/2) g_0(B_t) dt - g_1(B_t) dB_t` and `d(g_1(B_t)) = -(1/2) g_1(B_t) dt + g_0(B_t) dB_t`. This matches `b(z) = -(1/2) z` and `σ(z) = (-z_1, z_0)^T` (`!2[...]` indexed by `0, 1`), with initial value `y` at `B_0 = 0` and uniformly bounded coordinates (so `lintegral_sq_lt_top` holds).
- **Operator formula check for thm 2:** In `diffusionOperator b σ f y`:
  - Drift term: `-(1/2) y_0 ∂_0 f - (1/2) y_1 ∂_1 f`.
  - Diffusion term: `(1/2) (σ_{00}^2 ∂_{00} f + σ_{00} σ_{10} ∂_{01} f + σ_{10} σ_{00} ∂_{10} f + σ_{10}^2 ∂_{11} f) = (1/2) (y_1^2 ∂_{00} f - y_0 y_1 (∂_{01} f + ∂_{10} f) + y_0^2 ∂_{11} f)`.
  - Since `f` is `C^2`, Schwarz's theorem gives `∂_{01} f = ∂_{10} f`, yielding `(y_1^2 ∂_{00} f - 2 y_0 y_1 ∂_{10} f + y_0^2 ∂_{11} f - y_0 ∂_0 f - y_1 ∂_1 f) / 2`. Note the ordering `fderiv ℝ (fun z ↦ fderiv ℝ f z (single 1 1)) y (single 0 1)` matches `∂_0 ∂_1 f`, equal to `∂_1 ∂_0 f` under `hf : ContDiff ℝ 2 f`.
- **Trap case `y = 0`:** Both `b(0) = 0` and `σ(0) = 0`, so `0` is a trap (`E[τ_U] = ∞` for all open `U ∋ 0`), and `HasCharacteristicOperatorAt` requires `a = 0`, which the formula yields; `lintegral_firstExitTime_pos` (ST8) still holds because `τ_U = ∞ > 0`, and `ae_firstExitTime_ne_top` (ST10) is vacuous when no open neighborhood has finite expected exit time.
- **No junk values:** `ContDiff ℝ 2 f` guarantees all Fréchet derivatives exist and are continuous at `y`. `b` and `σ` are linear, hence Lipschitz. With ST8 (`lintegral_firstExitTime_pos`) and ST10 (`ae_firstExitTime_ne_top`) added to `HasCharacteristicOperatorAt` (`docs/SPEC_CHANGES.md, 20 Dec 2026`), the strengthened conclusion also rules out `0 / 0 = 0` and `untopA` at `⊤` when `E[τ_U] < ∞`.
- **Witness dependence:** No existential witnesses in conclusions; both theorems state exact predicates for the given `y`, `B`, `Y`, `f`.

## Fidelity section check

The note's Fidelity section accurately notes the generalization to arbitrary starting point `y ∈ ℝ^2` (with `(1, 0)` giving `(cos B_t, sin B_t)`), the use of `IsItoDiffusion`, and the `C^2` regularity from Theorem 7.5.4.

## Verdict

PASS. Both theorems faithfully formalize Øksendal's Example 7.5.5, including the ST8 and ST10 strengthenings of `HasCharacteristicOperatorAt`.
