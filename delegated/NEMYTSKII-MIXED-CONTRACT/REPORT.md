# Report: NEMYTSKII-MIXED-CONTRACT

## Files written

### `AnalysisBase.Lp.NemytskiiMixed` (`vault/AnalysisBase/Lp/`)
- `vault/AnalysisBase/Lp/Nemytskii-Mixed-Lp.md` — `AnalysisBase.Lp.memLp_nemytskii_mixed`
- `vault/AnalysisBase/Lp/Nemytskii-Mixed-Continuous.md` — `AnalysisBase.Lp.tendsto_nemytskii_mixed`
- `vault/AnalysisBase/Lp/Nemytskii-Mixed-Nonneg-Lp.md` — `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg`
- `vault/AnalysisBase/Lp/Nemytskii-Mixed-Nonneg-Continuous.md` — `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg`
- `vault/AnalysisBase/Lp/Nemytskii-Mixed-Vec-Lp.md` — `AnalysisBase.Lp.memLp_nemytskii_mixed_vec`
- `vault/AnalysisBase/Lp/Nemytskii-Mixed-Vec-Continuous.md` — `AnalysisBase.Lp.tendsto_nemytskii_mixed_vec`
- `vault/AnalysisBase/Lp/Nemytskii-Mixed-Nonneg-Vec-Lp.md` — `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg_vec`
- `vault/AnalysisBase/Lp/Nemytskii-Mixed-Nonneg-Vec-Continuous.md` — `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec`
- `Challenges/AnalysisBase/Lp/NemytskiiMixed.lean`
- `Challenges/AnalysisBase/Lp/NemytskiiMixed.json`

### `AnalysisBase.Convex.StrictMonotoneGradient` (`vault/AnalysisBase/Convex/`)
- `vault/AnalysisBase/Convex/Fderiv-StrictMono-Of-StrictConvexOn.md` — `AnalysisBase.Convex.fderiv_strictMono_of_strictConvexOn`
- `vault/AnalysisBase/Convex/StrictConvexOn-Of-Fderiv-StrictMono.md` — `AnalysisBase.Convex.strictConvexOn_of_fderiv_strictMono`
- `vault/AnalysisBase/Convex/Gradient-StrictMono-Inner-Of-StrictConvexOn.md` — `AnalysisBase.Convex.gradient_strictMono_inner_of_strictConvexOn`
- `vault/AnalysisBase/Convex/StrictConvexOn-Of-Gradient-StrictMono-Inner.md` — `AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_inner`
- `vault/AnalysisBase/Convex/Gradient-StrictMono-DotProduct-Of-StrictConvexOn.md` — `AnalysisBase.Convex.gradient_strictMono_dotProduct_of_strictConvexOn`
- `vault/AnalysisBase/Convex/StrictConvexOn-Of-Gradient-StrictMono-DotProduct.md` — `AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_dotProduct`
- `Challenges/AnalysisBase/Convex/StrictMonotoneGradient.lean`
- `Challenges/AnalysisBase/Convex/StrictMonotoneGradient.json`

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All 14 results from `docs/proposals/NEMYTSKII-MIXED.md` are proved in the two modules and covered by notes and challenges.
- **Unlisted headline results:** None.
- **Definitions blocking a challenge:** None. All 14 signatures use only Mathlib definitions.
- **Missing bibliography keys:** None (`Ekeland` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- `lake build Challenges.AnalysisBase.Lp.NemytskiiMixed` — succeeded (only expected `sorry` warnings and standard `Mathlib` module-system warning).
- `lake build Challenges.AnalysisBase.Convex.StrictMonotoneGradient` — succeeded (only expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All 8 Nemytskii statements extend Krasnosel'skii's superposition theorem (Ekeland & Témam, Proposition IV.1.1, p. 77) to two-exponent growth on arbitrary measure spaces and normed abelian groups, with finite positive exponents and genuine `eLpNorm`/`MemLp` predicates.
- All 6 strict-convexity / strict-monotonicity statements use explicit `HasFDerivAt` witnesses rather than totalized `fderiv`, avoiding any vacuity outside differentiability points.
- No uncertainties.
