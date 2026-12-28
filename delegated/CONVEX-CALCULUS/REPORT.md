# CONVEX-CALCULUS Report

## Summary

Proved all six target theorems in `lean/AnalysisBase/Convex/Calculus.lean` with exact challenge signatures from `Challenges/AnalysisBase/Convex/Calculus.lean`:

1. `AnalysisBase.Convex.conjugate_indicator`: proved that for any nonempty set `C`, the conjugate of `(Cᶜ).indicator (fun _ => ⊤)` equals the support function `⨆ x ∈ C, (p x : EReal)`.
2. `AnalysisBase.Convex.conjugate_norm`: proved that the conjugate of `x ↦ (‖x‖ : EReal)` is `0` when `‖p‖ ≤ 1` and `⊤` when `1 < ‖p‖` (using `ContinuousLinearMap.opNorm_le_bound` to extract a direction exceeding `1`).
3. `AnalysisBase.Convex.conjugate_translate_add_linear`: proved the translation and linear perturbation formula `conjugate (fun x => f (x - a) + b x + c) p = conjugate f (p - b) + (p - b) a - c` for proper `f` by reindexing along `Equiv.addRight a` and pulling out the finite constant `(p - b) a - c`.
4. `AnalysisBase.Convex.distance_dual_max`: proved the dual distance representation `Metric.infDist x C = ⨆ (‖p‖ ≤ 1), (p x - ⨆ z ∈ C, p z)` with attainment on the closed dual unit ball by separating `Metric.ball x (Metric.infDist x C)` from `C` via `geometric_hahn_banach_open` when `0 < Metric.infDist x C` and normalizing the separating functional.
5. `AnalysisBase.Convex.conjugate_sum_attained`: proved that under the continuity qualification condition and `conjugate (f + g) p < ⊤`, there exists `q` attaining `conjugate (f + g) p = conjugate f (p - q) + conjugate g q = infConvolution (conjugate f) (conjugate g) p` via the perturbation value function `V(z) = ⨅ x, (f x - p x + g (x + z))` and its subgradient at `0`.
6. `AnalysisBase.Convex.infConvolution_subgradient_at_minimizer`: proved that at a finite attained decomposition `infConvolution f g x = f y + g (x - y)` of proper functions `f, g`, `p ∈ subdifferential (infConvolution f g) x ↔ p ∈ subdifferential f y ∧ p ∈ subdifferential g (x - y)`.

## Private Helpers Included

Since `AnalysisBase.Convex.Conjugate`, `AnalysisBase.Convex.Interfaces`, and `AnalysisBase.Convex.FenchelRockafellar` have not yet landed on `main` in this clone, private helper lemmas (`conjugate_ne_bot`, `infConvolution_eq_iInf`, `coe_sub_iInf`, `iSup_add_iSup_of_ne_bot`, `convex_epigraph_perturbation_id`, `subdifferential_zero_nonempty_of_bdd_ball`) were proved locally in `lean/AnalysisBase/Convex/Calculus.lean`.

## Verification

- `lake build AnalysisBase.Convex.Calculus Challenges.AnalysisBase.Convex.Calculus check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Convex/Calculus.json`
- `lake exe check_axioms AnalysisBase.Convex.Calculus`
