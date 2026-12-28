# Report: CONVEX-FR

## Summary of Proofs

Implemented `lean/AnalysisBase/Convex/FenchelRockafellar.lean` proving all 5 target theorems in `Challenges/AnalysisBase/Convex/FenchelRockafellar.lean`:

1. **`AnalysisBase.Convex.weak_duality`**:
   - Proved that the conjugate of any proper function never takes the value `⊥` (`conjugate_ne_bot`).
   - Handled `⊤` cases explicitly and lifted finite values to `ℝ` to establish `-conjugate f (-(q.comp A)) - conjugate g q ≤ f x + g (A x)` for all `x` and `q`, then passed to the supremum over `q` and infimum over `x`.

2. **`AnalysisBase.Convex.perturbation_conjugate`**:
   - Proved that `t ↦ (r : EReal) - t` is an involution on `EReal` (`coe_sub_coe_sub_self`) and converts infima to suprema (`coe_sub_iInf`).
   - Decomposed `(q z : EReal) - (f x + g (A x + z))` into `((-(q.comp A)) x - f x) + (q (A x + z) - g (A x + z))` (`perturbation_integrand_eq`), reindexed via `Equiv.addLeft (A x)`, and separated the double supremum using `iSup_add_iSup_of_ne_bot`.

3. **`AnalysisBase.Convex.perturbation_proper_convex_supported`**:
   - Proved convexity of the real-height epigraph `{p : F × ℝ | V p.1 ≤ (p.2 : EReal)}` (`convex_epigraph_perturbation`) using `ε`-competitors in the defining infimum.
   - Used the continuity qualification condition to bound `V` above on a ball `Metric.ball 0 r` (`r > 0`), deduced `∀ z, V z ≠ ⊥` by convex combination toward `0` when `V 0 > ⊥`, deduced `ConvexOn ℝ {z | V z < ⊤} (fun z => (V z).toReal)` from epigraph convexity, and obtained a subgradient of `V` at `0` by geometric Hahn–Banach separation (`subdifferential_zero_nonempty_of_bdd_ball`).

4. **`AnalysisBase.Convex.continuity_qualification_iff`**:
   - Proved `→` from `ContinuousAt g (A x)` and openness of `Iio ⊤`.
   - Proved `←` by applying Baire's theorem (`interior_iUnion_of_isClosed`) on the open Baire subspace `U = interior {y | g y < ⊤}` covered by the closed sublevel sets `{y : U | g y.1 ≤ n}` to obtain a point `y₀ ∈ U` where `(g ·).toReal` is locally bounded above, and then invoking Mathlib's `ConvexOn.continuousOn_tfae` to conclude continuity on `U`.

5. **`AnalysisBase.Convex.fenchel_rockafellar`**:
   - Combined `perturbation_proper_convex_supported`, `perturbation_conjugate`, and `weak_duality` at `q ∈ subdifferential V 0`, where `conjugate V q = -V 0`.

## Mathlib Lemmas Used

- `geometric_hahn_banach_point_open`
- `Convex.interior` / `Convex.combo_interior_self_mem_interior`
- `ConvexOn.continuousOn_tfae`
- `interior_iUnion_of_isClosed` / `IsOpen.baireSpace`

## Verification

- `lake build AnalysisBase.Convex.FenchelRockafellar Challenges.AnalysisBase.Convex.FenchelRockafellar check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Convex/FenchelRockafellar.json`
- `lake exe check_axioms AnalysisBase.Convex.FenchelRockafellar`
