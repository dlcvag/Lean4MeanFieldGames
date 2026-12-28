# Report: WEAK-LSC

## Summary of Proof

Implemented `lean/AnalysisBase/Convex/WeakLowerSemicontinuity.lean` proving `AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto`:

- **Continuity of the convex integrand (`ConvexOn.continuousOn`):** Since `E` is finite-dimensional and `f : E → ℝ` is convex on `Set.univ`, `f` is continuous on `E`. Consequently, `x ↦ ENNReal.ofReal (θ x * f (v x))` is `AEMeasurable` for every `v : Lp E p μ` (`aemeasurable_ofReal_mul_comp`).
- **Convexity of sublevel sets (`convex_sublevel_lintegral`):** For every `c : ℝ≥0∞`, the sublevel set `S_c = {v : Lp E p μ | ∫⁻ x, ENNReal.ofReal (θ x * f (v x)) ∂μ ≤ c}` is convex by pointwise convexity of `f`, nonnegativity of `θ` and `f`, and linearity of the Lebesgue integral (`lintegral_add_left'`, `lintegral_const_mul''`).
- **Norm closedness of sublevel sets (`isClosed_sublevel_lintegral`):** If `v_n → w` in `Lp E p μ` with `v_n ∈ S_c`, then `tendstoInMeasure_of_tendsto_Lp` and `TendstoInMeasure.exists_seq_tendsto_ae` yield a subsequence `v_{ns k}` converging a.e. to `w`. Continuity of `f` and Fatou's lemma (`lintegral_liminf_le'`) give `w ∈ S_c`.
- **Weak lower semicontinuity via Hahn–Banach (`geometric_hahn_banach_closed_point`):** If `liminf_n Φ(u_n) < Φ(u₀)`, choosing `c` strictly between `liminf_n Φ(u_n)` and `Φ(u₀)` (`exists_between`) yields `u₀ ∉ S_c`. Separating `u₀` from the closed convex set `S_c` via `geometric_hahn_banach_closed_point` produces `g : StrongDual ℝ (Lp E p μ)` and `s : ℝ` with `g < s` on `S_c` and `s < g u₀`. Weak convergence `g(u_n) → g(u₀)` implies `u_n ∉ S_c` eventually, so `c ≤ Φ(u_n)` eventually and hence `c ≤ liminf_n Φ(u_n)`, a contradiction.

## Mathlib Lemmas Used

- `ConvexOn.continuousOn`
- `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`
- `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`
- `MeasureTheory.lintegral_liminf_le'`
- `geometric_hahn_banach_closed_point`

## Verification

- `lake build AnalysisBase.Convex.WeakLowerSemicontinuity Challenges.AnalysisBase.Convex.WeakLowerSemicontinuity check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Convex/WeakLowerSemicontinuity.json`
- `lake exe check_axioms AnalysisBase.Convex.WeakLowerSemicontinuity`
