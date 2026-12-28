# LP-LUSIN Report

## Summary of Work

Implemented `lean/AnalysisBase/Lp/Lusin.lean` and wrote `docs/proposals/LP-LUSIN.md` in namespace `AnalysisBase.Lp` covering the three requested theorems from Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), Sections 1.2–1.3:

1. **Theorem 1.14 (`AnalysisBase.Lp.lusin_theorem`, note `Lusin-Theorem`, printed p. 21, PDF p. 37):**
   - Stated for a locally finite Borel measure `μ` on `EuclideanSpace ℝ (Fin n)`, a measurable function `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`, a measurable set `A` with `μ A ≠ ∞`, and `ε : ℝ≥0∞` with `0 < ε`.
   - Proved directly using a countable topological basis `b : ℕ → Set (EuclideanSpace ℝ (Fin m))` (`TopologicalSpace.exists_seq_basis`) and inner regularity (`MeasurableSet.exists_isCompact_sdiff_lt`) applied to `A ∩ f ⁻¹' b k` and `A \ f ⁻¹' b k` with geometric tolerances summing to `min ε 1 / 2 < ε`. On the compact intersection `K = ⋂ k, (K₁ k ∪ K₂ k)`, each basic preimage `f ⁻¹' b k ∩ K` equals `(K₂ k)ᶜ ∩ K`, which is relatively open in `K` since `K₂ k` is compact and hence closed, yielding `ContinuousOn f K` via `IsTopologicalBasis.continuousOn_iff`.

2. **Theorem 1.15 (`AnalysisBase.Lp.lusin_continuous_approximation`, note `Lusin-Continuous-Approximation`, printed p. 22, PDF p. 38):**
   - Stated in the same setting as Theorem 1.14.
   - Proved by applying `lusin_theorem` to obtain a compact `K ⊆ A` with `μ (A \ K) < ε` and `ContinuousOn f K`, transporting `Pi.instTietzeExtension` across `(EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph` via `TietzeExtension.of_homeo`, and applying `ContinuousMap.exists_restrict_eq` to extend `K.domRestrict f` to a globally continuous map `g` agreeing with `f` on `K`.

3. **Theorem 1.20 (`AnalysisBase.Lp.dominated_convergence_variable_dominators`, note `Dominated-Convergence-Variable-Dominators`, printed p. 28, PDF p. 44):**
   - Stated on a general measure space `(α, μ)` for `AEStronglyMeasurable` functions `f k` and `Integrable` functions `g k, g₀`.
   - Proved by applying Mathlib's `tendsto_integral_of_dominated_convergence` with the fixed integrable dominator `2 * g₀` twice: first to `G k = g k + g₀ - |g k - g₀|` (Scheffé's trick, showing `∫ |g k - g₀| ∂μ → 0`), and second to `H k = max (|f k - f₀| - |g k - g₀|) 0` (showing `∫ H k ∂μ → 0`), then concluding `∫ |f k - f₀| ∂μ → 0` by squeezing.

## Verification

- `lake build AnalysisBase.Lp.Lusin check_axioms` passed with zero warnings on `Lusin.lean`.
- `lake exe check_axioms AnalysisBase.Lp.Lusin` passed.
- `python3 tools/mfg.py check` passed.
