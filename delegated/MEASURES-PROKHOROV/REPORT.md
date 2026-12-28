# MEASURES-PROKHOROV Report

## What was done

1. **Proposal (`docs/proposals/MEASURES-PROKHOROV.md`):**
   - Wrote proposed statements, source citations with textbook theorem/lemma numbers and printed pages (`Santambrogiobook`, `Ambrosiogiglisav`, `Bog07`), mathematical/non-vacuity notes, and exact Lean signatures in `namespace AnalysisBase.Transport` for all three target notes:
     - `Prokhorov-Theorem` (`AnalysisBase.Transport.isCompact_closure_iff_isTightMeasureSet`): on a Polish Borel space `X`, `IsCompact (closure S)` in `ProbabilityMeasure X` is equivalent to `IsTightMeasureSet` for the coerced set of Borel measures.
     - `Probability-Measures-Compact` (`AnalysisBase.Transport.compactSpace_probabilityMeasure`): on a compact metric Borel space `X`, `CompactSpace (ProbabilityMeasure X)`.
     - `Integral-Lsc-Narrow` (`AnalysisBase.Transport.lowerSemicontinuous_integral_narrow`): on a metric Borel space `X`, for any `f : X → EReal` with `LowerSemicontinuous f` and `∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x`, the extended Lebesgue integral functional
       `fun μ : ProbabilityMeasure X => ((∫⁻ x, (f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal)`
       is narrowly lower semicontinuous.
   - No new `Spec/` definitions or new bibliography keys were required.

2. **Proofs (`lean/AnalysisBase/Transport/NarrowConvergence.lean`):**
   - `isCompact_closure_iff_isTightMeasureSet`: proved by upgrading `[PolishSpace X]` via `upgradeIsCompletelyMetrizable X` and combining Mathlib's `MeasureTheory.isTightMeasureSet_of_isCompact_closure` and `isCompact_closure_of_isTightMeasureSet`.
   - `compactSpace_probabilityMeasure`: thin restatement of Mathlib's `instCompactSpaceProbabilityMeasure`.
   - `lowerSemicontinuous_integral_narrow`: proved by:
     1. Constructing a monotone dyadic step-function approximation `dyadicOpenApprox g n` from below for nonnegative `g : X → ℝ≥0∞` using strict superlevel sets `{y | (k + 1) / 2^n < g y}` (which are open when `g` is lower semicontinuous), proving `dyadicOpenApprox_mono` and `iSup_dyadicOpenApprox`.
     2. Combining monotone convergence (`lintegral_iSup`) with Portmanteau's open-set lower semicontinuity (`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`) to obtain narrow lower semicontinuity of `μ ↦ ∫⁻ x, g x ∂μ` on any `[TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [OpensMeasurableSpace X]` (`lowerSemicontinuous_lintegral_ennreal`).
     3. Shifting `f : X → EReal` by `C = max (-c) 0 ≥ 0` to reduce the `EReal` positive-minus-negative Lebesgue integral on `ProbabilityMeasure X` to `((∫⁻ x, (f x + C).toENNReal ∂μ : ℝ≥0∞) : EReal) + (-C : EReal)`.
   - Verified that every theorem signature in `lean/AnalysisBase/Transport/NarrowConvergence.lean` matches `docs/proposals/MEASURES-PROKHOROV.md` character for character, with zero `sorry`, `axiom`, `native_decide`, `unsafe`, `extern`, or metaprogramming.

## Uncertainties and design choices

- **Extended `EReal` Lebesgue integral vs. real Bochner integral in `Integral-Lsc-Narrow`:**
  Stating narrow lower semicontinuity with Mathlib's real Bochner integral `∫ x, f x ∂μ` without assuming `Integrable f μ` is false due to Lean's junk value `0` for non-integrable functions (e.g., $f(x) = x^2$ on $\mathbb{R}$ with $\mu_n = \frac{1}{n}\nu + (1 - \frac{1}{n})\delta_1 \to \delta_1$ narrowly for a Cauchy law $\nu$, giving `∫ x, x^2 ∂μ_n = 0` while `∫ x, x^2 ∂δ_1 = 1`). Conversely, assuming `Integrable f μ` for every $\mu$ in advance defeats the main optimal-transport application (proving Kantorovich existence, where narrow lower semicontinuity is applied before knowing the limit or minimizing plan has finite cost, and where $+\infty$-valued costs are standard). Writing the integral in `EReal` as positive-part minus negative-part `lintegral`s avoids both issues, introduces no new definitions, and never encounters `⊤ - ⊤` because `c ≤ f x` forces `∫⁻ x, (-f x).toENNReal ∂μ ≤ ENNReal.ofReal (-c) < ⊤`.
- **Domain of `Integral-Lsc-Narrow`:**
  Santambrogio's Lemma 1.6 is stated on finite nonnegative measures $\mathcal{M}_+(X)$, whereas Ambrosio–Gigli–Savaré Lemma 5.1.7 is stated on $\mathcal{P}(X)$. We stated `lowerSemicontinuous_integral_narrow` on `ProbabilityMeasure X` (where constant shifts integrate to constants); this domain choice is noted explicitly in `docs/proposals/MEASURES-PROKHOROV.md`.

## Surprises

- **`OrderBot EReal` vacuity:** Because `EReal` has `⊥ = -∞`, writing `BddBelow (Set.range f)` for `f : X → EReal` is vacuously satisfied by every function (even identically $-\infty$). Using `∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x` avoids this trap cleanly.
- **No narrow LSC of `lintegral` in pinned Mathlib (`v4.35.0`):** Mathlib's `Portmanteau.lean` proves open/closed set Portmanteau inequalities and bounded-continuous convergence, and `ProbabilityMeasure.lean` proves bounded continuous integral continuity, but narrow lower semicontinuity of `∫⁻ x, g x ∂μ` for lower semicontinuous `g : X → ℝ≥0∞` is not yet in Mathlib `v4.35.0` (Mathlib's `SimpleFunc.eapprox` uses `≤` preimages `Set.Ici`, which are closed rather than open for LSC functions, so a strict-inequality dyadic approximation was needed).
