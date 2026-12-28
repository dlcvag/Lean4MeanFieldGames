# Report: `TRAN-STRICT-EXTREMA`

## Summary

Stated and proved Lemma 1.12 (`Stability lemma`) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`, lines 624–629; proof lines 632–652), on `EuclideanSpace ℝ (Fin n)`, in both the ball form and the subsequence form, for both strict local maxima and strict local minima.

## Files Created

- `lean/PDEBase/HamiltonJacobi/StrictExtremaStability.lean` (namespace `PDEBase.HamiltonJacobi`)
- `docs/proposals/TRAN-STRICT-EXTREMA.md`
- `delegated/TRAN-STRICT-EXTREMA/REPORT.md`

## What Was Stated and Proved

1. `PDEBase.HamiltonJacobi.eventually_exists_isLocalMax_in_ball_of_strictLocalMax`:
   For continuous `u k`, `φ` on `EuclideanSpace ℝ (Fin n)` with `TendstoLocallyUniformly u v atTop` and `∀ᶠ y in 𝓝[≠] x₀, v y - φ y < v x₀ - φ x₀`, for every `r > 0`, eventually in `k` there exists `x ∈ Metric.ball x₀ r` with `IsLocalMax (fun y => u k y - φ y) x`. Follows Tran's compactness-on-sphere and uniform-convergence-on-closed-ball proof (lines 632–647) step by step (with a degenerate `sphere x₀ r₁ = ∅` branch for `n = 0`).
2. `PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax`:
   Deduced from (1) via Tran's inductive subsequence construction at radii `1 / (j + 1)` (lines 648–651): yields `x : ℕ → EuclideanSpace ℝ (Fin n)` and strictly increasing `σ : ℕ → ℕ` such that eventually `u k - φ` has a local maximum at `x k` and `Tendsto (x ∘ σ) atTop (𝓝 x₀)`.
3. `PDEBase.HamiltonJacobi.eventually_exists_isLocalMin_in_ball_of_strictLocalMin`:
   Ball form for strict local minima, deduced from (1) by negating `u`, `v`, `φ`.
4. `PDEBase.HamiltonJacobi.exists_isLocalMin_subseq_tendsto_of_strictLocalMin`:
   Subsequence form for strict local minima, deduced from (2) by negating `u`, `v`, `φ`.

## Differences from the Book

- Stated for a sequence `u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ` (`TendstoLocallyUniformly u v atTop`) rather than a continuous parameter `ε → 0⁺`.
- Stated for continuous `φ` rather than `C¹`, since the proof only uses continuity of `φ`, and without the normalization `v x₀ = φ x₀`.

## What Mathlib or the Library Already Had

- Searched `.lake/packages/mathlib` and `lean/PDEBase/HamiltonJacobi/` for stability of strict local extrema under locally uniform convergence; neither had this lemma.
- Used Mathlib's `TendstoLocallyUniformly`, `isCompact_sphere`, `isCompact_closedBall`, `IsCompact.exists_isMaxOn`, and `IsLocalMax` / `IsLocalMin`.

## Deviation from the Book's Proof

None. The proof follows Tran's proof (`chapter1-HJ.tex`, lines 632–652) step by step (handling the `n = 0` empty-sphere edge case separately).

## Misprints Found

None in Lemma 1.12 (`chapter1-HJ.tex`, lines 624–652).

## New Definitions

None.

## What Is Left

Nothing. All four theorems are stated and proved without `sorry`.

## Verification

- `lake build PDEBase.HamiltonJacobi.StrictExtremaStability check_axioms`: passed with no errors or warnings (other than the standard `import Mathlib` module-system notice).
- `lake exe check_axioms PDEBase.HamiltonJacobi.StrictExtremaStability`: `check_axioms: OK (7 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (16837 declarations in 693 modules)`, `check_axioms: OK (13236 declarations)`, both PDFs built, `coherence: 686 notes, 0 problems`).

## Uncertainties

None.
