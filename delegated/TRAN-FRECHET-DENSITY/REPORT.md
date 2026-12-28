# Report: `TRAN-FRECHET-DENSITY`

## Summary

Formalized and proved Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, lines 491–507, proof lines 541–555) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in `lean/AnalysisBase/Convex/FrechetDifferentialsDensity.lean` (namespace `AnalysisBase.Convex`), with exact signatures documented in `docs/proposals/TRAN-FRECHET-DENSITY.md`.

## What was stated and proved

For an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` and a function `f` continuous on `Ω`:

1. **`AnalysisBase.Convex.subset_closure_frechetSuperdiff_nonempty`**:
   `Ω ⊆ closure {x ∈ Ω | (frechetSuperdiff f x).Nonempty}`.
2. **`AnalysisBase.Convex.subset_closure_frechetSubdiff_nonempty`**:
   `Ω ⊆ closure {x ∈ Ω | (frechetSubdiff f x).Nonempty}`.
3. **`AnalysisBase.Convex.nonempty_frechetSuperdiff_nonempty`**:
   If `Ω.Nonempty`, then `{x ∈ Ω | (frechetSuperdiff f x).Nonempty}.Nonempty`.
4. **`AnalysisBase.Convex.nonempty_frechetSubdiff_nonempty`**:
   If `Ω.Nonempty`, then `{x ∈ Ω | (frechetSubdiff f x).Nonempty}.Nonempty`.

## Adherence to the book's proof

The proof follows Tran's proof (`chapter1-HJ.tex`, lines 541–555) step by step:
- Given `x₀ ∈ Ω` and `r > 0`, pick `ε ∈ (0, r)` with `closedBall x₀ ε ⊆ Ω`, and define the barrier `φ(z) = (ε² - ‖z - x₀‖²)⁻¹` on `ball x₀ ε`.
- Because `f` is continuous on the compact set `closedBall x₀ ε`, it is bounded above by `M`; choosing `δ ∈ (0, ε)` close to `ε` so `φ(z) > M - f(x₀) + ε⁻²` on `ball x₀ ε \ closedBall x₀ δ`, the maximum of `f - φ` on the compact ball `closedBall x₀ δ` is attained at `y ∈ closedBall x₀ δ ⊆ ball x₀ ε`, which is therefore a local maximum of `f - φ`.
- Differentiating `φ` at `y` gives `∇φ(y) = 2 (ε² - ‖y - x₀‖²)⁻² (y - x₀) ∈ D⁺f(y)`.
- The subdifferential case follows by applying the superdifferential theorem to `-f` via `isSupergradient_iff_neg_isSubgradient_neg`.

## Search of Mathlib and existing library

- `lean/AnalysisBase/Convex/FrechetDifferentials.lean` (from `TRAN-FRECHET-DIFFERENTIALS`) defines `frechetSuperdiff`, `frechetSubdiff`, and proves Proposition 1.10(a)–(c), explicitly noting that part (d) was left to this packet.

## Misprints noted in the source

- Proposition 1.10(d) (`chapter1-HJ.tex`, line 504) states that `Ω⁺` and `Ω⁻` are nonempty without stating `Ω ≠ ∅` (implicitly assumed since `x ∈ Ω` is fixed at line 492); our nonemptiness corollaries make `Ω.Nonempty` explicit.

## New definitions

None. All helper lemmas are `private`.

## Remaining work / uncertainties

None. All four theorems are proved without `sorry` or extra axioms.

## Verification

- `lake build AnalysisBase.Convex.FrechetDifferentialsDensity check_axioms`: passed (`check_axioms: OK (44 declarations)`).
- `python3 tools/mfg.py check`: passed (`check_replay: OK (17061 declarations in 726 modules)`, `check_axioms: OK (13460 declarations)`, `coherence: 986 notes, 0 problems`).
