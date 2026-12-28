# Report: `TRAN-SUPERGRADIENT-LIPSCHITZ`

## Summary

Formalized Lemma 1.33 (*bounded supergradients imply global Lipschitz continuity*) from
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`,
lines 1638–1641) in `lean/AnalysisBase/Convex/SupergradientLipschitz.lean`, together with
its proposal in `docs/proposals/TRAN-SUPERGRADIENT-LIPSCHITZ.md`.

## Files Created

- `lean/AnalysisBase/Convex/SupergradientLipschitz.lean` (namespace `AnalysisBase.Convex`):
  - `lipschitzWith_of_forall_isSupergradient_norm_le`: if `u : EuclideanSpace ℝ (Fin n) → ℝ`
    is continuous (without assuming boundedness) and every `p` with `IsSupergradient u x p`
    satisfies `‖p‖ ≤ (C₁ : ℝ)` (`C₁ : ℝ≥0`), then `LipschitzWith C₁ u`.
  - `lipschitzWith_of_forall_isSubgradient_norm_le`: symmetric corollary for subgradients
    (`IsSubgradient u x p`), obtained by applying the supergradient theorem to `-u`.
- `docs/proposals/TRAN-SUPERGRADIENT-LIPSCHITZ.md`: design note recording the theorem
  statements, proof strategy, and reuse of existing `IsSupergradient` / `IsSubgradient`
  definitions.

## Proof Notes

Tran leaves Lemma 1.33 as Exercise 1.34 (`chapter1-HJ.tex`, line 1657), and there is no
solution for it in `appendix-HJ-problems.tex`. We prove it directly from `IsSupergradient`
using a smooth radial barrier:

- Assuming for contradiction that `u x₀ - u y₀ > (C₁ + ε) * ‖x₀ - y₀‖` for some `ε > 0`,
  we set `A = C₁ + ε`, `R = ‖x₀ - y₀‖ + 1`, and maximize
  `F(z) = u z - u y₀ - A * √(‖z - y₀‖² + δ²) - η / (R² - ‖z - y₀‖²)` on `ball y₀ R`.
- Using compactness of `closedBall y₀ R` to bound `u - u y₀` locally (so global boundedness
  of `u` is never needed), the barrier forces the maximum to be achieved at an interior
  point `zm ∈ ball y₀ R` with `‖zm - y₀‖ ≥ ρ` (chosen via continuity of `u` at `y₀`).
- At `zm`, `u - φ` has a local maximum, yielding `p = ∇φ(zm)` as a Fréchet supergradient
  of `u` at `zm` with `‖p‖ ≥ A * ρ / √(ρ² + δ²) > C₁`, contradicting the hypothesis.

## Definitions and Misprints

- No new public definitions were introduced; the statements reuse
  `AnalysisBase.Convex.IsSupergradient` and `AnalysisBase.Convex.IsSubgradient` from
  `AnalysisBase.Convex.SemiconcaveSupergradients` and Mathlib's `LipschitzWith`.
- No misprints were found in Lemma 1.33 / Exercise 1.34 of Tran's book.

## Verification

- `lake build AnalysisBase.Convex.SupergradientLipschitz check_axioms`: succeeded.
- `lake exe check_axioms AnalysisBase.Convex.SupergradientLipschitz`:
  `check_axioms: OK (28 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
