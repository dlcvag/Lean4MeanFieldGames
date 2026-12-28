# Report: ET-PROJECTED-GRADIENT-CONTRACT

## Summary

Added the vault notes and challenge contract for `AnalysisBase.Convex.ProjectedGradient` (Ekeland–Témam, Chapter VII, §2.2, Lemmas VII.2.3 and VII.2.4).

## Files Created

- `vault/AnalysisBase/Convex/Projected-Gradient-Descent-Step.md` — `theorem` (`AnalysisBase.Convex.projected_gradient_descent_step`)
- `vault/AnalysisBase/Convex/Projected-Gradient-Minimizing-Sequence.md` — `theorem` (`AnalysisBase.Convex.projected_gradient_minimizing_sequence`)
- `Challenges/AnalysisBase/Convex/ProjectedGradient.lean` — standalone Mathlib challenge with both theorem signatures
- `Challenges/AnalysisBase/Convex/ProjectedGradient.json` — manifest targeting `AnalysisBase.Convex.ProjectedGradient`

## Checks

- `lake build Challenges.AnalysisBase.Convex.ProjectedGradient` succeeded cleanly (only expected `sorry` and `Mathlib` module-system warnings).

## Notes

- Both theorems use only Mathlib definitions, so no theorems are blocked from the challenge.
- `projected_gradient_minimizing_sequence` includes the upper step-size bound `c₁ * c₃ < 2` (omitted in eq. (2.56) on printed p. 204 of Ekeland–Témam but used in its proof on pp. 204–205) and `BddBelow (J '' C)` to ensure the infimum is finite.
