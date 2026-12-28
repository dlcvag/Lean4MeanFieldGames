# Report: `TRAN-FRECHET-TOUCHING`

## Summary

Formalized and proved Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407, proof lines 409–458) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in `lean/PDEBase/HamiltonJacobi/FrechetTouching.lean` (namespace `PDEBase.HamiltonJacobi`), with exact signatures documented in `docs/proposals/TRAN-FRECHET-TOUCHING.md`.

## What was stated and proved

For an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)`, a function `f` continuous on `Ω`, `x ∈ Ω`, and `p ∈ EuclideanSpace ℝ (Fin n)`:

1. **`PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`** (globally `C¹` form):
   `p ∈ AnalysisBase.Convex.frechetSuperdiff f x ↔ ∃ φ, ContDiff ℝ 1 φ ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x`.
2. **`PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax`** (`C¹(Ω)` form):
   `p ∈ AnalysisBase.Convex.frechetSuperdiff f x ↔ ∃ φ, ContDiffOn ℝ 1 φ Ω ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x`.
3. **`PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiff_isLocalMin`** (globally `C¹` form):
   `p ∈ AnalysisBase.Convex.frechetSubdiff f x ↔ ∃ φ, ContDiff ℝ 1 φ ∧ gradient φ x = p ∧ IsLocalMin (fun y => f y - φ y) x`.
4. **`PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin`** (`C¹(Ω)` form):
   `p ∈ AnalysisBase.Convex.frechetSubdiff f x ↔ ∃ φ, ContDiffOn ℝ 1 φ Ω ∧ gradient φ x = p ∧ IsLocalMin (fun y => f y - φ y) x`.

## Adherence to the book's proof

The proof follows Tran's proof (`chapter1-HJ.tex`, lines 409–458):
- Forward direction (`⇒`): multiplying the centered remainder `f(x + h) - f(x) - ⟪p, h⟫` by a smooth bump cutoff `χ` supported inside `Ω` produces a globally continuous `u₀` with `u₀ 0 = 0` and `0 ∈ D⁺u₀(0)`. Forming the radial modulus `σ(r) = sup_{‖y‖ ≤ r} max(u₀(y), 0) / ‖y‖` (with `σ(0) = 0`) handles both cases `limsup < 0` and `limsup = 0` uniformly; integrating `ρ(r) = ∫_r^{2r} σ(s) ds` yields `φ(y) = f(x) + ⟪p, y - x⟫ + ρ(‖y - x‖)` which is globally `C¹`, satisfies `∇φ(x) = p`, and touches `f` from above near `x`.
- Reverse direction (`⇐`): direct from `HasFDerivAt` and `IsLocalMax`.
- Subdifferential/local-minimum half: deduced from the superdifferential half applied to `-f` via `AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg`.

## Search of Mathlib and existing library

- `lean/AnalysisBase/Convex/FrechetDifferentials.lean` (from `TRAN-FRECHET-DIFFERENTIALS`) provides `frechetSuperdiff`, `frechetSubdiff`, `IsSubgradient`, and `isSupergradient_iff_neg_isSubgradient_neg`.
- `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean` provides `exists_contDiff_one_touching_above` / `exists_contDiff_one_touching_below` only at points of differentiability (`DifferentiableAt ℝ u x₀`), not for general Fréchet sub-/supergradients `p ∈ D^± f(x)`.

## Misprints noted in the source

- `chapter1-HJ.tex`, proof of Theorem 1.8, lines 414, 416, 417, 421, 453: the statement names the function `f`, while these lines in the proof write `u` instead of `f`. Our formalization uses `f` throughout.
- `chapter1-HJ.tex`, line 426: in the definition of `σ(r)`, `y = x` must be excluded (and taking the positive part `max(·, 0)` ensures `σ(r) ≥ 0` and handles the `limsup < 0` case uniformly).

## New definitions

None. All helper lemmas are `private`.

## Remaining work / uncertainties

None. All four theorems are proved without `sorry` or extra axioms.

## Verification

- `lake build PDEBase.HamiltonJacobi.FrechetTouching check_axioms`: passed (`check_axioms: OK (52 declarations)`).
- `python3 tools/mfg.py check`: passed (`check_replay: OK (17069 declarations in 726 modules)`, `check_axioms: OK (13468 declarations)`, `coherence: 986 notes, 0 problems`).
