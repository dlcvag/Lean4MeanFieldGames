# Report: `TRAN-LIPSCHITZ-MOLLIFICATION`

## Summary

Formalized all mollification facts for Lipschitz functions and Jensen's inequality for the
mollified gradient used in the proof of Theorem 2.32 (`chapter2-HJ.tex`, lines 1170–1204) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in
`lean/AnalysisBase/Sobolev/LipschitzMollification.lean`, together with its proposal in
`docs/proposals/TRAN-LIPSCHITZ-MOLLIFICATION.md`.

## Files Created

- `docs/proposals/TRAN-LIPSCHITZ-MOLLIFICATION.md`: proposed note names, readable statements, and
  exact Lean signatures.
- `lean/AnalysisBase/Sobolev/LipschitzMollification.lean` (namespace `AnalysisBase.Sobolev`):
  - `contDiff_mollify_lipschitz`: smoothness `ContDiff ℝ (⊤ : ℕ∞) (ρ ⋆ u)`.
  - `lipschitzWith_mollify`: preservation of the Lipschitz constant `LipschitzWith K (ρ ⋆ u)`.
  - `abs_mollify_sub_le`: uniform `K * ε` approximation `|(ρ ⋆ u) x - u x| ≤ K * ε`.
  - `gradient_mollify_eq_integral`, `gradient_mollify_eq_integral_sub`: gradient identity
    `gradient (ρ ⋆ u) x = ∫ y, ρ (x - y) • gradient u y = ∫ y, ρ y • gradient u (x - y)`.
  - `convexOn_map_gradient_mollify_le`, `convexOn_map_gradient_mollify_le_sub`: Jensen's
    inequality `Φ (gradient (ρ ⋆ u) x) ≤ ∫ y, ρ (x - y) * Φ (gradient u y)` for convex `Φ`.
  - `convexOn_map_gradient_mollify_modulus_le`: Jensen's inequality with an `x`-dependent modulus
    bound `ω`, matching lines 1188–1197 of `chapter2-HJ.tex`.

## Existing Library / Mathlib Reuse

- Reused `AnalysisBase.Sobolev.lipschitz_weak_gradient`
  (`lean/AnalysisBase/Sobolev/LipschitzWeak.lean`, line 76), which already bundles Rademacher's
  theorem (`LipschitzWith.ae_differentiableAt`), local integrability and a.e. `K`-boundedness of
  the gradient, and integration by parts against `C¹` compactly supported test functions.
- Reused Mathlib's `HasCompactSupport.contDiff_convolution_left`,
  `HasCompactSupport.hasFDerivAt_convolution_left`, `ConvexOn.map_integral_le`, and
  `integral_withDensity_eq_integral_toReal_smul`.

## Note on Junk Values

- `gradient u` defaults to `0` at points where `u` is not differentiable. By Rademacher's theorem
  (`LipschitzWith.ae_differentiableAt`), the set of non-differentiability points has Lebesgue
  measure zero, so the value of `gradient u` there does not affect any integral against `volume`
  or the absolutely continuous probability measure `volume.withDensity (fun y => ENNReal.ofReal (ρ (x - y)))`.

## Definitions, Misprints, and Remaining Items

- No new public definitions were introduced.
- No misprints were found in lines 1158–1205 of `chapter2-HJ.tex`.
- Nothing is left unproved.

## Verification

- `lake build AnalysisBase.Sobolev.LipschitzMollification check_axioms`: succeeded with zero
  warnings (besides the standard `import Mathlib` module-system notice).
- `lake exe check_axioms AnalysisBase.Sobolev.LipschitzMollification`:
  `check_axioms: OK (44 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
