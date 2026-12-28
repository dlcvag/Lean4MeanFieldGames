# Report: `TRAN-SUP-CONVOLUTION`

## Summary

Formalized Definition F.1 (`appendix-sup-convolution.tex`, lines 22–35), the inf/sup duality
remark (lines 39–43), and all three parts of Proposition F.2 (lines 46–61; proof at lines 66–109)
from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, together with the
inf-convolution duals via `-u` and a bridge lemma to `AnalysisBase.Convex.infConvolution`.

## Files Created

- `docs/proposals/TRAN-SUP-CONVOLUTION.md`: proposed note names, readable statements, and exact
  Lean signatures for all definitions and theorems.
- `lean/AnalysisBase/Convex/QuadraticSupConvolution.lean` (namespace `AnalysisBase.Convex`):
  - `quadraticSupConvolution`, `quadraticInfConvolution` (Definition F.1)
  - `quadraticInfConvolution_eq_neg_quadraticSupConvolution` (Remark after Definition F.1)
  - `coe_quadraticInfConvolution_eq_infConvolution` (bridge to extended-real `infConvolution`)
  - `quadraticSupConvolution_bounds`, `quadraticInfConvolution_bounds` (Proposition F.2(i) and dual)
  - `convexOn_quadraticSupConvolution_add_sq`, `isSemiconcaveWith_neg_quadraticSupConvolution`
    (Proposition F.2(ii) in both convexity and `IsSemiconcaveWith` forms)
  - `concaveOn_quadraticInfConvolution_sub_sq`, `isSemiconcaveWith_quadraticInfConvolution`
    (inf-convolution duals of Proposition F.2(ii))
- `lean/AnalysisBase/Convex/QuadraticSupConvolutionDifferentials.lean` (namespace `AnalysisBase.Convex`):
  - `exists_quadraticSupConvolution_eq_sub` (attainment of the sup-convolution for upper
    semicontinuous bounded `u`, with `‖y - x‖² / (2ε) ≤ 2M`)
  - `quadraticSupConvolution_isSupergradient_norm_le_and_shift` (Proposition F.2(iii))
  - `quadraticInfConvolution_neg_isSupergradient_norm_le_and_shift` (inf-convolution dual via `-u`)

## Existing Library / Mathlib Reuse

- Reused `AnalysisBase.Convex.infConvolution` (`lean/AnalysisBase/Spec/Convex/Basic.lean`, line 41)
  in the bridge lemma `coe_quadraticInfConvolution_eq_infConvolution`, without modifying `Spec/`.
- Reused `AnalysisBase.Convex.IsSemiconcaveWith` and `AnalysisBase.Convex.IsSupergradient`
  (`lean/AnalysisBase/Convex/SemiconcaveSupergradients.lean`, lines 39 and 43).
- Reused Mathlib's `UpperSemicontinuousOn.exists_isMaxOn` for attainment on a compact ball.
- No existing real-valued quadratic sup-/inf-convolution existed in Mathlib or `lean/`.

## New Definitions (Requiring Owner Approval)

1. `AnalysisBase.Convex.quadraticSupConvolution` (`lean/AnalysisBase/Convex/QuadraticSupConvolution.lean`)
2. `AnalysisBase.Convex.quadraticInfConvolution` (`lean/AnalysisBase/Convex/QuadraticSupConvolution.lean`)

No new subdifferential predicate was added; inf-convolution differential results are stated using
`IsSupergradient` on `-u` and `-u_ε`.

## Proof Fidelity Notes

- Parts (i) and (ii) follow Tran's proofs verbatim (`appendix-sup-convolution.tex`, lines 67–79).
- Part (iii) follows Tran's proof (`appendix-sup-convolution.tex`, lines 83–109): attainment of
  `u^ε(x)` at `y₀`, the control `‖y₀ - x‖² / (2ε) ≤ 2M`, the auxiliary function
  `Φ(z, y) = u(y) - ‖y - z‖² / (2ε) - φ(z)` having a global maximum at `(x, y₀)`, and the two
  partial maximizations yielding `p = (y₀ - x) / ε` and `p ∈ D⁺ u(y₀)`.
- One minor simplification in step 1 of part (iii): the book invokes Theorem 1.10
  (`thm:subdifferential-equiv`) to obtain `φ ∈ C¹(ℝⁿ)` with `Dφ(x) = p` and a global strict max
  of `u^ε - φ` at `x`. Because the proof only uses `HasGradientAt φ p x` and global maximality
  of `u^ε - φ` at `x`, we construct `φ(z) = max (u^ε z) (u^ε x + ⟪p, z - x⟫)` directly instead of
  importing a separate `C¹` test-function theorem.

## Misprints and Remaining Items

- No misprints were found in Definition F.1, the remark, or Proposition F.2 of
  `appendix-sup-convolution.tex`.
- Nothing is left unproved.

## Verification

- `lake build AnalysisBase.Convex.QuadraticSupConvolution AnalysisBase.Convex.QuadraticSupConvolutionDifferentials check_axioms`: succeeded.
- `lake exe check_axioms AnalysisBase.Convex.QuadraticSupConvolution`:
  `check_axioms: OK (40 declarations)`.
- `lake exe check_axioms AnalysisBase.Convex.QuadraticSupConvolutionDifferentials`:
  `check_axioms: OK (58 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
