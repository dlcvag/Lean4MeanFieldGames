/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic
import AnalysisBase.Convex.LegendreCharacterizationLemmas.ParameterMaps
import AnalysisBase.Convex.LegendreCharacterizationLemmas.AffineRepresentation

/-!
# Lemmas for the Artstein-Avidan–Milman Characterization of the Legendre Transform

This file formalizes the definitions and preparatory results of Appendix C
(`appendix-L-characterization.tex`) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (following Artstein-Avidan and Milman):

* `CvxClass`: the class `Cvx(ℝⁿ)` of lower semicontinuous convex extended-real functions on `ℝⁿ`
  that either never take `⊥` or are identically `⊥` (see the note below).
* `IsOrderReversingInvolution`: an order-reversing involution on `CvxClass n`.
* `orderReversingInvolution_convexEnvelopeInf`, `orderReversingInvolution_iSup`: **Lemma C.2**
  (`appendix-L-characterization.tex`, lines 61–68).
* `orderReversingInvolution_deltaFn_exists_affineFn`,
  `orderReversingInvolution_affineFn_exists_deltaFn`: **Lemma C.6**
  (`appendix-L-characterization.tex`, lines 186–188).
* `orderReversingInvolution_deltaToAffineMap_image_segment`,
  `orderReversingInvolution_affineToDeltaMap_image_segment`: **Lemma C.8**
  (`appendix-L-characterization.tex`, lines 254–256).
* `orderReversingInvolution_deltaFn_affine_rep`: **Proposition C.5**
  (`appendix-L-characterization.tex`, lines 179–182, requiring `1 ≤ n`).
* `orderReversingInvolution_of_deltaFn_rep`: **Lemma C.3**
  (`appendix-L-characterization.tex`, lines 104–114).
* `orderReversingInvolution_symm_of_deltaFn_rep`: **Lemma C.4**
  (`appendix-L-characterization.tex`, lines 133–143).

## Notes on hypotheses

1. `appendix-L-characterization.tex` (lines 20–21) states that the only lower semicontinuous convex
   function `φ : ℝⁿ → ℝ ∪ {±∞}` attaining `-∞` is the constant `-∞` function. That is false without
   excluding improper functions supported on proper closed convex sets (e.g. `φ(0) = -∞` and
   `φ(x) = +∞` for `x ≠ 0`, whose real epigraph `{0} × ℝ` is closed and convex, yet `(φ*)^* ≡ -∞`).
   We therefore encode the intended Artstein-Avidan–Milman class explicitly in `CvxClass n`:
   `ERealConvex φ ∧ LowerSemicontinuous φ ∧ ((∀ x, φ x ≠ ⊥) ∨ φ = fun _ => ⊥)`.
2. Proposition C.5 and Theorem C.1 require `1 ≤ n`: Lemma C.9 (`AffineCollineation.lean`) needs
   `n + 1 ≥ 2`, and for `n = 0` the theorem is false (any nonlinear strictly decreasing involution
   on `ℝ` extended by `⊥ ↔ ⊤` is a counterexample on `Cvx(ℝ⁰) ≅ EReal`).

This module is an umbrella that imports its pieces, in
`AnalysisBase/Convex/LegendreCharacterizationLemmas/`:

* `Basic`: Definitions, helper lemmas, Lemmas C.2 and C.6
* `ParameterMaps`: Parameter maps and Lemma C.8
* `AffineRepresentation`: Proposition C.5, Lemmas C.3 and C.4
-/
