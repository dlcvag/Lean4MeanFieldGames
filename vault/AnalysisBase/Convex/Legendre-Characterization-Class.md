---
type: "definition"
title: "The class Cvx of lower semicontinuous convex functions"
summary: "The lower semicontinuous convex functions on R^n with values in the extended reals that never take minus infinity, together with the constant minus infinity."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.CvxClass"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

For $n \in \mathbb{N}$, $\mathrm{Cvx}(\mathbb{R}^n)$ is the set of functions $\phi : \mathbb{R}^n \to [-\infty, +\infty]$ that are convex in the sense of [[Extended-Real-Convex-Function]], lower semicontinuous, and either never take the value $-\infty$ or are identically $-\infty$.

## Why it matters

It is the domain of the order-reversing involutions of Appendix C, on which the Legendre transform is one ([[Legendre-Transform-Characterization]]). On it the Fenchel–Moreau theorem gives $(\phi^*)^* = \phi$.

## Behaviour

The class contains the constants $+\infty$ and $-\infty$, every lower semicontinuous convex function with real values, the delta-type functions and the affine functions of [[Delta-And-Affine-Functions]], and the supremum of any family of its members. A function that equals $-\infty$ at some point and is not identically $-\infty$ is excluded, for example $\phi(0) = -\infty$ and $\phi = +\infty$ elsewhere, which is lower semicontinuous and convex.

## Fidelity

Tran (2021), Appendix C, `appendix-L-characterization.tex`, lines 20–31, following Artstein-Avidan and Milman. The definition was moved unchanged from `AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic` to `AnalysisBase.Spec.Convex.LegendreCharacterization` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Difference: the book defines $\mathrm{Cvx}(\mathbb{R}^n)$ as all lower semicontinuous convex functions and asserts that the only one attaining $-\infty$ is the constant $-\infty$. The example above is an exception, and the identity $(\phi^*)^* = \phi$, which the proofs of Lemmas C.2 to C.6 use, needs the exception left out. The Lean class adds the condition explicitly, which is the class of Artstein-Avidan and Milman. This is misprint 34 in `paper_registry/misprints/Tran2021.md` and finding `TRAN-APP-C-CVX-CLASS` in `paper_registry/Tran2021.toml`.

Vacuity check: the class is nonempty (constants) and not everything (the function above, or $-x^2$, is outside it). No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.CvxClass`, in `AnalysisBase.Spec.Convex.LegendreCharacterization`

```lean
AnalysisBase.Convex.CvxClass (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) → EReal)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
